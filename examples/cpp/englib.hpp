// englib.hpp: write Englib certificates from C++ and check them, in one header (C++17, no
// dependencies, POSIX).
//
//   #include "englib.hpp"
//   using englib::q;
//   englib::Json cert = {{"kind", "noise-dose"}, {"country", "US"},
//                        {"law", "29-cfr-1910-95"},
//                        {"periods", {{{"level", q(90)}, {"hours", q(4)}},
//                                     {{"level", q(95)}, {"hours", q(2)}}}}};
//   englib::Result r = englib::check(cert);   // r.ok, r.verdict, r.error
//   auto rs = englib::check_all({cert1, cert2});  // one Result each, in order
//
// Json is a JSON value written as nested braces, as in Python:
//   * {{"key", value}, ...} is an object (keys kept in order); {a, b, ...} is an array. A list of
//     two-element lists that start with a string reads as an object: write Json::array({...})
//     for such an array.
//   * Numbers are read exactly by the checker. An integer is written as it is; a double is
//     written as the shortest decimal that gives it back (0.1 is written 0.1, and the checker
//     reads exactly 1/10); englib::q(n, d) is the exact fraction n/d in lowest terms, written
//     "n/d" (or n when d is 1). Infinities and NaN are refused.
//
// check() writes the certificate to a temporary folder and runs the checker with --json:
//   * the container image given, or else the one in ENGLIB_IMAGE, run with docker (or the
//     program in ENGLIB_CONTAINER_TOOL, such as podman);
//   * else the program in ENGLIB_CHECK, else ENGLIB_HOME/scripts/englib-check, else the
//     program named by the macro ENGLIB_CHECK_PROGRAM (the CMake package defines it as the
//     checker it downloaded), else englib-check on the PATH.
// It throws std::runtime_error when the checker cannot run (exit status 2 or a missing
// program). A refused certificate is not an error: r.ok is false and r.error says why.
//
// A proved certificate means the stated model and data meet the check of its kind, not that a
// real object is safe. See DISCLAIMER.md.

#ifndef ENGLIB_HPP
#define ENGLIB_HPP

#include <charconv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <initializer_list>
#include <numeric>
#include <stdexcept>
#include <string>
#include <sys/stat.h>
#include <sys/wait.h>
#include <type_traits>
#include <unistd.h>
#include <utility>
#include <vector>

namespace englib {

/// An exact fraction num/den, den > 0, in lowest terms.
struct Frac {
  std::int64_t num = 0, den = 1;
};

/// The fraction n/d in lowest terms (throws on d = 0).
inline Frac q(std::int64_t n, std::int64_t d = 1) {
  if (d == 0) throw std::domain_error("englib::q: zero denominator");
  if (d < 0) { n = -n; d = -d; }
  std::int64_t g = std::gcd(n, d);
  return g > 1 ? Frac{n / g, d / g} : Frac{n, d};
}

/// A JSON value: null, true/false, a string, an integer, an exact fraction, an array or an
/// object.
class Json {
 public:
  enum class Type { Null, Bool, String, Int, Frac, Double, Array, Object };

  Json() = default;
  Json(std::nullptr_t) {}
  Json(bool b) : type_(Type::Bool), bool_(b) {}
  Json(const char* s) : type_(Type::String), str_(s) {}
  Json(std::string s) : type_(Type::String), str_(std::move(s)) {}
  Json(Frac f) : type_(Type::Frac), frac_(q(f.num, f.den)) {}
  template <class T, std::enable_if_t<std::is_integral_v<T> && !std::is_same_v<T, bool>,
                                      int> = 0>
  Json(T n) : type_(Type::Int), int_(static_cast<std::int64_t>(n)) {}
  template <class T, std::enable_if_t<std::is_floating_point_v<T>, int> = 0>
  Json(T x) : type_(Type::Double), double_(static_cast<double>(x)) {
    if (!std::isfinite(double_))
      throw std::domain_error("englib::Json: infinite or NaN numbers have no exact value");
  }
  /// An object if every element is a pair {"key", value}, else an array.
  Json(std::initializer_list<Json> items) {
    bool object = items.size() > 0;
    for (const Json& j : items)
      object = object && j.type_ == Type::Array && j.items_.size() == 2 &&
               j.items_[0].type_ == Type::String;
    if (object) {
      type_ = Type::Object;
      for (const Json& j : items) members_.emplace_back(j.items_[0].str_, j.items_[1]);
    } else {
      type_ = Type::Array;
      items_.assign(items.begin(), items.end());
    }
  }
  /// An array, even of pairs that start with a string.
  static Json array(std::initializer_list<Json> items = {}) {
    Json j;
    j.type_ = Type::Array;
    j.items_.assign(items.begin(), items.end());
    return j;
  }
  /// An empty object.
  static Json object() {
    Json j;
    j.type_ = Type::Object;
    return j;
  }

  Type type() const { return type_; }
  /// Appends to an array.
  Json& push(Json v) { need(Type::Array); items_.push_back(std::move(v)); return *this; }
  /// Sets a key of an object (replacing it if present, else appending it).
  Json& set(const std::string& key, Json v) {
    need(Type::Object);
    for (auto& m : members_)
      if (m.first == key) { m.second = std::move(v); return *this; }
    members_.emplace_back(key, std::move(v));
    return *this;
  }

  /// The compact JSON text.
  std::string dump() const {
    std::string out;
    write(out);
    return out;
  }

 private:
  Type type_ = Type::Null;
  bool bool_ = false;
  std::string str_;
  std::int64_t int_ = 0;
  Frac frac_;
  double double_ = 0;
  std::vector<Json> items_;
  std::vector<std::pair<std::string, Json>> members_;

  void need(Type t) const {
    if (type_ != t) throw std::logic_error("englib::Json: wrong type for this operation");
  }
  static void quote(std::string& out, const std::string& s) {
    out += '"';
    for (unsigned char c : s) {
      if (c == '"' || c == '\\') { out += '\\'; out += static_cast<char>(c); }
      else if (c == '\n') out += "\\n";
      else if (c == '\t') out += "\\t";
      else if (c < 0x20) {
        char buf[8];
        std::snprintf(buf, sizeof buf, "\\u%04x", c);
        out += buf;
      } else out += static_cast<char>(c);
    }
    out += '"';
  }
  void write(std::string& out) const {
    switch (type_) {
      case Type::Null: out += "null"; break;
      case Type::Bool: out += bool_ ? "true" : "false"; break;
      case Type::String: quote(out, str_); break;
      case Type::Int: out += std::to_string(int_); break;
      case Type::Frac:
        if (frac_.den == 1) out += std::to_string(frac_.num);
        else out += "\"" + std::to_string(frac_.num) + "/" + std::to_string(frac_.den) + "\"";
        break;
      case Type::Double: {
        char buf[32];
        auto r = std::to_chars(buf, buf + sizeof buf, double_);  // shortest round trip
        out.append(buf, r.ptr);
        break;
      }
      case Type::Array:
        out += '[';
        for (std::size_t i = 0; i < items_.size(); ++i) {
          if (i) out += ',';
          items_[i].write(out);
        }
        out += ']';
        break;
      case Type::Object:
        out += '{';
        for (std::size_t i = 0; i < members_.size(); ++i) {
          if (i) out += ',';
          quote(out, members_[i].first);
          out += ':';
          members_[i].second.write(out);
        }
        out += '}';
        break;
    }
  }
};

/// The checker's answer for one certificate.
struct Result {
  bool ok = false;        ///< true: proved (or complies); false: refused
  std::string kind;       ///< the certificate kind
  std::string verdict;    ///< for kinds with a verdict, such as "complies"
  std::string error;      ///< why it was refused, often with a fix
  std::string json;       ///< the checker's whole line of JSON
};

namespace detail {

inline std::string env(const char* name) {
  const char* v = std::getenv(name);
  return v ? v : "";
}

inline std::string shellQuote(const std::string& s) {
  std::string out = "'";
  for (char c : s) out += c == '\'' ? std::string("'\\''") : std::string(1, c);
  return out + "'";
}

/// The string value of a top-level key in one line of the checker's JSON ("" if absent).
inline std::string field(const std::string& line, const std::string& key) {
  std::size_t p = line.find("\"" + key + "\"");
  if (p == std::string::npos) return "";
  p = line.find(':', p);
  while (p != std::string::npos && ++p < line.size() && line[p] == ' ') {}
  if (p == std::string::npos || p >= line.size()) return "";
  if (line[p] != '"') {      // true, false, a number: up to the next , or }
    std::size_t e = line.find_first_of(",}", p);
    return line.substr(p, e - p);
  }
  std::string out;
  for (++p; p < line.size() && line[p] != '"'; ++p) {
    if (line[p] != '\\' || p + 1 >= line.size()) { out += line[p]; continue; }
    char c = line[++p];
    if (c == 'n') out += '\n';
    else if (c == 't') out += '\t';
    else if (c == 'u' && p + 4 < line.size()) {
      unsigned v = std::stoul(line.substr(p + 1, 4), nullptr, 16);
      p += 4;
      if (v < 0x80) out += static_cast<char>(v);
      else if (v < 0x800) {
        out += static_cast<char>(0xC0 | (v >> 6));
        out += static_cast<char>(0x80 | (v & 0x3F));
      } else {
        out += static_cast<char>(0xE0 | (v >> 12));
        out += static_cast<char>(0x80 | ((v >> 6) & 0x3F));
        out += static_cast<char>(0x80 | (v & 0x3F));
      }
    } else out += c;
  }
  return out;
}

}  // namespace detail

/// Checks certificates with the Lean checker; one Result per certificate, in order.
inline std::vector<Result> check_all(const std::vector<Json>& certs,
                                     std::string image = "") {
  if (image.empty()) image = detail::env("ENGLIB_IMAGE");
  char dirTemplate[] = "/tmp/englib-XXXXXX";
  if (!mkdtemp(dirTemplate)) throw std::runtime_error("englib::check: no temporary folder");
  const std::string dir = dirTemplate;
  std::string files;
  std::vector<std::string> paths;
  for (std::size_t j = 0; j < certs.size(); ++j) {
    std::string name = "cert" + std::to_string(j) + ".json";
    paths.push_back(dir + "/" + name);
    std::ofstream(paths.back()) << certs[j].dump() << '\n';
    chmod(paths.back().c_str(), 0644);
    files += " " + detail::shellQuote(image.empty() ? paths.back() : name);
  }
  std::string cmd;
  if (!image.empty()) {
    chmod(dir.c_str(), 0755);
    std::string tool = detail::env("ENGLIB_CONTAINER_TOOL");
    cmd = detail::shellQuote(tool.empty() ? "docker" : tool) + " run --rm -v " +
          detail::shellQuote(dir + ":/work:ro") + " " + detail::shellQuote(image) + " --json";
  } else {
    std::string checker = detail::env("ENGLIB_CHECK");
    if (checker.empty() && !detail::env("ENGLIB_HOME").empty())
      checker = detail::env("ENGLIB_HOME") + "/scripts/englib-check";
#ifdef ENGLIB_CHECK_PROGRAM
    if (checker.empty()) checker = ENGLIB_CHECK_PROGRAM;
#endif
    if (checker.empty()) checker = "englib-check";
    cmd = detail::shellQuote(checker) + " --json";
  }
  std::FILE* pipe = popen((cmd + files + " 2>/dev/null").c_str(), "r");
  std::string out;
  if (pipe) {
    char buf[4096];
    std::size_t n;
    while ((n = std::fread(buf, 1, sizeof buf, pipe)) > 0) out.append(buf, n);
  }
  int status = pipe ? pclose(pipe) : -1;
  for (const std::string& p : paths) std::remove(p.c_str());
  rmdir(dir.c_str());
  int code = (status != -1 && WIFEXITED(status)) ? WEXITSTATUS(status) : -1;
  if (code != 0 && code != 1)
    throw std::runtime_error("englib::check: the checker did not run (" + cmd + ")");
  std::vector<Result> results;
  std::size_t start = 0;
  while (results.size() < certs.size() && start < out.size()) {
    std::size_t end = out.find('\n', start);
    if (end == std::string::npos) end = out.size();
    std::string line = out.substr(start, end - start);
    start = end + 1;
    if (line.empty()) continue;
    results.push_back({detail::field(line, "ok") == "true", detail::field(line, "kind"),
                       detail::field(line, "verdict"), detail::field(line, "error"), line});
  }
  if (results.size() != certs.size())
    throw std::runtime_error("englib::check: the checker gave no answer for some certificates");
  return results;
}

/// Checks one certificate.
inline Result check(const Json& cert, const std::string& image = "") {
  return check_all({cert}, image).front();
}

}  // namespace englib

#endif  // ENGLIB_HPP
