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
// Arrays in files (docs/certificate-format.md, "Arrays in files"): wherever a certificate gives
// an array of numbers, it may give instead the reference that array_file (float64) or
// int_array_file (int64) returns after writing a NumPy .npy file in the certificate's folder:
//   englib::Json mass = englib::array_file(dir, "arrays/mass.npy", {1.0, 2.0, 0.5});
// Such a certificate is written to that folder and checked there with check_files(dir, names);
// sha256_hex gives the SHA-256 of any bytes.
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
#include <cstring>
#include <filesystem>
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

/// The SHA-256 digest (FIPS 180-4) of a string of bytes, as 64 lowercase hexadecimal digits.
/// Written here so that the header needs no library; it hashes the whole string in memory.
inline std::string sha256_hex(const std::string& bytes) {
  // FIPS 180-4, 4.2.2: the first 32 bits of the fractional parts of the cube roots of the
  // first 64 primes.
  static const std::uint32_t K[64] = {
      0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
      0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
      0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
      0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
      0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
      0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
      0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
      0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
      0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
      0xc67178f2};
  // FIPS 180-4, 5.3.3: the first 32 bits of the fractional parts of the square roots of the
  // first 8 primes.
  std::uint32_t h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
  constexpr std::size_t block = 64, lengthBytes = 8;  // 512-bit blocks, 64-bit length
  std::string m = bytes;
  m += static_cast<char>(0x80);                       // padding (5.1.1): a 1 bit, then 0s
  while (m.size() % block != block - lengthBytes) m += '\0';
  const std::uint64_t bits = static_cast<std::uint64_t>(bytes.size()) * 8;
  for (int i = 7; i >= 0; --i) m += static_cast<char>((bits >> (8 * i)) & 0xff);
  auto rotr = [](std::uint32_t x, int n) { return (x >> n) | (x << (32 - n)); };
  for (std::size_t at = 0; at < m.size(); at += block) {    // 6.2.2, block by block
    std::uint32_t w[64];
    for (int t = 0; t < 16; ++t) {
      w[t] = 0;
      for (int b = 0; b < 4; ++b)
        w[t] = (w[t] << 8) | static_cast<unsigned char>(m[at + 4 * t + b]);
    }
    for (int t = 16; t < 64; ++t) {
      std::uint32_t s0 = rotr(w[t - 15], 7) ^ rotr(w[t - 15], 18) ^ (w[t - 15] >> 3);
      std::uint32_t s1 = rotr(w[t - 2], 17) ^ rotr(w[t - 2], 19) ^ (w[t - 2] >> 10);
      w[t] = w[t - 16] + s0 + w[t - 7] + s1;
    }
    std::uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6],
                  hh = h[7];
    for (int t = 0; t < 64; ++t) {
      std::uint32_t t1 = hh + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & g)) +
                         K[t] + w[t];
      std::uint32_t t2 = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
      hh = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
  }
  char hex[65];
  for (int i = 0; i < 8; ++i) std::snprintf(hex + 8 * i, 9, "%08x", static_cast<unsigned>(h[i]));
  return std::string(hex, 64);
}

namespace detail {

/// The little-endian bytes of the low `size` bytes of x.
inline void littleEndian(std::string& out, std::uint64_t x, std::size_t size) {
  for (std::size_t i = 0; i < size; ++i) out += static_cast<char>((x >> (8 * i)) & 0xff);
}

/// Writes data (count elements, little-endian, C order) as the NumPy file dir/name, format
/// version 1.0 with the element type descr, as the Python helper array_file does, and returns
/// the reference {"file": name, "sha256": ...}. The shape is {count} when empty; its product
/// must be count. name is relative, without "..", and its folders are made if missing.
inline Json writeNpy(const std::string& dir, const std::string& name, const char* descr,
                     std::vector<std::size_t> shape, std::size_t count, const std::string& data) {
  if (shape.empty()) shape = {count};
  std::size_t n = 1;
  for (std::size_t d : shape) n *= d;
  if (n != count) throw std::invalid_argument("englib::array_file: shape and size differ");
  const std::filesystem::path rel(name);
  if (name.empty() || rel.is_absolute())
    throw std::invalid_argument("englib::array_file: the name must be a relative path");
  for (const auto& part : rel)
    if (part == "..") throw std::invalid_argument("englib::array_file: \"..\" in the name");
  std::string dims;
  for (std::size_t i = 0; i < shape.size(); ++i)
    dims += (i ? ", " : "") + std::to_string(shape[i]);
  if (shape.size() == 1) dims += ",";
  std::string header = std::string("{'descr': '") + descr +
                       "', 'fortran_order': False, 'shape': (" + dims + "), }";
  // NumPy format 1.0: magic (6 bytes), version (2), header length (2), header ending in a
  // newline and padded with spaces so that the data start at a multiple of 64 bytes.
  constexpr std::size_t prefix = 10, align = 64;
  header += std::string((align - (prefix + header.size() + 1) % align) % align, ' ') + "\n";
  std::string blob = std::string("\x93NUMPY\x01\x00", 8);
  littleEndian(blob, header.size(), 2);
  blob += header + data;
  const std::filesystem::path path = std::filesystem::path(dir) / rel;
  if (path.has_parent_path()) std::filesystem::create_directories(path.parent_path());
  std::ofstream f(path, std::ios::binary);
  f.write(blob.data(), static_cast<std::streamsize>(blob.size()));
  if (!f) throw std::runtime_error("englib::array_file: cannot write " + path.string());
  return {{"file", name}, {"sha256", sha256_hex(blob)}};
}

}  // namespace detail

/// Writes values as the NumPy file dir/name of float64 numbers and returns the reference to
/// put in a certificate in place of the array: {"file": name, "sha256": ...}. shape is {n} by
/// default, {rows, cols} for a matrix given row by row (any shape whose product is n works).
/// name is relative to the certificate's folder dir, without "..". The checker reads each
/// double exactly as the binary fraction it is (0.1 is not 1/10): only dyadic fractions such as
/// 7/8 are kept exactly. Throws on an infinity or NaN.
inline Json array_file(const std::string& dir, const std::string& name,
                       const std::vector<double>& values, std::vector<std::size_t> shape = {}) {
  std::string data;
  for (double x : values) {
    if (!std::isfinite(x))
      throw std::domain_error("englib::array_file: infinite or NaN numbers have no exact value");
    std::uint64_t bits;
    std::memcpy(&bits, &x, sizeof bits);
    detail::littleEndian(data, bits, sizeof bits);
  }
  return detail::writeNpy(dir, name, "<f8", std::move(shape), values.size(), data);
}

/// Writes values as the NumPy file dir/name of int64 numbers and returns its reference, as
/// array_file does for doubles (for indices, counts and other integers).
inline Json int_array_file(const std::string& dir, const std::string& name,
                           const std::vector<std::int64_t>& values,
                           std::vector<std::size_t> shape = {}) {
  std::string data;
  for (std::int64_t x : values)
    detail::littleEndian(data, static_cast<std::uint64_t>(x), sizeof x);
  return detail::writeNpy(dir, name, "<i8", std::move(shape), values.size(), data);
}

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

/// Checks certificate files already written in the folder dir, with the array files they refer
/// to (paths relative to dir): one Result per name, in order. With a container image, dir is
/// mounted read-only as the container's /work, so the names must not leave dir. Throws
/// std::runtime_error when the checker cannot run, as check_all does.
inline std::vector<Result> check_files(const std::string& dir,
                                       const std::vector<std::string>& names,
                                       std::string image = "") {
  if (image.empty()) image = detail::env("ENGLIB_IMAGE");
  std::string files;
  for (const std::string& name : names)
    files += " " + detail::shellQuote(image.empty() ? dir + "/" + name : name);
  std::string cmd;
  if (!image.empty()) {
    std::string tool = detail::env("ENGLIB_CONTAINER_TOOL");
    const std::string mount = std::filesystem::absolute(dir).string() + ":/work:ro";
    cmd = detail::shellQuote(tool.empty() ? "docker" : tool) + " run --rm -v " +
          detail::shellQuote(mount) + " " + detail::shellQuote(image) + " --json";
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
  int code = (status != -1 && WIFEXITED(status)) ? WEXITSTATUS(status) : -1;
  if (code != 0 && code != 1)
    throw std::runtime_error("englib::check: the checker did not run (" + cmd + ")");
  std::vector<Result> results;
  std::size_t start = 0;
  while (results.size() < names.size() && start < out.size()) {
    std::size_t end = out.find('\n', start);
    if (end == std::string::npos) end = out.size();
    std::string line = out.substr(start, end - start);
    start = end + 1;
    if (line.empty()) continue;
    results.push_back({detail::field(line, "ok") == "true", detail::field(line, "kind"),
                       detail::field(line, "verdict"), detail::field(line, "error"), line});
  }
  if (results.size() != names.size())
    throw std::runtime_error("englib::check: the checker gave no answer for some certificates");
  return results;
}

/// Checks certificates with the Lean checker; one Result per certificate, in order. They are
/// written to a temporary folder, removed afterwards, so they cannot refer to array files: write
/// those certificates to a folder and use check_files.
inline std::vector<Result> check_all(const std::vector<Json>& certs,
                                     std::string image = "") {
  if (image.empty()) image = detail::env("ENGLIB_IMAGE");
  char dirTemplate[] = "/tmp/englib-XXXXXX";
  if (!mkdtemp(dirTemplate)) throw std::runtime_error("englib::check: no temporary folder");
  const std::string dir = dirTemplate;
  std::vector<std::string> names, paths;
  for (std::size_t j = 0; j < certs.size(); ++j) {
    names.push_back("cert" + std::to_string(j) + ".json");
    paths.push_back(dir + "/" + names.back());
    std::ofstream(paths.back()) << certs[j].dump() << '\n';
    chmod(paths.back().c_str(), 0644);
  }
  if (!image.empty()) chmod(dir.c_str(), 0755);
  auto clean = [&] {
    for (const std::string& p : paths) std::remove(p.c_str());
    rmdir(dir.c_str());
  };
  try {
    std::vector<Result> results = check_files(dir, names, image);
    clean();
    return results;
  } catch (...) {
    clean();
    throw;
  }
}

/// Checks one certificate.
inline Result check(const Json& cert, const std::string& image = "") {
  return check_all({cert}, image).front();
}

}  // namespace englib

#endif  // ENGLIB_HPP
