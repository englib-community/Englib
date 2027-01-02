// englib.hpp: write Englib certificates from C++ and check them, in one header (C++17, no
// dependencies, POSIX).
//
//   #include "englib.hpp"
//   using englib::q;
//   englib::Json cert = {{"kind", "noise-dose"}, {"country", "US"},
//                        {"law", "29-cfr-1910-95"},
//                        {"periods", {{{"level", q(90)}, {"hours", q(4)}},
//                                     {{"level", q(95)}, {"hours", q(2)}}}}};
//   englib::require(cert);                    // nothing if proved, else throws NotProven
//   englib::Result r = englib::check(cert);   // or look yourself: r.ok, r.verdict, r.error
//   auto rs = englib::check_all({cert1, cert2});  // one Result each, in order
// Some certificates prove bad news, such as the verdict "mechanism" (some load cannot be carried).
// require throws for them too, unless this is what you expect:
//   englib::require(cert, englib::Verdict{"mechanism"});
//
// A proof about a function, stored in a file, guards each call (docs/other-languages.md):
//   englib::Proof pump = englib::load_proof("englib_proofs/pump.json");
//   auto answer = pump.guard({"flow", "vibration"}, network);  // your function of two numbers
//   answer(0.5, 0.2);                                          // or throws OutsideProof
// The proof of a network assumes one rounding for each product and one for each sum (its
// evidence() says so). A compiler that joins the two in one operation computes something else, as
// GCC does by default with -march=native: compile your function with -ffp-contract=off.
//
// Every failure is an englib::Error (a std::runtime_error), of one of these types:
//   NotProven       the checker refused the certificate; the claim may still be true
//   OutsideProof    this call is not covered: an input outside of the proved ranges, or NaN
//   StaleProof      the stored proof is missing, damaged, edited or not the one expected
//   CheckerMissing  the checker is missing or gave no clear answer: nothing was decided
//
// Json is a JSON value written as nested braces, as in Python:
//   * {{"key", value}, ...} is an object (keys kept in order); {a, b, ...} is an array. A list of
//     two-element lists that start with a string reads as an object: write Json::array({...})
//     for such an array. A std::vector, a std::array or any other list is an array.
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
// It throws CheckerMissing when the checker cannot run (exit status 2 or a missing program). For
// check(), a refused certificate is not an error: r.ok is false and r.error says why.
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

#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <initializer_list>
#include <iterator>
#include <limits>
#include <locale>
#include <memory>
#include <numeric>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <sys/stat.h>
#include <sys/wait.h>
#include <tuple>
#include <type_traits>
#include <unistd.h>
#include <utility>
#include <vector>

namespace englib {

/// A failure of Englib. Catch this type for all of them, or one of the four below.
struct Error : std::runtime_error { using std::runtime_error::runtime_error; };

/// The checker refused the certificate: the claim may still be true. Or it accepted it, and the
/// verdict is not the one hoped for (see Verdict).
struct NotProven : Error {
  std::string kind;     ///< the certificate kind
  std::string reason;   ///< why it was refused, often with a fix
  std::string verdict;  ///< the verdict of an accepted certificate; empty if it was refused
  NotProven(const std::string& k, const std::string& why, const std::string& v = "")
      : Error((v.empty() ? "not proved" : "not the verdict hoped for") +
              (k.empty() ? "" : " (" + k + ")") + ": " + why),
        kind(k), reason(why), verdict(v) {}
};

/// This call is not covered by the proof: an input outside of the proved ranges, or NaN.
struct OutsideProof : Error {
  std::string input;   ///< the name of the input
  double value;        ///< the value it was given
  OutsideProof(const std::string& name, double x, const std::string& what)
      : Error(what), input(name), value(x) {}
};

/// The stored proof cannot be used: missing, damaged, edited, or not the one expected. Nothing
/// was decided about the claim.
struct StaleProof : Error {
  std::string file;    ///< the path of the stored proof
  StaleProof(const std::string& path, const std::string& what) : Error(what), file(path) {}
};

/// The checker is missing or gave no clear answer. Nothing was decided about the claim.
struct CheckerMissing : Error { using Error::Error; };

/// An exact fraction num/den, in lowest terms.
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
  Json(T n) : type_(Type::Int), int_(static_cast<std::int64_t>(n)) {
    if (n > 0 && int_ < 0) throw std::out_of_range("englib::Json: an integer above 2^63 - 1");
  }
  template <class T, std::enable_if_t<std::is_floating_point_v<T>, int> = 0>
  Json(T x) : type_(Type::Double), double_(static_cast<double>(x)) {
    if (!std::isfinite(double_))
      throw std::domain_error("englib::Json: infinite or NaN numbers have no exact value");
  }
  /// An array from a std::vector, a std::array or any other list of values.
  template <class T,
            std::enable_if_t<!std::is_convertible_v<const T&, std::string> &&
                                 !std::is_same_v<T, Json> && std::is_class_v<T>, int> = 0,
            class = decltype(std::begin(std::declval<const T&>()))>
  Json(const T& list) : type_(Type::Array) {
    for (const auto& x : list) items_.push_back(Json(x));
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
      unsigned v = static_cast<unsigned>(std::stoul(line.substr(p + 1, 4), nullptr, 16));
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
/// CheckerMissing when the checker cannot run, as check_all does.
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
    throw CheckerMissing(
        code == 127 || code == 126
            ? "the Englib checker was not found (" + cmd + "): install it (pip install "
              "englib-check), or set ENGLIB_CHECK to its path"
            : "the Englib checker did not run (exit status " + std::to_string(code) + "): " + cmd);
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
    throw CheckerMissing("the Englib checker gave no answer for some certificates");
  return results;
}

/// Checks certificates with the Lean checker; one Result per certificate, in order. They are
/// written to a temporary folder, removed afterwards, so they cannot refer to array files: write
/// those certificates to a folder and use check_files.
inline std::vector<Result> check_all(const std::vector<Json>& certs,
                                     std::string image = "") {
  if (image.empty()) image = detail::env("ENGLIB_IMAGE");
  char dirTemplate[] = "/tmp/englib-XXXXXX";
  if (!mkdtemp(dirTemplate)) throw CheckerMissing("englib::check: no temporary folder");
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

/// The verdict that the caller of require expects, such as Verdict{"mechanism"}.
struct Verdict { std::string text; };

namespace detail {

/// Verdicts of accepted certificates that are bad news: the certificate is right, and what it shows
/// is that something is wrong, or not decided. Those of docs/verdicts.json.
inline const std::set<std::string> badNews = {"ALARM", "ambiguous", "k-bounded", "mechanism",
                                              "passive-with-shortage", "cannot-balance",
                                              "no-shakedown", "supercritical",
                                              "unsat-over-reals",
                                              "requirement-violated", "infeasible",
                                              "limits-in-conflict", "hypothesis-rejected",
            "probability-too-high"};

/// Throws NotProven unless the certificate is accepted, with the verdict expected, or without one
/// with a verdict that is not bad news. `before` is put before the reason.
inline Result proved(Result r, const Verdict* expected = nullptr, const std::string& before = "") {
  if (!r.ok) throw NotProven(r.kind, before + r.error);
  if (expected ? r.verdict == expected->text : badNews.count(r.verdict) == 0) return r;
  const std::string is = before + "the certificate is right, and its verdict is \"" + r.verdict +
                         "\"";
  if (expected)
    throw NotProven(r.kind, is + "; \"" + expected->text + "\" was expected", r.verdict);
  const std::string summary = field(r.json, "summary");
  throw NotProven(r.kind, is + ": " + summary.substr(0, summary.find("; evidence still needed")) +
                              " (if this is what you expect, add englib::Verdict{\"" + r.verdict +
                              "\"})", r.verdict);
}

/// The answer for a certificate in a file.
inline Result checkFile(const std::filesystem::path& file, const std::string& image) {
  if (!std::filesystem::is_regular_file(file))
    throw std::invalid_argument("englib::require_file: there is no file " + file.string());
  const std::string dir = file.has_parent_path() ? file.parent_path().string() : ".";
  return check_files(dir, {file.filename().string()}, image).front();
}

}  // namespace detail

/// Checks one certificate and throws unless it is proved: NotProven when the checker refuses it,
/// CheckerMissing when there is no answer. Returns the answer, for its verdict.
///
/// Some certificates prove bad news, such as "ALARM" or "mechanism": the certificate is right, and
/// something is wrong with what it is about. They throw NotProven too; the overload with a Verdict
/// says that this one is expected.
inline Result require(const Json& cert, const std::string& image = "") {
  return detail::proved(check(cert, image));
}

/// The same, when the certificate must have the verdict given: any other one throws NotProven.
inline Result require(const Json& cert, const Verdict& expected, const std::string& image = "") {
  return detail::proved(check(cert, image), &expected);
}

/// The same for a certificate in a file, with the array files beside it.
inline Result require_file(const std::filesystem::path& file, const std::string& image = "") {
  return detail::proved(detail::checkFile(file, image), nullptr, file.string() + ": ");
}

/// The same for a file, when its certificate must have the verdict given.
inline Result require_file(const std::filesystem::path& file, const Verdict& expected,
                           const std::string& image = "") {
  return detail::proved(detail::checkFile(file, image), &expected, file.string() + ": ");
}

// -------------------------------------------------------------------------------------------
// Stored proofs (docs/stored-proofs.md)
// -------------------------------------------------------------------------------------------

namespace detail {

/// What is wrong in a file; load_proof turns it into StaleProof.
struct Damaged : std::runtime_error { using std::runtime_error::runtime_error; };

inline void need(bool ok, const std::string& why) { if (!ok) throw Damaged(why); }

/// A JSON value as it is written: a number is its text, so nothing is rounded.
struct Node {
  enum class Type { Null, Bool, Number, String, Array, Object } type = Type::Null;
  std::string text;                                    // of a number or a string
  std::vector<Node> items;
  std::vector<std::pair<std::string, Node>> members;

  const Node* find(const std::string& key) const {
    for (const auto& m : members)
      if (m.first == key) return &m.second;
    return nullptr;
  }
  const Node& at(const std::string& key) const {
    const Node* n = type == Type::Object ? find(key) : nullptr;
    need(n != nullptr, "the field " + key + " is missing");
    return *n;
  }
  const std::string& string() const {
    need(type == Type::String, "a text is missing");
    return text;
  }
  const std::vector<Node>& array() const {
    need(type == Type::Array, "a list is missing");
    return items;
  }
  /// The object has the given fields and no others.
  void fields(const std::set<std::string>& names) const {
    need(type == Type::Object, "an object is missing");
    for (const auto& m : members) need(names.count(m.first) > 0, "unknown field " + m.first);
    for (const auto& n : names) at(n);
  }
};

/// A strict JSON reader: refuses repeated fields, NaN, infinities, deep nesting and bytes that
/// are not UTF-8. It reads the whole text, and keeps only the top-level fields in `keep` (all of
/// them if it is empty), so that the weights of a large network take no memory.
class Reader {
 public:
  Reader(const std::string& s, std::set<std::string> keep = {}) : s_(s), keep_(std::move(keep)) {}

  Node read() {
    Node n;
    value(n, true, 0);
    space();
    need(at_ == s_.size(), "there is text after its end");
    return n;
  }

 private:
  static constexpr int maxDepth = 1000;
  const std::string& s_;
  std::set<std::string> keep_;
  std::size_t at_ = 0;

  char peek() const { return at_ < s_.size() ? s_[at_] : '\0'; }
  bool digit() const { return peek() >= '0' && peek() <= '9'; }
  void space() {
    while (at_ < s_.size() && (s_[at_] == ' ' || s_[at_] == '\n' || s_[at_] == '\r' ||
                               s_[at_] == '\t')) ++at_;
  }
  [[noreturn]] void bad() const {
    throw Damaged("it is not JSON (byte " + std::to_string(at_ + 1) + ")");
  }
  bool word(const std::string& w) {
    const bool is = s_.compare(at_, w.size(), w) == 0;
    if (is) at_ += w.size();
    return is;
  }
  void expect(char c) { if (peek() != c) bad(); ++at_; }

  void value(Node& out, bool keep, int depth) {
    need(depth < maxDepth, "it is nested too deeply");
    space();
    const char c = peek();
    if (c == '{') object(out, keep, depth);
    else if (c == '[') {
      out.type = Node::Type::Array;
      ++at_;
      space();
      if (peek() == ']') { ++at_; return; }
      for (;;) {
        Node item;
        value(item, keep, depth + 1);
        if (keep) out.items.push_back(std::move(item));
        space();
        if (peek() == ',') { ++at_; continue; }
        expect(']');
        return;
      }
    }
    else if (c == '"') { out.type = Node::Type::String; string(keep ? &out.text : nullptr); }
    else if (c == '-' || digit()) number(out, keep);
    else if (word("true") || word("false")) out.type = Node::Type::Bool;
    else if (!word("null")) bad();
  }

  void object(Node& out, bool keep, int depth) {
    out.type = Node::Type::Object;
    ++at_;
    space();
    if (peek() == '}') { ++at_; return; }
    std::set<std::string> seen;
    for (;;) {
      space();
      std::string key;
      string(&key);
      need(seen.insert(key).second, "the field " + key + " is repeated");
      space();
      expect(':');
      const bool kept = keep && (depth > 0 || keep_.empty() || keep_.count(key) > 0);
      Node item;
      value(item, kept, depth + 1);
      if (kept) out.members.emplace_back(std::move(key), std::move(item));
      space();
      if (peek() == ',') { ++at_; continue; }
      expect('}');
      return;
    }
  }

  void digits() { if (!digit()) bad(); while (digit()) ++at_; }
  void number(Node& out, bool keep) {
    const std::size_t start = at_;
    if (peek() == '-') ++at_;
    if (peek() == '0') ++at_; else digits();
    if (peek() == '.') { ++at_; digits(); }
    if (peek() == 'e' || peek() == 'E') {
      ++at_;
      if (peek() == '+' || peek() == '-') ++at_;
      digits();
    }
    out.type = Node::Type::Number;
    if (keep) out.text = s_.substr(start, at_ - start);
  }

  unsigned hex4() {
    unsigned v = 0;
    for (int i = 0; i < 4; ++i, ++at_) {
      const char c = peek();
      if (digit()) v = v * 16 + static_cast<unsigned>(c - '0');
      else if (c >= 'a' && c <= 'f') v = v * 16 + static_cast<unsigned>(c - 'a' + 10);
      else if (c >= 'A' && c <= 'F') v = v * 16 + static_cast<unsigned>(c - 'A' + 10);
      else bad();
    }
    return v;
  }
  static void utf8(std::string& out, unsigned v) {
    auto put = [&](unsigned b) { out += static_cast<char>(b); };
    if (v < 0x80) put(v);
    else if (v < 0x800) { put(0xC0 | (v >> 6)); put(0x80 | (v & 0x3F)); }
    else if (v < 0x10000) {
      put(0xE0 | (v >> 12)); put(0x80 | ((v >> 6) & 0x3F)); put(0x80 | (v & 0x3F));
    } else {
      put(0xF0 | (v >> 18)); put(0x80 | ((v >> 12) & 0x3F));
      put(0x80 | ((v >> 6) & 0x3F)); put(0x80 | (v & 0x3F));
    }
  }
  /// One character outside of ASCII: well-formed UTF-8 (Unicode, table 3-7).
  void multibyte() {
    const unsigned a = static_cast<unsigned char>(s_[at_]);
    const int more = a >= 0xC2 && a <= 0xDF ? 1 : a >= 0xE0 && a <= 0xEF ? 2
                     : a >= 0xF0 && a <= 0xF4 ? 3 : 0;
    if (more == 0 || at_ + static_cast<std::size_t>(more) >= s_.size()) bad();
    const unsigned b = static_cast<unsigned char>(s_[at_ + 1]);
    const unsigned low = a == 0xE0 ? 0xA0 : a == 0xF0 ? 0x90 : 0x80;
    const unsigned high = a == 0xED ? 0x9F : a == 0xF4 ? 0x8F : 0xBF;
    if (b < low || b > high) bad();
    for (int i = 2; i <= more; ++i)
      if ((static_cast<unsigned char>(s_[at_ + static_cast<std::size_t>(i)]) & 0xC0) != 0x80) bad();
    at_ += static_cast<std::size_t>(more) + 1;
  }
  void string(std::string* out) {
    expect('"');
    for (;;) {
      if (at_ >= s_.size()) bad();
      const unsigned char c = static_cast<unsigned char>(s_[at_]);
      if (c == '"') { ++at_; return; }
      if (c < 0x20) bad();
      if (c != '\\') {
        const std::size_t start = at_;
        if (c < 0x80) ++at_; else multibyte();
        if (out) out->append(s_, start, at_ - start);
        continue;
      }
      ++at_;
      static const std::string from = "\"\\/bfnrt", to = "\"\\/\b\f\n\r\t";
      const std::size_t k = at_ < s_.size() ? from.find(s_[at_]) : std::string::npos;
      if (k != std::string::npos) { ++at_; if (out) *out += to[k]; continue; }
      expect('u');
      unsigned v = hex4();
      if (v >= 0xDC00 && v < 0xE000) bad();
      if (v >= 0xD800 && v < 0xDC00) {             // two halves of one character
        expect('\\');
        expect('u');
        const unsigned w = hex4();
        if (w < 0xDC00 || w >= 0xE000) bad();
        v = 0x10000 + ((v - 0xD800) << 10) + (w - 0xDC00);
      }
      if (out) utf8(*out, v);
    }
  }
};

/// A natural number of any size, for the exact comparisons: limbs in base 10^9, lowest first,
/// without zeros at the end.
struct Natural {
  static constexpr std::uint64_t base = 1000000000;
  static constexpr std::size_t baseDigits = 9;
  std::vector<std::uint32_t> limbs;

  Natural() = default;
  /// From decimal digits.
  explicit Natural(const std::string& digits) {
    for (std::size_t end = digits.size(); end > 0;) {
      const std::size_t start = end > baseDigits ? end - baseDigits : 0;
      std::uint32_t v = 0;
      for (std::size_t i = start; i < end; ++i)
        v = v * 10 + static_cast<std::uint32_t>(digits[i] - '0');
      limbs.push_back(v);
      end = start;
    }
    trim();
  }
  void trim() { while (!limbs.empty() && limbs.back() == 0) limbs.pop_back(); }
  bool zero() const { return limbs.empty(); }
  bool even() const { return zero() || limbs[0] % 2 == 0; }
  bool one() const { return limbs.size() == 1 && limbs[0] == 1; }

  Natural operator*(const Natural& o) const {
    Natural r;
    r.limbs.assign(limbs.size() + o.limbs.size(), 0);
    for (std::size_t i = 0; i < limbs.size(); ++i) {
      std::uint64_t carry = 0;
      for (std::size_t j = 0; j < o.limbs.size() || carry; ++j) {
        std::uint64_t v = r.limbs[i + j] + carry;
        if (j < o.limbs.size()) v += static_cast<std::uint64_t>(limbs[i]) * o.limbs[j];
        r.limbs[i + j] = static_cast<std::uint32_t>(v % base);
        carry = v / base;
      }
    }
    r.trim();
    return r;
  }
  /// -1, 0 or 1.
  int compare(const Natural& o) const {
    if (limbs.size() != o.limbs.size()) return limbs.size() < o.limbs.size() ? -1 : 1;
    for (std::size_t i = limbs.size(); i-- > 0;)
      if (limbs[i] != o.limbs[i]) return limbs[i] < o.limbs[i] ? -1 : 1;
    return 0;
  }
  void halve() {
    std::uint64_t rest = 0;
    for (std::size_t i = limbs.size(); i-- > 0;) {
      const std::uint64_t v = rest * base + limbs[i];
      limbs[i] = static_cast<std::uint32_t>(v / 2);
      rest = v % 2;
    }
    trim();
  }
  /// Subtracts o, which is not above this.
  void subtract(const Natural& o) {
    std::int64_t borrow = 0;
    for (std::size_t i = 0; i < limbs.size(); ++i) {
      std::int64_t v = static_cast<std::int64_t>(limbs[i]) - borrow -
                       (i < o.limbs.size() ? static_cast<std::int64_t>(o.limbs[i]) : 0);
      borrow = v < 0;
      if (v < 0) v += static_cast<std::int64_t>(base);
      limbs[i] = static_cast<std::uint32_t>(v);
    }
    trim();
  }
  static Natural power(std::uint32_t b, int n) {
    Natural r("1"), p(std::to_string(b));
    for (; n > 0; n /= 2) { if (n % 2) r = r * p; if (n > 1) p = p * p; }
    return r;
  }
  /// Whether two positive numbers have no common divisor above 1 (binary algorithm).
  static bool coprime(Natural a, Natural b) {
    if (a.even() && b.even()) return false;
    while (a.even()) a.halve();
    while (b.even()) b.halve();
    for (;;) {
      const int c = a.compare(b);
      if (c == 0) return a.one();
      Natural& big = c > 0 ? a : b;
      big.subtract(c > 0 ? b : a);
      while (big.even()) big.halve();
    }
  }
};

/// An exact fraction of any size.
struct Rational {
  bool negative = false;
  Natural num, den{std::string("1")};

  /// -1, 0 or 1.
  int compare(const Rational& o) const {
    const int s = num.zero() ? 0 : negative ? -1 : 1;
    const int t = o.num.zero() ? 0 : o.negative ? -1 : 1;
    if (s != t) return s < t ? -1 : 1;
    return s * (num * o.den).compare(o.num * den);
  }

  /// The number that a finite double holds.
  static Rational of(double x) {
    std::uint64_t bits;
    std::memcpy(&bits, &x, sizeof bits);
    const int field = static_cast<int>((bits >> 52) & 0x7FF);
    const std::uint64_t low = bits & ((std::uint64_t{1} << 52) - 1);
    const int e = (field == 0 ? 1 : field) - 1075;        // x = m * 2^e
    Rational r;
    r.negative = (bits >> 63) != 0;
    r.num = Natural(std::to_string(field == 0 ? low : low | (std::uint64_t{1} << 52)));
    if (r.num.zero()) return r;
    if (e > 0) r.num = r.num * Natural::power(2, e);
    else r.den = Natural::power(2, -e);
    return r;
  }

  /// A text "n" or "n/d".
  static Rational of(const std::string& s) {
    std::size_t p = !s.empty() && s[0] == '-' ? 1 : 0;
    const std::size_t slash = std::min(s.find('/'), s.size());
    const std::string n = s.substr(p, slash - p);
    const std::string d = slash < s.size() ? s.substr(slash + 1) : "1";
    auto digits = [](const std::string& t) {
      return !t.empty() && t.find_first_not_of("0123456789") == std::string::npos;
    };
    need(digits(n) && digits(d), "\"" + s + "\" is not a fraction");
    Rational r;
    r.negative = p == 1;
    r.num = Natural(n);
    r.den = Natural(d);
    need(!r.den.zero(), "\"" + s + "\" has denominator 0");
    return r;
  }

  /// A number of a certificate: a JSON number, read as the decimal that is written, or a text.
  static Rational of(const Node& v) {
    if (v.type == Node::Type::String) return of(v.text);
    need(v.type == Node::Type::Number, "a number is missing in a certificate");
    const std::string& s = v.text;
    const std::size_t p = s[0] == '-' ? 1 : 0;
    const std::size_t e = std::min(s.find_first_of("eE"), s.size());
    const std::size_t dot = std::min(s.find('.'), e);
    long ten = dot < e ? -static_cast<long>(e - dot - 1) : 0;
    constexpr std::size_t maxExponentDigits = 5;            // far above any number format
    if (e < s.size()) {
      need(s.size() - e - 1 <= maxExponentDigits + 1, "the number " + s + " is too large or small");
      ten += std::stol(s.substr(e + 1));
    }
    Rational r;
    r.negative = p == 1;
    r.num = Natural(s.substr(p, dot - p) + (dot < e ? s.substr(dot + 1, e - dot - 1) : ""));
    if (ten > 0) r.num = r.num * Natural::power(10, static_cast<int>(ten));
    if (ten < 0) r.den = Natural::power(10, static_cast<int>(-ten));
    return r;
  }
};

/// The place of a finite double among all doubles: a <= b exactly when rank(a) <= rank(b).
/// Comparing the bits keeps the guard right when the program is compiled with -ffast-math,
/// which lets a compiler assume that there is no NaN, and lets a processor read tiny numbers
/// as 0. -0 and 0 have the same place.
inline std::int64_t rank(double x) {
  std::int64_t bits;
  std::memcpy(&bits, &x, sizeof bits);
  return bits < 0 ? std::numeric_limits<std::int64_t>::min() - bits : bits;
}
constexpr std::int64_t infinityRank = std::int64_t{0x7FF} << 52;
inline bool finite(double x) { return rank(x) < infinityRank && rank(x) > -infinityRank; }
/// A float as a double, which is exact also where the processor reads tiny floats as 0.
inline double widen(float x) {
  std::uint32_t bits;
  std::memcpy(&bits, &x, sizeof bits);
  const std::uint32_t tiny = bits & 0x7FFFFFFF;
  if (tiny == 0 || tiny >= 0x00800000) return static_cast<double>(x);
  constexpr double unit = 1.0 / 1073741824 / 1073741824 / 1073741824 / 1073741824 / 536870912;
  return (bits >> 31 ? -1.0 : 1.0) * tiny * unit;         // unit = 2^-149
}
template <class T> double widen(T x) { return static_cast<double>(x); }
/// The double `steps` places after x.
inline double step(double x, int steps) {
  std::int64_t r = rank(x) + steps;
  if (r < 0) r = std::numeric_limits<std::int64_t>::min() - r;
  std::memcpy(&x, &r, sizeof x);
  return x;
}

/// A JSON number as the nearest double, whatever the locale of the program.
inline double toDouble(const Node& v) {
  need(v.type == Node::Type::Number, "an end for doubles is not a number");
  std::istringstream in(v.text);
  in.imbue(std::locale::classic());
  double x = 0;
  in >> x;
  need(finite(x), "an end for doubles is not finite");
  return x;
}

/// The shortest text of a double.
inline std::string show(double x) {
  if (!finite(x)) {
    std::uint64_t bits;
    std::memcpy(&bits, &x, sizeof bits);
    if (bits << 12) return "NaN";
    return bits >> 63 ? "-Infinity" : "Infinity";
  }
  char buf[32];
  return std::string(buf, std::to_chars(buf, buf + sizeof buf, x).ptr);
}

inline std::string readFile(const std::filesystem::path& path, const std::string& what) {
  std::ifstream f(path, std::ios::binary);
  need(static_cast<bool>(f) && !std::filesystem::is_directory(path), what);
  std::string s((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
  need(!f.bad(), what);
  return s;
}

/// Whether T is a list of numbers (std::vector, std::array, a span, an Eigen vector, ...).
template <class T, class = void> struct isRange : std::false_type {};
template <class T>
struct isRange<T, std::void_t<decltype(std::begin(std::declval<const T&>())),
                              decltype(std::end(std::declval<const T&>()))>> : std::true_type {};

/// The parameters of a function, of a lambda without auto, or of a std::function.
template <class F, class = void> struct Signature { static constexpr bool known = false; };
template <class R, class... A> struct Known {
  static constexpr bool known = true;
  using Return = R;
  using Parameters = std::tuple<A...>;
};
template <class R, class... A> struct Signature<R (*)(A...)> : Known<R, A...> {};
template <class R, class... A> struct Signature<R (*)(A...) noexcept> : Known<R, A...> {};
template <class M> struct Member;
template <class C, class R, class... A> struct Member<R (C::*)(A...)> : Known<R, A...> {};
template <class C, class R, class... A> struct Member<R (C::*)(A...) const> : Known<R, A...> {};
template <class C, class R, class... A> struct Member<R (C::*)(A...) noexcept> : Known<R, A...> {};
template <class C, class R, class... A>
struct Member<R (C::*)(A...) const noexcept> : Known<R, A...> {};
template <class F>
struct Signature<F, std::void_t<decltype(&F::operator())>> : Member<decltype(&F::operator())> {};

}  // namespace detail

/// Whether load_proof runs the checker again on the certificates.
enum class Mode {
  Check,   ///< yes: nothing in the files is trusted
  Stored   ///< no: the files are trusted, for a program in service (see docs/stored-proofs.md)
};

/// The proved range of one input, both ends included.
struct Range {
  std::string name;
  std::string low, high;           ///< the exact ends, as fractions
  double low_double, high_double;  ///< the same ends for a double: a range from low to high holds
                                   ///< exactly the doubles between these two
};

/// A function that can only be called inside the proved ranges; made by Proof::guard. A call has
/// the parameter types of the function, so a double given for a float parameter is rounded
/// first, and the guard looks at the number that the function reads.
template <class F, class Parameters> class Guarded;

/// A stored proof, read by load_proof: what was proved, and for which inputs. Copies are cheap.
class Proof {
 public:
  const std::string& name() const { return data_->name; }
  /// The claim, for people, such as "normal > alarm".
  const std::string& claim() const { return data_->claim; }
  /// "real" (rounding is not covered), a number format such as "binary32", or "integers".
  const std::string& arithmetic() const { return data_->arithmetic; }
  /// One SHA-256 for everything that was proved.
  const std::string& subject() const { return data_->subject; }
  /// What the proof assumes, and must be checked by other means.
  const std::vector<std::string>& evidence() const { return data_->evidence; }
  /// The proved range of each input, in order.
  const std::vector<Range>& domain() const { return data_->domain; }

  /// Whether the inputs are in the proved ranges: one number for each, or lists of numbers
  /// (std::vector, std::array, ...) that hold them in order. False for NaN.
  template <class... A> bool covers(const A&... inputs) const { return !outside(inputs...); }

  /// Throws OutsideProof unless the inputs are in the proved ranges.
  template <class... A> void require(const A&... inputs) const {
    if (const auto o = outside(inputs...)) {
      const Range& r = data_->domain[o->at];
      throw OutsideProof(r.name, o->value,
                         r.name + " = " + detail::show(o->value) +
                             " is outside the proved range, " + detail::show(r.low_double) +
                             " to " + detail::show(r.high_double) +
                             ": nothing is proved for this call (" + name() + ")");
    }
  }

  /// The function f, which can now only be called inside the proved ranges: another call throws
  /// OutsideProof and does not run f. Its parameters are the inputs in the order of domain().
  template <class F> auto guard(F f) const {
    using S = detail::Signature<F>;
    if constexpr (S::known) return Guarded<F, typename S::Parameters>(*this, std::move(f));
    else return Guarded<F, void>(*this, std::move(f));
  }

  /// The same, after a check that these are the names of the inputs, in this order: it notices
  /// parameters that were swapped. Throws std::invalid_argument if they are not.
  template <class F> auto guard(const std::vector<std::string>& names, F f) const {
    std::string all;
    bool same = names.size() == domain().size();
    for (std::size_t i = 0; i < domain().size(); ++i) {
      all += (i ? ", " : "") + domain()[i].name;
      same = same && names[i] == domain()[i].name;
    }
    if (!same)
      throw std::invalid_argument("englib::Proof::guard: the inputs of the proof " + name() +
                                  " are, in order: " + all);
    return guard(std::move(f));
  }

 private:
  struct Data {
    std::string name, claim, arithmetic, subject;
    std::vector<std::string> evidence;
    std::vector<Range> domain;
  };
  struct Outside { std::size_t at; double value; };
  std::shared_ptr<const Data> data_;

  explicit Proof(std::shared_ptr<const Data> d) : data_(std::move(d)) {}
  friend Proof load_proof(const std::filesystem::path&, Mode, const std::string&);

  template <class... A> std::optional<Outside> outside(const A&... inputs) const {
    std::size_t count = 0;
    std::optional<Outside> first;
    (look(inputs, count, first), ...);
    if (count != domain().size())
      throw std::invalid_argument("englib: the proof " + name() + " has " +
                                  std::to_string(domain().size()) + " inputs, not " +
                                  std::to_string(count));
    return first;
  }
  template <class T>
  void look(const T& x, std::size_t& count, std::optional<Outside>& first) const {
    if constexpr (std::is_arithmetic_v<T>) {
      static_assert(!std::is_same_v<T, bool>, "an input of a proof is a number, not a bool");
      const std::size_t i = count++;
      if (first || i >= domain().size()) return;
      const Range& r = domain()[i];
      const double d = detail::widen(x);
      const std::int64_t at = detail::rank(d), low = detail::rank(r.low_double),
                         high = detail::rank(r.high_double);
      // float and the usual integers are exact as a double. When x is not (a long double, an
      // integer above 2^53), it lies on one side of d: so d must not be an end itself.
      bool exact = true;
      if constexpr (std::numeric_limits<T>::digits > std::numeric_limits<double>::digits) {
        if constexpr (std::is_integral_v<T>) {
          constexpr double limit = 9007199254740992.0;      // 2^53
          exact = d < limit && d > -limit;
        } else {
          exact = static_cast<T>(d) == x;
        }
      }
      if (!detail::finite(d) || !(exact ? low <= at && at <= high : low < at && at < high))
        first = Outside{i, d};
    } else {
      static_assert(detail::isRange<T>::value,
                    "an input of a proof is a number, or a list with begin() and end()");
      for (const auto& v : x) look(v, count, first);
    }
  }
};

template <class F, class... A> class Guarded<F, std::tuple<A...>> {
 public:
  using Return = typename detail::Signature<F>::Return;
  Guarded(Proof proof, F f) : proof_(std::move(proof)), f_(std::move(f)) {}
  Return operator()(A... inputs) const {
    proof_.require(inputs...);
    return f_(std::forward<A>(inputs)...);
  }
  Return operator()(A... inputs) {
    proof_.require(inputs...);
    return f_(std::forward<A>(inputs)...);
  }
  const Proof& proof() const { return proof_; }

 private:
  Proof proof_;
  F f_;
};

/// For a function with auto parameters: it reads the inputs as they are given.
template <class F> class Guarded<F, void> {
 public:
  Guarded(Proof proof, F f) : proof_(std::move(proof)), f_(std::move(f)) {}
  template <class... A> decltype(auto) operator()(A&&... inputs) const {
    proof_.require(inputs...);
    return f_(std::forward<A>(inputs)...);
  }
  const Proof& proof() const { return proof_; }

 private:
  Proof proof_;
  F f_;
};

/// Reads a stored proof (a file that Python's englib.proved wrote, say), to guard a function:
///   englib::Proof pump = englib::load_proof("englib_proofs/pump.json");
///   auto answer = pump.guard({"flow", "vibration"}, network);   // any function of two numbers
///   answer(0.5, 0.2);                                           // or throws OutsideProof
/// Throws StaleProof if the file is missing, damaged, edited, or does not agree with its
/// certificates, or if it has another subject than the one given (a SHA-256, optional). With
/// Mode::Check it then runs the checker: NotProven if a certificate is refused, CheckerMissing
/// if there is no answer. It does not know which function you guard, and does not compare the
/// network and the claim with those of the certificate.
inline Proof load_proof(const std::filesystem::path& path, Mode mode,
                        const std::string& subject = "") {
  using namespace detail;
  const std::string dir = path.has_parent_path() ? path.parent_path().string() : ".";
  std::vector<std::string> files;
  auto data = std::make_shared<Proof::Data>();
  try {
    need(std::filesystem::exists(path), "there is no such file (prove the claim first)");
    const std::string raw = readFile(path, "it cannot be read");
    Node d = Reader(raw).read();
    need(d.type == Node::Type::Object && d.at("englibProof").type == Node::Type::Number,
         "it is not a stored proof");
    need(d.at("englibProof").text == "1",
         "its format is version " + d.at("englibProof").text +
             ", and this program reads version 1");
    std::set<std::string> fields = {"englibProof", "name", "function", "subject", "parts",
                                    "domain", "claim", "arithmetic", "evidence", "summary",
                                    "checker", "certificates"};
    if (d.find("networkFile")) {
      d.at("networkFile").fields({"file", "sha256"});
      fields.insert("networkFile");
    }
    d.fields(fields);
    data->name = d.at("name").string();
    data->subject = d.at("subject").string();
    data->arithmetic = d.at("arithmetic").string();
    for (const Node& e : d.at("evidence").array()) data->evidence.push_back(e.string());
    d.at("summary").string();
    d.at("checker").fields({"englib", "commit", "lean"});

    // The SHA-256 of each part, and one for all of them.
    const std::string& function = d.at("function").string();
    need(function == "network" || function == "formula",
         "it is about neither a network nor a formula");
    const Node& parts = d.at("parts");
    parts.fields({"arithmetic", "claim", "domain", function});
    std::string lines;                                         // sorted by key
    for (const char* key : {"arithmetic", "claim", "domain", function.c_str()})
      lines += std::string(key) + " " + parts.at(key).string() + "\n";
    need(sha256_hex(lines) == data->subject, "its subject does not agree with its parts");
    need(parts.at("arithmetic").text == data->arithmetic, "its arithmetic was edited");
    const Node& claim = d.at("claim");
    claim.fields({"text", "clauses"});
    data->claim = claim.at("text").string();
    std::string claimText = data->claim + "\n";
    for (const Node& c : claim.at("clauses").array()) claimText += c.string() + "\n";
    need(!claim.at("clauses").items.empty(), "it claims nothing");
    need(sha256_hex(claimText) == parts.at("claim").text, "its claim was edited");

    // The domain: exact ends, and the ends for doubles, which must be the nearest ones inside.
    std::vector<Rational> lows, highs;
    std::set<std::string> names;
    std::string domainText;
    for (const Node& o : d.at("domain").array()) {
      o.fields({"name", "low", "high", "lowDouble", "highDouble"});
      Range r{o.at("name").string(), o.at("low").string(), o.at("high").string(),
              toDouble(o.at("lowDouble")), toDouble(o.at("highDouble"))};
      need(names.insert(r.name).second, "two inputs have the name " + r.name);
      need(r.name.find('\n') == std::string::npos, "an input has a strange name");
      for (const std::string* s : {&r.low, &r.high}) {
        const Rational q = Rational::of(*s);
        const std::size_t p = q.negative ? 1 : 0, slash = s->find('/');
        const bool lowest =
            slash == std::string::npos
                ? *s == "0" || (*s)[p] != '0'
                : (*s)[p] != '0' && (*s)[slash + 1] != '0' && !q.den.one() &&
                      Natural::coprime(q.num, q.den);
        need(lowest, *s + " is not in lowest terms");
        (s == &r.low ? lows : highs).push_back(q);
      }
      need(lows.back().compare(highs.back()) <= 0, "the range of " + r.name + " is empty");
      auto beyond = [](double x, const Rational& end, int side) {  // x is past `end`, or infinite
        return !finite(x) || Rational::of(x).compare(end) * side > 0;
      };
      need(!beyond(r.low_double, lows.back(), -1) &&
               beyond(step(r.low_double, -1), lows.back(), -1) &&
               !beyond(r.high_double, highs.back(), 1) &&
               beyond(step(r.high_double, 1), highs.back(), 1),
           "the ends of " + r.name + " for doubles were edited");
      domainText += r.low + " " + r.high + " " + r.name + "\n";
      data->domain.push_back(std::move(r));
    }
    need(!data->domain.empty(), "it has no inputs");
    need(sha256_hex(domainText) == parts.at("domain").string(), "its domain was edited");

    // Each certificate: its bytes, and the box and the arithmetic that it is about.
    for (const Node& c : d.at("certificates").array()) {
      c.fields({"file", "sha256", "kind"});
      const std::string& file = c.at("file").string();
      need(!file.empty() && file != "." && file != ".." &&
               file.find_first_of(std::string("/\\:\0", 4)) == std::string::npos,
           "\"" + file + "\" is not the name of a file beside it");
      const std::string bytes = readFile(std::filesystem::path(dir) / file,
                                         "its certificate " + file + " cannot be read");
      need(sha256_hex(bytes) == c.at("sha256").string(), "its certificate " + file +
                                                             " was changed");
      const Node cert = Reader(bytes, {"kind", "inputs", "inputLow", "inputHigh", "format",
                                       "integers", "float"}).read();
      const std::string& kind = cert.at("kind").string();
      need(kind == c.at("kind").string(), "its certificate " + file + " is of another kind");
      static const std::set<std::string> networks = {
          "relu-bounds", "relu-float-bounds", "relu-proof", "relu-deployed", "net-graph-bounds",
          "net-graph-float-bounds", "net-graph-proof", "net-graph-deployed"};
      std::vector<Rational> boxLow, boxHigh;
      if (kind == "robust") {
        for (const Node& i : cert.at("inputs").array()) {
          boxLow.push_back(Rational::of(i.at("lo")));
          boxHigh.push_back(Rational::of(i.at("hi")));
        }
      } else {
        need(networks.count(kind) > 0, "a certificate of the kind " + kind + " cannot be used");
        for (const Node& v : cert.at("inputLow").array()) boxLow.push_back(Rational::of(v));
        for (const Node& v : cert.at("inputHigh").array()) boxHigh.push_back(Rational::of(v));
      }
      bool inside = boxLow.size() == lows.size() && boxHigh.size() == highs.size();
      for (std::size_t i = 0; inside && i < lows.size(); ++i)
        inside = boxLow[i].compare(lows[i]) <= 0 && highs[i].compare(boxHigh[i]) <= 0;
      need(inside, "its domain is wider than that of its certificate " + file);
      const std::string arithmetic =
          cert.find("integers") ? "integers"
          : kind == "relu-deployed" ? cert.at("float").at("format").string()
          : kind.find("float") != std::string::npos || kind.find("deployed") != std::string::npos
              ? cert.at("format").string() : "real";
      need(arithmetic == data->arithmetic, "its certificate " + file +
                                               " is about another arithmetic");
      files.push_back(file);
    }
    need(!files.empty(), "it has no certificate");
    need(subject.empty() || subject == data->subject,
         "it is not the proof that this program expects: its subject is " + data->subject);
  } catch (const std::runtime_error& e) {        // Damaged, or an error of the file system
    throw StaleProof(path.string(), "the stored proof " + path.string() + " cannot be used: " +
                                        e.what());
  }
  if (mode == Mode::Check) {
    const std::vector<Result> results = check_files(dir, files);
    for (std::size_t i = 0; i < files.size(); ++i) proved(results[i], nullptr, files[i] + ": ");
  }
  return Proof(std::move(data));
}

/// The same with the mode in the environment variable ENGLIB_MODE ("stored" or "check"), else
/// Mode::Check. ("auto" is a mode of Python, which can search a proof again; here it means
/// Mode::Check.)
inline Proof load_proof(const std::filesystem::path& path) {
  const std::string mode = detail::env("ENGLIB_MODE");
  if (!mode.empty() && mode != "stored" && mode != "check" && mode != "auto")
    throw std::invalid_argument("ENGLIB_MODE is \"" + mode + "\": use stored or check");
  return load_proof(path, mode == "stored" ? Mode::Stored : Mode::Check);
}

/// For a test: every stored proof of a folder can be used, and the checker proves it again.
/// Returns how many there are; throws as load_proof does, and std::invalid_argument if there is
/// none.
inline std::size_t require_proofs(const std::filesystem::path& dir, Mode mode = Mode::Check) {
  std::size_t count = 0;
  if (std::filesystem::is_directory(dir))
    for (const auto& f : std::filesystem::directory_iterator(dir)) {
      const std::string name = f.path().filename().string();
      auto ends = [&](const std::string& s) {
        return name.size() > s.size() && name.compare(name.size() - s.size(), s.size(), s) == 0;
      };
      if (!ends(".json") || ends(".cert.json")) continue;
      load_proof(f.path(), mode);
      ++count;
    }
  if (count == 0)
    throw std::invalid_argument("englib::require_proofs: no stored proof in " + dir.string());
  return count;
}

}  // namespace englib

#endif  // ENGLIB_HPP
