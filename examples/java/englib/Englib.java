// Englib.java: write Englib certificates from Java and check them. One file, no dependencies
// (Java 17 or later).
//
//   import static englib.Englib.*;
//   var cert = obj("kind", "noise-dose", "country", "US", "law", "29-cfr-1910-95",
//                  "periods", arr(obj("level", 90, "hours", 4),
//                                 obj("level", 95.5, "hours", q(5, 3))));
//   Result r = check(cert);                  // r.ok(), r.verdict(), r.error()
//
// obj(key, value, key, value, ...) is a JSON object (keys kept in order), arr(...) an array;
// values are strings, booleans, null, numbers, fractions, maps, lists and arrays. The checker
// reads every number exactly: an integer as it is, a double as the decimal Java writes for it
// (0.1 is read as exactly 1/10), a BigDecimal as its decimal, and q(n, d) as the exact fraction
// n/d in lowest terms, written "n/d" (or n when d is 1). Infinities and NaN are refused.
//
// check() writes the certificates to a temporary folder and runs the checker with --json:
//   * the container image given, else the one in ENGLIB_IMAGE, run with docker (or the program
//     in ENGLIB_CONTAINER_TOOL, such as podman);
//   * else the program in ENGLIB_CHECK, else ENGLIB_HOME/scripts/englib-check, else the program
//     of the jar englib-check (io.github.englib-community) when it is on the class path, else
//     englib-check on the PATH.
// It throws IllegalStateException when the checker cannot run. A refused certificate is not an
// error: r.ok() is false and r.error() says why.
//
// Arrays in files (docs/certificate-format.md, "Arrays in files"): wherever a certificate gives
// an array of numbers, it may give instead the reference that arrayFile returns after writing
// a NumPy .npy file (double[] or double[][] as float64, long[] or long[][] as int64) in the
// certificate's folder:
//   var mass = arrayFile(dir, "arrays/mass.npy", new double[] {1, 2, 0.5});
// Such a certificate is written to that folder and checked there with checkFiles(dir, names,
// image); sha256Hex gives the SHA-256 of any bytes.
//
// A proved certificate means the stated model and data meet the check of its kind, not that a
// real object is safe. See DISCLAIMER.md.

package englib;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.UncheckedIOException;
import java.math.BigInteger;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.attribute.PosixFilePermissions;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.HexFormat;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

public final class Englib {
  private Englib() {}

  /** An exact fraction num/den, den > 0, in lowest terms. */
  public record Fraction(BigInteger num, BigInteger den) {}

  /** The checker's answer for one certificate. */
  public record Result(boolean ok, String kind, String verdict, String error, String json) {}

  /** The fraction n/d in lowest terms (throws on d = 0). */
  public static Fraction q(BigInteger n, BigInteger d) {
    if (d.signum() == 0) throw new ArithmeticException("englib.q: zero denominator");
    if (d.signum() < 0) { n = n.negate(); d = d.negate(); }
    BigInteger g = n.gcd(d);
    return g.compareTo(BigInteger.ONE) > 0 ? new Fraction(n.divide(g), d.divide(g))
                                           : new Fraction(n, d);
  }

  /** The fraction n/d in lowest terms. */
  public static Fraction q(long n, long d) { return q(BigInteger.valueOf(n), BigInteger.valueOf(d)); }

  /** The fraction n/1. */
  public static Fraction q(long n) { return q(n, 1); }

  /** A JSON object from alternating keys and values. */
  public static Map<String, Object> obj(Object... keysAndValues) {
    if (keysAndValues.length % 2 != 0)
      throw new IllegalArgumentException("englib.obj: a key without a value");
    Map<String, Object> m = new LinkedHashMap<>();
    for (int i = 0; i < keysAndValues.length; i += 2) {
      if (!(keysAndValues[i] instanceof String key))
        throw new IllegalArgumentException("englib.obj: key " + keysAndValues[i] + " is not a string");
      m.put(key, keysAndValues[i + 1]);
    }
    return m;
  }

  /** A JSON array. */
  public static List<Object> arr(Object... items) { return new ArrayList<>(Arrays.asList(items)); }

  /** The compact JSON text of a value; refuses infinite and NaN numbers. */
  public static String dump(Object value) {
    StringBuilder out = new StringBuilder();
    write(out, value);
    return out.toString();
  }

  private static void write(StringBuilder out, Object v) {
    if (v == null) out.append("null");
    else if (v instanceof Boolean b) out.append(b);
    else if (v instanceof String s) quote(out, s);
    else if (v instanceof Fraction f) {
      if (f.den().equals(BigInteger.ONE)) out.append(f.num());
      else out.append('"').append(f.num()).append('/').append(f.den()).append('"');
    }
    else if (v instanceof Integer || v instanceof Long || v instanceof Short || v instanceof Byte
             || v instanceof BigInteger || v instanceof java.math.BigDecimal) out.append(v);
    else if (v instanceof Double || v instanceof Float) {
      double x = ((Number) v).doubleValue();
      if (!Double.isFinite(x))
        throw new IllegalArgumentException("englib: " + x + " has no exact value");
      out.append(Double.toString(x));  // a decimal that gives x back, read exactly
    }
    else if (v instanceof Number n)
      throw new IllegalArgumentException("englib: " + n + " is not a number Englib can write");
    else if (v instanceof Map<?, ?> m) {
      out.append('{');
      boolean first = true;
      for (Map.Entry<?, ?> e : m.entrySet()) {
        if (!first) out.append(',');
        first = false;
        quote(out, String.valueOf(e.getKey()));
        out.append(':');
        write(out, e.getValue());
      }
      out.append('}');
    } else if (v instanceof Collection<?> c) {
      out.append('[');
      boolean first = true;
      for (Object x : c) {
        if (!first) out.append(',');
        first = false;
        write(out, x);
      }
      out.append(']');
    } else if (v instanceof Object[] a) write(out, Arrays.asList(a));
    else throw new IllegalArgumentException("englib: cannot write a " + v.getClass().getName());
  }

  private static void quote(StringBuilder out, String s) {
    out.append('"');
    for (char c : s.toCharArray()) {
      switch (c) {
        case '"' -> out.append("\\\"");
        case '\\' -> out.append("\\\\");
        case '\n' -> out.append("\\n");
        case '\t' -> out.append("\\t");
        default -> {
          if (c < 0x20) out.append(String.format("\\u%04x", (int) c));
          else out.append(c);
        }
      }
    }
    out.append('"');
  }

  /** The SHA-256 digest of bytes, as 64 lowercase hexadecimal digits (Java's MessageDigest). */
  public static String sha256Hex(byte[] bytes) {
    try {
      return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes));
    } catch (NoSuchAlgorithmException e) {
      throw new IllegalStateException("englib: this Java has no SHA-256", e);  // every Java has
    }
  }

  /** The element size of float64 and int64, in bytes. */
  private static final int WORD = 8;

  /**
   * Writes values as the NumPy file dir/name of float64 numbers and returns the reference to put
   * in a certificate in place of the array: {"file": name, "sha256": ...}. shape is the length
   * when omitted, {rows, cols} for a matrix given row by row (any shape whose product is the
   * number of values works). name is relative to the certificate's folder dir, without "..";
   * its folders are made if missing. The checker reads each double exactly as the binary
   * fraction it is (0.1 is not 1/10): only dyadic fractions such as 7/8 are kept exactly.
   * Throws IllegalArgumentException on an infinity or NaN, UncheckedIOException if the file
   * cannot be written.
   */
  public static Map<String, Object> arrayFile(Path dir, String name, double[] values,
                                              int... shape) {
    ByteBuffer data = ByteBuffer.allocate(values.length * WORD).order(ByteOrder.LITTLE_ENDIAN);
    for (double x : values) {
      if (!Double.isFinite(x))
        throw new IllegalArgumentException("englib.arrayFile: " + x + " has no exact value");
      data.putDouble(x);
    }
    return writeNpy(dir, name, "<f8", shape, values.length, data.array());
  }

  /** Writes values as the NumPy file dir/name of int64 numbers and returns its reference, as
   * arrayFile does for doubles (for indices, counts and other integers). */
  public static Map<String, Object> arrayFile(Path dir, String name, long[] values,
                                              int... shape) {
    ByteBuffer data = ByteBuffer.allocate(values.length * WORD).order(ByteOrder.LITTLE_ENDIAN);
    for (long x : values) data.putLong(x);
    return writeNpy(dir, name, "<i8", shape, values.length, data.array());
  }

  /** Writes a matrix of doubles, given row by row (all rows of one length), as arrayFile does. */
  public static Map<String, Object> arrayFile(Path dir, String name, double[][] rows) {
    int cols = rows.length == 0 ? 0 : rows[0].length;
    double[] flat = new double[rows.length * cols];
    for (int i = 0; i < rows.length; i++) {
      if (rows[i].length != cols)
        throw new IllegalArgumentException("englib.arrayFile: rows of different lengths");
      System.arraycopy(rows[i], 0, flat, i * cols, cols);
    }
    return arrayFile(dir, name, flat, rows.length, cols);
  }

  /** Writes a matrix of longs, given row by row (all rows of one length), as arrayFile does. */
  public static Map<String, Object> arrayFile(Path dir, String name, long[][] rows) {
    int cols = rows.length == 0 ? 0 : rows[0].length;
    long[] flat = new long[rows.length * cols];
    for (int i = 0; i < rows.length; i++) {
      if (rows[i].length != cols)
        throw new IllegalArgumentException("englib.arrayFile: rows of different lengths");
      System.arraycopy(rows[i], 0, flat, i * cols, cols);
    }
    return arrayFile(dir, name, flat, rows.length, cols);
  }

  /**
   * Writes data (count elements, little-endian, C order) as the NumPy file dir/name, format
   * version 1.0 with the element type descr, as the Python helper array_file does, and returns
   * the reference {"file": name, "sha256": ...}. The shape is {count} when empty; its product
   * must be count.
   */
  private static Map<String, Object> writeNpy(Path dir, String name, String descr, int[] shape,
                                              int count, byte[] data) {
    if (shape.length == 0) shape = new int[] {count};
    long n = 1;
    for (int d : shape) n *= d;
    if (n != count)
      throw new IllegalArgumentException("englib.arrayFile: the shape and the size differ");
    Path rel = Path.of(name);
    if (name.isEmpty() || rel.isAbsolute())
      throw new IllegalArgumentException("englib.arrayFile: " + name + " is not a relative path");
    for (Path part : rel)
      if (part.toString().equals(".."))
        throw new IllegalArgumentException("englib.arrayFile: \"..\" in " + name);
    StringBuilder dims = new StringBuilder();
    for (int i = 0; i < shape.length; i++) dims.append(i > 0 ? ", " : "").append(shape[i]);
    if (shape.length == 1) dims.append(',');
    StringBuilder header = new StringBuilder("{'descr': '" + descr
        + "', 'fortran_order': False, 'shape': (" + dims + "), }");
    // NumPy format 1.0: magic (6 bytes), version (2), header length (2), header ending in a
    // newline and padded with spaces so that the data start at a multiple of 64 bytes.
    final int prefix = 10, align = 64;
    int pad = (align - (prefix + header.length() + 1) % align) % align;
    header.append(" ".repeat(pad)).append('\n');
    byte[] head = header.toString().getBytes(StandardCharsets.US_ASCII);
    ByteArrayOutputStream blob = new ByteArrayOutputStream();
    blob.write(0x93);
    blob.writeBytes("NUMPY".getBytes(StandardCharsets.US_ASCII));
    blob.write(1);                         // major version
    blob.write(0);                         // minor version
    blob.write(head.length & 0xff);        // header length, 2 bytes little-endian
    blob.write(head.length >>> 8);
    blob.writeBytes(head);
    blob.writeBytes(data);
    byte[] bytes = blob.toByteArray();
    Path path = dir.resolve(rel);
    try {
      if (path.getParent() != null) Files.createDirectories(path.getParent());
      Files.write(path, bytes);
    } catch (IOException e) {
      throw new UncheckedIOException("englib.arrayFile: " + path, e);
    }
    return obj("file", name, "sha256", sha256Hex(bytes));
  }

  /** The value of a top-level key in one line of the checker's JSON ("" if absent). */
  static String field(String line, String key) {
    int p = line.indexOf("\"" + key + "\"");
    if (p < 0) return "";
    p = line.indexOf(':', p) + 1;
    while (p < line.length() && line.charAt(p) == ' ') p++;
    if (p >= line.length()) return "";
    if (line.charAt(p) != '"') {
      int e = p;
      while (e < line.length() && line.charAt(e) != ',' && line.charAt(e) != '}') e++;
      return line.substring(p, e).trim();
    }
    StringBuilder out = new StringBuilder();
    for (p++; p < line.length() && line.charAt(p) != '"'; p++) {
      char c = line.charAt(p);
      if (c != '\\' || p + 1 >= line.length()) { out.append(c); continue; }
      c = line.charAt(++p);
      switch (c) {
        case 'n' -> out.append('\n');
        case 't' -> out.append('\t');
        case 'u' -> {
          out.append((char) Integer.parseInt(line.substring(p + 1, p + 5), 16));
          p += 4;
        }
        default -> out.append(c);
      }
    }
    return out.toString();
  }

  private static String env(String name) {
    String v = System.getenv(name);
    return v == null ? "" : v;
  }

  /** The program of the jar englib-check if it is on the class path, else "englib-check". */
  private static String packaged() {
    try {
      return Class.forName("englib.check.EnglibCheck").getMethod("path").invoke(null).toString();
    } catch (ReflectiveOperationException | LinkageError e) {
      return "englib-check";
    }
  }

  /**
   * Checks certificate files already written in the folder dir, with the array files they refer
   * to (paths relative to dir): one Result per name, in order. With a container image, dir is
   * mounted read-only as the container's /work, so the names must not leave it. Throws
   * IllegalStateException when the checker cannot run, as checkAll does.
   */
  public static List<Result> checkFiles(Path dir, List<String> names, String image) {
    if (image == null || image.isEmpty()) image = env("ENGLIB_IMAGE");
    List<String> cmd = new ArrayList<>();
    if (!image.isEmpty()) {
      String tool = env("ENGLIB_CONTAINER_TOOL");
      cmd.addAll(List.of(tool.isEmpty() ? "docker" : tool, "run", "--rm", "-v",
                         dir.toAbsolutePath() + ":/work:ro", image, "--json"));
      cmd.addAll(names);
    } else {
      String checker = env("ENGLIB_CHECK");
      if (checker.isEmpty() && !env("ENGLIB_HOME").isEmpty())
        checker = env("ENGLIB_HOME") + "/scripts/englib-check";
      cmd.add(checker.isEmpty() ? packaged() : checker);
      cmd.add("--json");
      for (String n : names) cmd.add(dir.resolve(n).toString());
    }
    try {
      Process p = new ProcessBuilder(cmd).redirectError(ProcessBuilder.Redirect.DISCARD).start();
      String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
      int code = p.waitFor();
      if (code != 0 && code != 1)
        throw new IllegalStateException("englib.check: the checker did not run: " + cmd);
      List<Result> results = new ArrayList<>();
      for (String line : out.split("\n")) {
        if (line.isBlank() || results.size() == names.size()) continue;
        results.add(new Result("true".equals(field(line, "ok")), field(line, "kind"),
                               field(line, "verdict"), field(line, "error"), line));
      }
      if (results.size() != names.size())
        throw new IllegalStateException(
            "englib.check: the checker gave no answer for some certificates");
      return results;
    } catch (IOException e) {
      throw new IllegalStateException("englib.check: " + e.getMessage(), e);
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      throw new IllegalStateException("englib.check: interrupted", e);
    }
  }

  /**
   * Checks certificates with the Lean checker; one Result per certificate, in order. They are
   * written to a temporary folder, removed afterwards, so they cannot refer to array files:
   * write those certificates to a folder and use checkFiles.
   */
  public static List<Result> checkAll(List<?> certs, String image) {
    if (image == null || image.isEmpty()) image = env("ENGLIB_IMAGE");
    Path dir = null;
    try {
      dir = Files.createTempDirectory("englib-");
      List<String> names = new ArrayList<>();
      for (int j = 0; j < certs.size(); j++) {
        names.add("cert" + j + ".json");
        Files.writeString(dir.resolve(names.get(j)), dump(certs.get(j)) + "\n");
      }
      if (!image.isEmpty()) {
        Files.setPosixFilePermissions(dir, PosixFilePermissions.fromString("rwxr-xr-x"));
        for (String n : names)
          Files.setPosixFilePermissions(dir.resolve(n),
                                        PosixFilePermissions.fromString("rw-r--r--"));
      }
      return checkFiles(dir, names, image);
    } catch (IOException e) {
      throw new IllegalStateException("englib.check: " + e.getMessage(), e);
    } finally {
      if (dir != null) {
        try (var files = Files.list(dir)) {
          for (Path f : files.toList()) Files.deleteIfExists(f);
          Files.deleteIfExists(dir);
        } catch (IOException ignored) {
          // a temporary folder left behind is harmless
        }
      }
    }
  }

  /** Checks certificates with the checker found as described above. */
  public static List<Result> checkAll(List<?> certs) { return checkAll(certs, ""); }

  /** Checks one certificate. */
  public static Result check(Object cert, String image) { return checkAll(List.of(cert), image).get(0); }

  /** Checks one certificate with the checker found as described above. */
  public static Result check(Object cert) { return check(cert, ""); }
}
