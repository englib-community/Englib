// Englib.java: write Englib certificates from Java and check them. One file, no dependencies
// (Java 17 or later).
//
//   import static englib.Englib.*;
//   var cert = obj("kind", "noise-dose", "country", "US", "law", "29-cfr-1910-95",
//                  "periods", arr(obj("level", 90, "hours", 4),
//                                 obj("level", 94.5, "hours", q(5, 3))));
//   require(cert);                           // nothing if proved, else NotProvenException
//   Result r = check(cert);                  // or look: r.ok(), r.verdict(), r.error()
// Some certificates prove bad news, such as the verdict "mechanism" (some load cannot be carried).
// require throws for them too, unless this is what you expect: require(cert, "mechanism").
//
// A proof about a function, stored in a file, guards each call (docs/other-languages.md):
//   record Operating(float flow, float vibration) {}      // the inputs, found by their names
//   Proof pump = Proof.load(Path.of("englib_proofs/pump.json"));
//   Function<Operating, Answer> answer = pump.guard(Operating.class, network::run);
//   answer.apply(new Operating(0.5f, 0.2f));              // or throws OutsideProofException
//
// Every failure is an EnglibException (an IllegalStateException), of one of these types:
// NotProvenException, OutsideProofException, StaleProofException (the stored proof cannot be used)
// and CheckerMissingException (nothing was decided).
//
// obj(key, value, key, value, ...) is a JSON object (keys kept in order), arr(...) an array;
// values are strings, booleans, null, numbers, fractions, maps, lists, arrays and records. The
// checker reads every number exactly: an integer as it is, a double as the decimal Java writes for it
// (0.1 is read as exactly 1/10), a BigDecimal as its decimal, and q(n, d) as the exact fraction
// n/d in lowest terms, written "n/d" (or n when d is 1). Infinities and NaN are refused.
//
// check() writes the certificates to a temporary folder and runs the checker with --json:
//   * the container image given, else the one in ENGLIB_IMAGE, run with docker (or the program
//     in ENGLIB_CONTAINER_TOOL, such as podman);
//   * else the program in ENGLIB_CHECK, else ENGLIB_HOME/scripts/englib-check, else the program
//     of the jar englib-check (io.github.englib-community) when it is on the class path, else
//     englib-check on the PATH.
// It throws CheckerMissingException when the checker cannot run. A refused certificate is not an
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
import java.lang.reflect.Array;
import java.lang.reflect.InaccessibleObjectException;
import java.lang.reflect.RecordComponent;
import java.math.BigDecimal;
import java.math.BigInteger;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.CharacterCodingException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.nio.file.attribute.PosixFilePermissions;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.HashSet;
import java.util.HexFormat;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.function.DoubleBinaryOperator;
import java.util.function.DoubleUnaryOperator;
import java.util.function.Function;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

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
             || v instanceof BigInteger || v instanceof BigDecimal) out.append(v);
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
    else if (v.getClass().isArray()) {                      // double[], int[], ...
      out.append('[');
      for (int i = 0; i < Array.getLength(v); i++) {
        if (i > 0) out.append(',');
        write(out, Array.get(v, i));
      }
      out.append(']');
    } else if (v instanceof Record r) write(out, members(r));   // its components, by name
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
   * CheckerMissingException when the checker cannot run, as checkAll does.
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
        throw new CheckerMissingException("the Englib checker did not run (exit status " + code
                                          + "): " + cmd, null);
      List<Result> results = new ArrayList<>();
      for (String line : out.split("\n")) {
        if (line.isBlank() || results.size() == names.size()) continue;
        results.add(new Result("true".equals(field(line, "ok")), field(line, "kind"),
                               field(line, "verdict"), field(line, "error"), line));
      }
      if (results.size() != names.size())
        throw new CheckerMissingException(
            "the Englib checker gave no answer for some certificates", null);
      return results;
    } catch (IOException e) {
      throw new CheckerMissingException("the Englib checker was not found or did not start ("
          + e.getMessage() + "): add the jars englib-check to the class path, or set ENGLIB_CHECK "
          + "to its path", e);
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      throw new CheckerMissingException("englib.check: interrupted", e);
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
      throw new CheckerMissingException("englib.check: " + e.getMessage(), e);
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

  // ---------------------------------------------------------------------------------------------
  // require, and the failures
  // ---------------------------------------------------------------------------------------------

  /** A failure of Englib: catch this type for all of them, or one of its four subclasses. */
  public abstract static class EnglibException extends IllegalStateException {
    private static final long serialVersionUID = 1;
    EnglibException(String message, Throwable cause) { super(message, cause); }
  }

  /**
   * The checker refused the certificate: the claim may still be true. Or it accepted it, and the
   * verdict is not the one hoped for (see {@link #require(Object)}).
   */
  public static final class NotProvenException extends EnglibException {
    private static final long serialVersionUID = 1;
    private final String kind, reason, verdict;
    NotProvenException(String kind, String reason, String verdict) {
      super((verdict.isEmpty() ? "not proved (" : "not the verdict hoped for (") + kind + "): "
            + reason, null);
      this.kind = kind;
      this.reason = reason;
      this.verdict = verdict;
    }
    /** The verdict of an accepted certificate; empty if it was refused. */
    public String verdict() { return verdict; }
    /** The certificate kind. */
    public String kind() { return kind; }
    /** Why it was refused, often with a fix. */
    public String reason() { return reason; }
  }

  /** This call is not covered by the proof: an input outside of the proved ranges, or NaN. */
  public static final class OutsideProofException extends EnglibException {
    private static final long serialVersionUID = 1;
    private final String input;
    private final Number value;
    OutsideProofException(Range range, Number value, String proof) {
      super(range.name() + " = " + value + " is outside the proved range, " + range.lowDouble()
            + " to " + range.highDouble() + ": nothing is proved for this call (" + proof + ")",
            null);
      this.input = range.name();
      this.value = value;
    }
    /** The name of the input. */
    public String input() { return input; }
    /** The number that it was given. */
    public Number value() { return value; }
  }

  /**
   * The stored proof cannot be used: missing, damaged, edited, or not the one expected. Nothing
   * was decided about the claim.
   */
  public static final class StaleProofException extends EnglibException {
    private static final long serialVersionUID = 1;
    StaleProofException(String proof, String reason, Throwable cause) {
      super("the stored proof " + proof + " cannot be used: " + reason, cause);
    }
  }

  /** The checker is missing or gave no clear answer. Nothing was decided about the claim. */
  public static final class CheckerMissingException extends EnglibException {
    private static final long serialVersionUID = 1;
    CheckerMissingException(String message, Throwable cause) { super(message, cause); }
  }

  /**
   * Checks one certificate and throws unless it is proved: {@link NotProvenException} when the
   * checker refuses it, {@link CheckerMissingException} when there is no answer. Returns the
   * answer, for its verdict. In a test of any framework, this one call is the assertion.
   *
   * <p>Some certificates prove bad news, such as "ALARM" or "mechanism": the certificate is right,
   * and something is wrong with what it is about. They throw {@link NotProvenException} too;
   * {@link #require(Object, String)} says that this is expected.
   */
  public static Result require(Object cert) { return proved(check(cert), "", null); }

  /** The same when the certificate must have the given verdict: any other one throws. */
  public static Result require(Object cert, String verdict) {
    return proved(check(cert), "", Objects.requireNonNull(verdict));
  }

  /** {@link #require(Object)} for a certificate in a file, with the array files beside it. */
  public static Result require(Path file) { return proved(checkFile(file), file + ": ", null); }

  /** {@link #require(Object, String)} for a certificate in a file. */
  public static Result require(Path file, String verdict) {
    return proved(checkFile(file), file + ": ", Objects.requireNonNull(verdict));
  }

  private static Result checkFile(Path file) {
    if (!Files.isRegularFile(file))
      throw new IllegalArgumentException("englib.require: there is no file " + file);
    return checkFiles(folder(file), List.of(file.getFileName().toString()), "").get(0);
  }

  /**
   * Verdicts of accepted certificates that are bad news: the certificate is right, and what it
   * shows is that something is wrong, or not decided. Those of docs/verdicts.json.
   */
  private static final Set<String> BAD_NEWS = Set.of("ALARM", "ambiguous", "k-bounded", "mechanism",
      "passive-with-shortage", "cannot-balance", "no-shakedown", "supercritical", "unsat-over-reals",
      "requirement-violated", "infeasible",
      "limits-in-conflict", "hypothesis-rejected",
            "probability-too-high");

  /** The answer, if it is accepted with the expected verdict (null: any that is not bad news). */
  private static Result proved(Result r, String before, String expected) {
    if (!r.ok()) throw new NotProvenException(r.kind(), before + r.error(), "");
    String is = r.verdict();
    if (expected == null ? !BAD_NEWS.contains(is) : is.equals(expected)) return r;
    String why = expected != null ? "; \"" + expected + "\" was expected"
        : ": " + field(r.json(), "summary").split("; evidence still needed")[0]
          + " (if this is what you expect, write require(..., \"" + is + "\"))";
    throw new NotProvenException(r.kind(), before + "the certificate is right, and its verdict is "
                                           + "\"" + is + "\"" + why, is);
  }

  private static Path folder(Path file) { return file.toAbsolutePath().getParent(); }

  /**
   * For a test: every stored proof of a folder can be used, and the checker proves it again.
   * <pre>{@code
   * @Test void storedProofs() { Englib.requireProofs(Path.of("englib_proofs")); }
   * }</pre>
   * Returns how many there are; IllegalArgumentException if there is none.
   */
  public static int requireProofs(Path dir) {
    List<Path> proofs;
    try (var files = Files.list(dir)) {
      proofs = files.filter(f -> f.toString().endsWith(".json")
                                 && !f.toString().endsWith(".cert.json")).sorted().toList();
    } catch (IOException e) {
      throw new IllegalArgumentException("englib.requireProofs: cannot read " + dir, e);
    }
    if (proofs.isEmpty())
      throw new IllegalArgumentException("englib.requireProofs: no stored proof in " + dir);
    proofs.forEach(f -> Proof.load(f, Mode.CHECK));
    return proofs.size();
  }

  // ---------------------------------------------------------------------------------------------
  // Stored proofs (docs/stored-proofs.md)
  // ---------------------------------------------------------------------------------------------

  /** Whether {@link Proof#load(Path, Mode)} runs the checker again on the certificates. */
  public enum Mode {
    /** Yes: nothing in the files is trusted. */
    CHECK,
    /** No: the files are trusted, for a program in service (see docs/stored-proofs.md). */
    STORED
  }

  /**
   * The proved range of one input, both ends included: the exact ends, and the same ends for a
   * double (the least and the greatest double in the range).
   */
  public record Range(String name, Fraction low, Fraction high,
                      double lowDouble, double highDouble) {
    /** Whether the range holds x, compared exactly; false for NaN. */
    boolean holds(Number x) {
      if (x instanceof Double || x instanceof Float || x instanceof Integer || x instanceof Short
          || x instanceof Byte) {
        double d = x.doubleValue();                       // exact for these types
        return lowDouble <= d && d <= highDouble;
      }
      if (x instanceof Long || x instanceof BigInteger || x instanceof BigDecimal) {
        BigDecimal d = new BigDecimal(x.toString());
        return d.multiply(new BigDecimal(low.den())).compareTo(new BigDecimal(low.num())) >= 0
            && d.multiply(new BigDecimal(high.den())).compareTo(new BigDecimal(high.num())) <= 0;
      }
      throw new IllegalArgumentException("englib: " + name + " = " + x + " is not a number that "
                                         + "can be compared exactly");
    }
  }

  /**
   * A stored proof: what was proved about a function, and for which inputs. It guards the function,
   * so that it runs only where something is proved:
   * <pre>{@code
   * record Operating(float flow, float vibration) {}
   *
   * Proof pump = Proof.load(Path.of("englib_proofs/pump.json"));
   * Function<Operating, Answer> answer = pump.guard(Operating.class, network::run);
   * answer.apply(new Operating(0.5f, 0.2f));      // or throws OutsideProofException
   * }</pre>
   * It does not know which function you guard, and does not compare the network and the claim with
   * those of the certificate. Immutable, so usable from many threads.
   */
  public static final class Proof {
    private final String name, claim, arithmetic, subject;
    private final List<String> evidence;
    private final List<Range> domain;

    private Proof(StoredProofFile f) {
      name = f.name;
      claim = f.claim;
      arithmetic = f.arithmetic;
      subject = f.subject;
      evidence = List.copyOf(f.evidence);
      domain = List.copyOf(f.domain);
    }

    /**
     * Reads a stored proof (a file that Python's englib.proved wrote, say). The environment
     * variable ENGLIB_MODE, "stored" or "check", says whether the files are trusted; without it the
     * checker runs again on the certificates, as with {@link Mode#CHECK}.
     */
    public static Proof load(Path file) {
      return switch (env("ENGLIB_MODE")) {
        case "stored" -> load(file, Mode.STORED);
        case "check", "auto", "" -> load(file, Mode.CHECK);   // auto: Python can search again
        default -> throw new IllegalArgumentException(
            "ENGLIB_MODE is \"" + env("ENGLIB_MODE") + "\": use stored or check");
      };
    }

    /**
     * Reads a stored proof in the given mode. {@link StaleProofException} if the file is missing,
     * damaged, edited, or does not agree with its certificates. With {@link Mode#CHECK} it then
     * runs the checker: {@link NotProvenException} if it refuses a certificate,
     * {@link CheckerMissingException} if there is no answer.
     */
    public static Proof load(Path file, Mode mode) {
      StoredProofFile f = new StoredProofFile();
      try {
        f.read(file);
      } catch (Damaged e) {
        throw new StaleProofException(file.toString(), e.getMessage(), e.getCause());
      }
      if (mode == Mode.CHECK) {
        List<Result> results = checkFiles(folder(file), f.files, "");
        for (int i = 0; i < results.size(); i++)
          proved(results.get(i), f.files.get(i) + ": ", null);
      }
      return new Proof(f);
    }

    /**
     * This proof, if it has the subject (a SHA-256) that the program expects; else
     * {@link StaleProofException}.
     */
    public Proof withSubject(String expected) {
      if (!subject.equals(expected))
        throw new StaleProofException(name, "this program expects another proof: its subject is "
                                            + subject, null);
      return this;
    }

    /** The name of the function, for people. */
    public String name() { return name; }
    /** The claim, for people, such as "normal &gt; alarm". */
    public String claim() { return claim; }
    /** "real" (rounding is not covered), a number format such as "binary32", or "integers". */
    public String arithmetic() { return arithmetic; }
    /** One SHA-256 for everything that was proved. */
    public String subject() { return subject; }
    /** What the proof assumes, and must be checked by other means. */
    public List<String> evidence() { return evidence; }
    /** The proved range of each input, in order. */
    public List<Range> domain() { return domain; }

    /** Whether the inputs, in the order of the proof, are in the proved ranges; false for NaN. */
    public boolean covers(double... inputs) { return outside(boxed(inputs)) < 0; }

    /** Whether the inputs, given by name, are in the proved ranges; false for NaN. */
    public boolean covers(Map<String, ? extends Number> inputs) {
      return outside(ordered(inputs)) < 0;
    }

    /** Whether the components of a record, by their names, are in the proved ranges. */
    public boolean covers(Record inputs) { return covers(components(inputs)); }

    /**
     * Throws {@link OutsideProofException} unless the inputs, in the order of the proof, are in
     * the proved ranges.
     */
    public void require(double... inputs) { require(boxed(inputs)); }

    /** The same for inputs given by name. */
    public void require(Map<String, ? extends Number> inputs) { require(ordered(inputs)); }

    /** The same for the components of a record, by their names. */
    public void require(Record inputs) { require(components(inputs)); }

    /**
     * The function f, which now runs only inside the proved ranges: another call throws
     * {@link OutsideProofException}. The components of the record are the inputs, found by name in
     * any order. With float components, the numbers are compared after rounding, as f reads them.
     */
    public <I extends Record, R> Function<I, R> guard(Class<I> type,
                                                      Function<? super I, ? extends R> f) {
      Set<String> given = new TreeSet<>(), own = new TreeSet<>();
      for (RecordComponent c : type.getRecordComponents()) given.add(c.getName());
      for (Range r : domain) own.add(r.name());
      if (!given.equals(own))
        throw new IllegalArgumentException("englib: the proof " + name + " has the inputs " + own
            + ", and " + type.getSimpleName() + " has the components " + given);
      return inputs -> {
        require(inputs);
        return f.apply(inputs);
      };
    }

    /** The function f of one input, which now runs only inside the proved range. */
    public DoubleUnaryOperator guard(DoubleUnaryOperator f) {
      size(1);
      return x -> {
        require(x);
        return f.applyAsDouble(x);
      };
    }

    /**
     * The function f of two inputs, in the order of the proof, which now runs only inside the
     * proved ranges. A record (see the other guard) cannot swap them by mistake.
     */
    public DoubleBinaryOperator guard(DoubleBinaryOperator f) {
      size(2);
      return (x, y) -> {
        require(x, y);
        return f.applyAsDouble(x, y);
      };
    }

    /** The function f of an array that holds the inputs in the order of the proof, guarded. */
    public <R> Function<double[], R> guardArray(Function<double[], ? extends R> f) {
      return x -> {
        require(x);
        return f.apply(x);
      };
    }

    /** The same for a function of an array of floats. */
    public <R> Function<float[], R> guardFloats(Function<float[], ? extends R> f) {
      return x -> {
        Number[] inputs = new Number[x.length];
        for (int i = 0; i < x.length; i++) inputs[i] = x[i];
        require(inputs);
        return f.apply(x);
      };
    }

    @Override public String toString() { return "Proof " + name + ": " + claim; }

    private void size(int n) {
      if (n != domain.size())
        throw new IllegalArgumentException("englib: the proof " + name + " has " + domain.size()
                                           + " inputs, not " + n);
    }

    private void require(Number[] inputs) {
      int i = outside(inputs);
      if (i >= 0) throw new OutsideProofException(domain.get(i), inputs[i], name);
    }

    /** The place of the first input outside of its range, or -1. */
    private int outside(Number[] inputs) {
      size(inputs.length);
      for (int i = 0; i < inputs.length; i++) if (!domain.get(i).holds(inputs[i])) return i;
      return -1;
    }

    private static Number[] boxed(double[] inputs) {
      Number[] out = new Number[inputs.length];
      for (int i = 0; i < out.length; i++) out[i] = inputs[i];
      return out;
    }

    private Number[] ordered(Map<String, ? extends Number> inputs) {
      Number[] out = new Number[domain.size()];
      for (int i = 0; i < out.length; i++) {
        out[i] = inputs.get(domain.get(i).name());
        if (out[i] == null)
          throw new IllegalArgumentException("englib: the input " + domain.get(i).name()
                                             + " of the proof " + name + " is missing");
      }
      size(inputs.size());
      return out;
    }

    private static Map<String, Number> components(Record inputs) {
      Map<String, Number> out = new LinkedHashMap<>();
      for (var e : members(inputs).entrySet()) {
        if (!(e.getValue() instanceof Number x))
          throw new IllegalArgumentException("englib: " + e.getKey() + " is not a number");
        out.put(e.getKey(), x);
      }
      return out;
    }
  }

  /** The components of a record, by name, in order. */
  private static Map<String, Object> members(Record r) {
    Map<String, Object> out = new LinkedHashMap<>();
    for (RecordComponent c : r.getClass().getRecordComponents()) {
      try {
        c.getAccessor().setAccessible(true);      // the record may be private
        out.put(c.getName(), c.getAccessor().invoke(r));
      } catch (ReflectiveOperationException | InaccessibleObjectException e) {
        throw new IllegalArgumentException("englib: cannot read " + c.getName() + " of the record "
                                           + r.getClass().getName(), e);
      }
    }
    return out;
  }

  /** What is wrong in a file; Proof.load turns it into StaleProofException. */
  private static final class Damaged extends Exception {
    private static final long serialVersionUID = 1;
    Damaged(String why, Throwable cause) { super(why, cause); }
  }

  private static void need(boolean ok, String why) throws Damaged {
    if (!ok) throw new Damaged(why, null);
  }

  /** The number of a JSON text, as it is written: nothing is rounded. */
  private record NumberText(String text) {}

  /** A stored proof while it is read: "How to read a file" in docs/stored-proofs.md. */
  private static final class StoredProofFile {
    String name, claim, arithmetic, subject;
    final List<String> evidence = new ArrayList<>(), files = new ArrayList<>();
    final List<Range> domain = new ArrayList<>();

    private static final Set<String> FIELDS = Set.of(
        "englibProof", "name", "function", "subject", "parts", "domain", "claim", "arithmetic",
        "evidence", "summary", "checker", "certificates");
    private static final Set<String> NETWORK_KINDS = Set.of(
        "relu-bounds", "relu-float-bounds", "relu-proof", "relu-deployed", "net-graph-bounds",
        "net-graph-float-bounds", "net-graph-proof", "net-graph-deployed");
    /** The fields of a certificate that are read; the others, such as weights, are skipped. */
    private static final Set<String> CERTIFICATE_FIELDS = Set.of(
        "kind", "inputs", "inputLow", "inputHigh", "format", "integers", "float");

    void read(Path path) throws Damaged {
      need(Files.exists(path), "there is no such file (prove the claim first)");
      Map<String, Object> d = object(new JsonReader(bytes(path, "it"), Set.of()).read());
      need(new NumberText("1").equals(d.get("englibProof")),
           "its format is not version 1, the one that this program reads");
      if (d.containsKey("networkFile")) {
        fields(d.get("networkFile"), Set.of("file", "sha256"));
        d.remove("networkFile");
      }
      fields(d, FIELDS);
      name = string(d.get("name"));
      subject = string(d.get("subject"));
      arithmetic = string(d.get("arithmetic"));
      string(d.get("summary"));
      fields(d.get("checker"), Set.of("englib", "commit", "lean"));
      for (Object e : list(d.get("evidence"))) evidence.add(string(e));

      // The SHA-256 of each part, and one for all of them.
      String function = string(d.get("function"));
      need(Set.of("network", "formula").contains(function),
           "it is about neither a network nor a formula");
      Map<String, Object> parts =
          fields(d.get("parts"), Set.of("arithmetic", "claim", "domain", function));
      StringBuilder lines = new StringBuilder();
      for (var e : new TreeMap<>(parts).entrySet())
        lines.append(e.getKey()).append(' ').append(string(e.getValue())).append('\n');
      need(sha256(lines).equals(subject), "its subject does not agree with its parts");
      need(arithmetic.equals(parts.get("arithmetic")), "its arithmetic was edited");
      Map<String, Object> c = fields(d.get("claim"), Set.of("text", "clauses"));
      claim = string(c.get("text"));
      lines = new StringBuilder(claim).append('\n');
      for (Object clause : list(c.get("clauses"))) lines.append(string(clause)).append('\n');
      need(!list(c.get("clauses")).isEmpty(), "it claims nothing");
      need(sha256(lines).equals(parts.get("claim")), "its claim was edited");

      readDomain(list(d.get("domain")), string(parts.get("domain")));
      for (Object o : list(d.get("certificates"))) readCertificate(folder(path), o);
      need(!files.isEmpty(), "it has no certificate");
    }

    private void readDomain(List<?> ranges, String sha256) throws Damaged {
      StringBuilder lines = new StringBuilder();
      Set<String> names = new HashSet<>();
      for (Object o : ranges) {
        var r = fields(o, Set.of("name", "low", "high", "lowDouble", "highDouble"));
        String input = string(r.get("name")), a = string(r.get("low")), b = string(r.get("high"));
        lines.append(a).append(' ').append(b).append(' ').append(input).append('\n');
        need(names.add(input), "two inputs have the name " + input);
        need(input.indexOf('\n') < 0, "an input has a strange name");
        Fraction low = fraction(a), high = fraction(b);
        need(text(low).equals(a) && text(high).equals(b), "its domain is not in lowest terms");
        need(compare(low, high) <= 0, "the range of " + input + " is empty");
        double x = number(r.get("lowDouble")), y = number(r.get("highDouble"));
        // x is the least double at or above low: the one below it is not. The same for y.
        need(!before(x, low) && before(Math.nextDown(x), low) && !after(y, high)
             && after(Math.nextUp(y), high), "the ends of " + input + " for doubles were edited");
        domain.add(new Range(input, low, high, x, y));
      }
      need(!domain.isEmpty(), "it has no inputs");
      need(sha256(lines).equals(sha256), "its domain was edited");
    }

    /** A certificate: its bytes, and the box and the arithmetic that it is about. */
    private void readCertificate(Path dir, Object entry) throws Damaged {
      var c = fields(entry, Set.of("file", "sha256", "kind"));
      String file = string(c.get("file")), what = "its certificate " + file;
      need(!Set.of("", ".", "..").contains(file)
           && file.chars().noneMatch(ch -> "/\\:\0".indexOf(ch) >= 0),
           "\"" + file + "\" is not the name of a file beside it");
      byte[] bytes;
      try {
        bytes = bytes(dir.resolve(file), what);
      } catch (InvalidPathException e) {
        throw new Damaged(what + " is not the name of a file", e);
      }
      need(sha256Hex(bytes).equals(string(c.get("sha256"))), what + " was changed");
      Map<String, Object> cert = object(new JsonReader(bytes, CERTIFICATE_FIELDS).read());
      String kind = string(cert.get("kind"));
      need(kind.equals(c.get("kind")), what + " is of another kind");
      List<Fraction> low = new ArrayList<>(), high = new ArrayList<>();
      if (kind.equals("robust")) {
        for (Object i : list(cert.get("inputs"))) {
          low.add(fraction(object(i).get("lo")));
          high.add(fraction(object(i).get("hi")));
        }
      } else {
        need(NETWORK_KINDS.contains(kind), "a certificate of the kind " + kind
                                           + " cannot be used");
        for (Object v : list(cert.get("inputLow"))) low.add(fraction(v));
        for (Object v : list(cert.get("inputHigh"))) high.add(fraction(v));
      }
      boolean inside = low.size() == domain.size() && high.size() == domain.size();
      for (int i = 0; inside && i < domain.size(); i++)
        inside = compare(low.get(i), domain.get(i).low()) <= 0
            && compare(domain.get(i).high(), high.get(i)) <= 0;
      need(inside, "its domain is wider than that of its certificate " + file);
      String own = cert.containsKey("integers") ? "integers"
          : kind.equals("relu-deployed") ? string(object(cert.get("float")).get("format"))
          : kind.contains("float") || kind.contains("deployed") ? string(cert.get("format"))
          : "real";
      need(own.equals(arithmetic), what + " is about another arithmetic");
      files.add(file);
    }

    private static byte[] bytes(Path path, String what) throws Damaged {
      try {
        return Files.readAllBytes(path);
      } catch (IOException e) {
        throw new Damaged(what + " cannot be read: " + e.getMessage(), e);
      }
    }

    private static String sha256(CharSequence s) {
      return sha256Hex(s.toString().getBytes(StandardCharsets.UTF_8));
    }

    @SuppressWarnings("unchecked")                       // JsonReader makes no other maps
    private static Map<String, Object> object(Object v) throws Damaged {
      need(v instanceof Map, "an object is missing");
      return (Map<String, Object>) v;
    }
    private static Map<String, Object> fields(Object v, Set<String> names) throws Damaged {
      need(object(v).keySet().equals(names), "it has unknown or missing fields");
      return object(v);
    }
    private static List<?> list(Object v) throws Damaged {
      need(v instanceof List, "a list is missing");
      return (List<?>) v;
    }
    private static String string(Object v) throws Damaged {
      need(v instanceof String, "a text is missing");
      return (String) v;
    }
    private static double number(Object v) throws Damaged {
      double x = v instanceof NumberText n ? Double.parseDouble(n.text()) : Double.NaN;
      need(Double.isFinite(x), "an end for doubles is not a finite number");
      return x;
    }

    private static final Pattern FRACTION = Pattern.compile("(-?[0-9]+)(?:/([0-9]*[1-9][0-9]*))?");
    /** Far above the exponents of any number format, and small enough to compute with. */
    private static final int MAX_SCALE = 99_999;

    /** A JSON number, read as the decimal that is written, or a text "n" or "n/d". */
    private static Fraction fraction(Object v) throws Damaged {
      if (v instanceof NumberText n) {
        BigDecimal x;
        try {
          x = new BigDecimal(n.text());
        } catch (NumberFormatException e) {             // an exponent beyond the int numbers
          throw new Damaged("the number " + n.text() + " is too large or too small", e);
        }
        need(Math.abs((long) x.scale()) <= MAX_SCALE,
             "the number " + n.text() + " is too large or too small");
        return exact(x);
      }
      var m = FRACTION.matcher(v instanceof String s ? s : "");
      need(m.matches(), v + " is not a fraction");
      return q(new BigInteger(m.group(1)),
               m.group(2) == null ? BigInteger.ONE : new BigInteger(m.group(2)));
    }
    private static Fraction exact(BigDecimal x) {
      return x.scale() <= 0 ? new Fraction(x.toBigIntegerExact(), BigInteger.ONE)
                            : q(x.unscaledValue(), BigInteger.TEN.pow(x.scale()));
    }
    private static String text(Fraction f) {
      return f.den().equals(BigInteger.ONE) ? f.num().toString() : f.num() + "/" + f.den();
    }
    private static int compare(Fraction a, Fraction b) {
      return a.num().multiply(b.den()).compareTo(b.num().multiply(a.den()));
    }
    private static boolean before(double x, Fraction end) {
      return Double.isInfinite(x) ? x < 0 : compare(exact(new BigDecimal(x)), end) < 0;
    }
    private static boolean after(double x, Fraction end) {
      return Double.isInfinite(x) ? x > 0 : compare(exact(new BigDecimal(x)), end) > 0;
    }
  }

  /**
   * A strict JSON reader: refuses repeated fields, NaN, infinities, deep nesting and bytes that are
   * not UTF-8. It reads the whole text, and keeps only the top-level fields in keep (all of them if
   * it is empty), so that the weights of a large network take no memory.
   */
  private static final class JsonReader {
    private static final int MAX_DEPTH = 1000;
    private static final Pattern NUMBER =
        Pattern.compile("-?(?:0|[1-9][0-9]*+)(?:\\.[0-9]++)?(?:[eE][+-]?[0-9]++)?");
    private final String s;
    private final Set<String> keep;
    private final Matcher number;
    private int at = 0;

    JsonReader(byte[] bytes, Set<String> keep) throws Damaged {
      try {
        s = StandardCharsets.UTF_8.newDecoder().decode(ByteBuffer.wrap(bytes)).toString();
      } catch (CharacterCodingException e) {
        throw new Damaged("it is not UTF-8", e);
      }
      this.keep = keep;
      number = NUMBER.matcher(s);
    }

    Object read() throws Damaged {
      Object v = value(true, 0);
      space();
      need(at == s.length(), "there is text after its end");
      return v;
    }

    private Damaged bad() {
      return new Damaged("it is not JSON (character " + (at + 1) + ")", null);
    }
    private char peek() { return at < s.length() ? s.charAt(at) : '\0'; }
    private boolean skip(char c) {
      boolean found = peek() == c && at < s.length();
      if (found) at++;
      return found;
    }
    private void expect(char c) throws Damaged { if (!skip(c)) throw bad(); }
    private void space() { while (" \n\r\t".indexOf(peek()) >= 0) at++; }

    /** The value, or null if it is not kept (also for true, false and null, never needed). */
    private Object value(boolean keep, int depth) throws Damaged {
      need(depth < MAX_DEPTH, "it is nested too deeply");
      space();
      switch (peek()) {
        case '{': return object(keep, depth);
        case '[': return list(keep, depth);
        case '"': return string(keep);
        default:
      }
      for (String word : List.of("true", "false", "null"))
        if (s.startsWith(word, at)) { at += word.length(); return null; }
      if (!number.region(at, s.length()).lookingAt()) throw bad();
      at = number.end();
      return keep ? new NumberText(number.group()) : null;
    }

    private List<Object> list(boolean keep, int depth) throws Damaged {
      List<Object> out = new ArrayList<>();
      at++;
      space();
      if (skip(']')) return out;
      while (true) {
        Object item = value(keep, depth + 1);
        if (keep) out.add(item);
        space();
        if (skip(']')) return out;
        expect(',');
      }
    }

    private Map<String, Object> object(boolean keepIt, int depth) throws Damaged {
      Map<String, Object> out = new LinkedHashMap<>();
      Set<String> seen = new HashSet<>();
      at++;
      space();
      if (skip('}')) return out;
      while (true) {
        space();
        String key = string(true);
        need(seen.add(key), "the field " + key + " is repeated");
        space();
        expect(':');
        boolean kept = keepIt && (depth > 0 || keep.isEmpty() || keep.contains(key));
        Object item = value(kept, depth + 1);
        if (kept) out.put(key, item);
        space();
        if (skip('}')) return out;
        expect(',');
      }
    }

    private char hex4() throws Damaged {
      int v = 0;
      for (int i = 0; i < 4; i++, at++) {
        int digit = peek() < 128 ? Character.digit(peek(), 16) : -1;
        if (digit < 0) throw bad();
        v = v * 16 + digit;
      }
      return (char) v;
    }

    private String string(boolean keep) throws Damaged {
      expect('"');
      StringBuilder out = new StringBuilder();
      while (true) {
        int start = at;
        while (at < s.length() && peek() >= ' ' && peek() != '"' && peek() != '\\') at++;
        if (keep) out.append(s, start, at);
        if (skip('"')) return out.toString();
        expect('\\');
        char c = peek();
        int plain = "\"\\/bfnrt".indexOf(c);
        if (plain >= 0 && at < s.length()) {
          at++;
          out.append("\"\\/\b\f\n\r\t".charAt(plain));
          continue;
        }
        expect('u');
        char high = hex4();
        if (Character.isLowSurrogate(high)) throw bad();
        out.append(high);
        if (Character.isHighSurrogate(high)) {           // two halves of one character
          expect('\\');
          expect('u');
          char low = hex4();
          if (!Character.isLowSurrogate(low)) throw bad();
          out.append(low);
        }
      }
    }
  }
}
