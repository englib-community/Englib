// A compliance certificate from Java with englib/Englib.java: a day of occupational noise under
// US law 29 CFR 1910.95, Table G-16 (the rule is in Englib, cited by clause; the country is a
// parameter). The same certificate as python/englib_cert's noise_dose_certificate.
//
//   java NoiseDose.java [IMAGE]                                  (Java 22+)
//   javac -d build englib/Englib.java NoiseDose.java && java -cp build NoiseDose [IMAGE]
//
// The checker is the container image IMAGE (for example
// ghcr.io/englib-community/englib-check:0.8.0) or ENGLIB_IMAGE, else ENGLIB_CHECK,
// ENGLIB_HOME/scripts/englib-check or englib-check on the PATH (see Englib.java).
//
// "complies" means the hours and levels given meet the table as transcribed (not yet reviewed
// by a lawyer); it says nothing about the real exposure of a worker. See DISCLAIMER.md.
//
// It then tries the arrays in NumPy files: arraysInFiles writes explicit_step_java.json and
// lyapunov_npy_java.json here, with their arrays in arrays/, and a copy whose file does not
// match its SHA-256, which the checker must refuse.

import static englib.Englib.*;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;

public final class NoiseDose {
  /** A working day: {level in dBA, hours} pairs. */
  static Map<String, Object> noiseDay(int[]... periods) {
    var list = arr();
    for (int[] p : periods) list.add(obj("level", p[0], "hours", p[1]));
    return obj("kind", "noise-dose", "country", "US", "law", "29-cfr-1910-95", "periods", list);
  }

  /**
   * Arrays in NumPy files (arrayFile, checkFiles of Englib.java). Whether sha256Hex gives the
   * published SHA-256 of "" and of "abc", and the checker proves both certificates and refuses
   * the one whose array file does not match its hash.
   */
  static boolean arraysInFiles(String image) throws IOException {
    if (!sha256Hex(new byte[0]).equals(
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
        || !sha256Hex("abc".getBytes(StandardCharsets.US_ASCII)).equals(
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")) {
      System.out.println("SHA-256 differs from its known values");
      return false;
    }
    Path dir = Path.of(".");
    // explicit-step: a chain of 4 unit masses joined and held at both ends by unit springs; the
    // upper triangle of its stiffness matrix as (row, column, value) triplets. Each row of |K|
    // adds up to at most 4, so the row bound proves any step below 1; the step is 1/2.
    var stiffness = obj(
        "rows", arrayFile(dir, "arrays/explicit_step_rows.npy", new long[] {0, 0, 1, 1, 2, 2, 3}),
        "cols", arrayFile(dir, "arrays/explicit_step_cols.npy", new long[] {0, 1, 1, 2, 2, 3, 3}),
        "values", arrayFile(dir, "arrays/explicit_step_values.npy",
                            new double[] {2, -1, 2, -1, 2, -1, 2}));
    var step = obj("kind", "explicit-step", "step", 0.5,
                   "mass", arrayFile(dir, "arrays/explicit_step_mass.npy",
                                     new double[] {1, 1, 1, 1}),
                   "stiffness", stiffness);
    // A copy whose masses are in another file, given with the SHA-256 of the first one.
    arrayFile(dir, "arrays/explicit_step_mass_tampered.npy", new double[] {1, 1, 1, 0.25});
    byte[] original = Files.readAllBytes(dir.resolve("arrays/explicit_step_mass.npy"));
    var tampered = obj("kind", "explicit-step", "step", 0.5,
                       "mass", obj("file", "arrays/explicit_step_mass_tampered.npy",
                                   "sha256", sha256Hex(original)),
                       "stiffness", stiffness);
    // dlti-lyapunov: the matrix A of the closed loop of WarrenTruss.java (lyapunov_java.json) in
    // a 2 x 2 file; its entries are dyadic fractions, which a double holds exactly.
    var lyapunov = obj(
        "kind", "dlti-lyapunov",
        "A", arrayFile(dir, "arrays/lyapunov_A.npy",
                       new double[][] {{0.875, 0.5625}, {-0.25, 0.125}}),
        "P", arr(arr(q(281, 108), q(85, 72)), arr(q(85, 72), q(97, 48))),
        "epsilon", q(1, 2), "rho", q(1781, 1997),
        "L1", arr(arr(1, 0), arr(q(255, 454), 1)), "D1", arr(q(227, 108), q(4673, 5448)),
        "L2", arr(arr(1, 0), arr(q(-51, 287), 1)), "D2", arr(q(1435, 1997), q(869717, 1146278)));
    List<String> names = List.of("explicit_step_java.json", "lyapunov_npy_java.json",
                                 "explicit_step_java_tampered.json");
    List<Map<String, Object>> certs = List.of(step, lyapunov, tampered);
    for (int i = 0; i < names.size(); i++)
      Files.writeString(dir.resolve(names.get(i)), dump(certs.get(i)) + "\n");
    List<Result> results = checkFiles(dir, names, image);
    for (int i = 0; i < names.size(); i++)
      System.out.println((results.get(i).ok() ? "PROVED  " : "REFUSED ") + names.get(i) + " "
                         + results.get(i).error());
    return results.get(0).ok() && results.get(1).ok() && !results.get(2).ok();
  }

  public static void main(String[] args) throws IOException {
    var day = noiseDay(new int[] {90, 4}, new int[] {95, 2});
    var louder = noiseDay(new int[] {90, 4}, new int[] {96, 2});
    System.out.println(dump(day));
    List<Result> results = checkAll(List.of(day, louder), args.length > 0 ? args[0] : "");
    for (Result r : results)
      System.out.println((r.ok() ? "PROVED  " : "REFUSED ") + r.verdict() + " " + r.error());
    boolean arrays = arraysInFiles(args.length > 0 ? args[0] : "");
    // the louder day must be refused
    System.exit(results.get(0).ok() && !results.get(1).ok() && arrays ? 0 : 1);
  }
}
