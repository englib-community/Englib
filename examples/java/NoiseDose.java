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

import static englib.Englib.*;

import java.util.List;
import java.util.Map;

public final class NoiseDose {
  /** A working day: {level in dBA, hours} pairs. */
  static Map<String, Object> noiseDay(int[]... periods) {
    var list = arr();
    for (int[] p : periods) list.add(obj("level", q(p[0]), "hours", q(p[1])));
    return obj("kind", "noise-dose", "country", "US", "law", "29-cfr-1910-95", "periods", list);
  }

  public static void main(String[] args) {
    var day = noiseDay(new int[] {90, 4}, new int[] {95, 2});
    var louder = noiseDay(new int[] {90, 4}, new int[] {96, 2});
    System.out.println(dump(day));
    List<Result> results = checkAll(List.of(day, louder), args.length > 0 ? args[0] : "");
    for (Result r : results)
      System.out.println((r.ok() ? "PROVED  " : "REFUSED ") + r.verdict() + " " + r.error());
    System.exit(results.get(0).ok() && !results.get(1).ok() ? 0 : 1);   // the louder day must be refused
  }
}
