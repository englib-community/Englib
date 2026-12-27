// Tests of require and of the stored proofs of englib/Englib.java: every case of
// ../stored-proofs/cases.json, the guards, and the failures. No test framework is needed: in JUnit,
// the calls of Englib are the same.
//
//   javac -d build englib/Englib.java StoredProofsTest.java && java -cp build StoredProofsTest
//   (needs the checker, see Englib.java)

import static englib.Englib.*;

import java.io.IOException;
import java.math.BigDecimal;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.function.DoubleBinaryOperator;
import java.util.function.Function;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

public final class StoredProofsTest {
  private static final Path SAMPLES = Path.of("../stored-proofs");

  private static void expect(boolean ok, String what) {
    if (!ok) throw new AssertionError(what);
  }

  private static void expectThrows(Class<? extends Exception> type, Runnable f, String what) {
    try {
      f.run();
    } catch (RuntimeException e) {
      if (type.isInstance(e)) return;
      throw new AssertionError(what, e);
    }
    throw new AssertionError(what + ": no exception");
  }

  private static Proof stored(String file) {
    return Proof.load(SAMPLES.resolve(file), Mode.STORED);
  }

  /** The text of a field in a piece of cases.json (one field a line), or null. */
  private static String field(String part, String key) {
    Matcher m = Pattern.compile("\"" + key + "\": \"?([^\",\n]*)").matcher(part);
    return m.find() ? m.group(1) : null;
  }

  static void cases() throws IOException {
    int passed = 0, optional = 0;
    String[] cases = Files.readString(SAMPLES.resolve("cases.json")).split("\n \\{");
    for (String c : List.of(cases).subList(1, cases.length)) {
      if (field(c, "optional") != null) { optional++; continue; }    // the network, the clauses
      String file = field(c, "file"), subject = field(c, "subject");
      if (field(c, "read").equals("false")) {
        expectThrows(StaleProofException.class, () -> {
          Proof p = stored(file);
          if (subject != null) p.withSubject(subject);
        }, file);
      } else {
        Proof p = stored(file);
        if (subject != null) p.withSubject(subject);
        String[] calls = c.split("\"inputs\": ");
        for (String call : List.of(calls).subList(1, calls.length)) {
          double[] x = p.domain().stream()
              .mapToDouble(r -> Double.parseDouble(field(call, r.name()))).toArray();
          boolean inside = field(call, "inside").equals("true");
          expect(p.covers(x) == inside, file + call);
          if (inside) p.require(x);
          else expectThrows(OutsideProofException.class, () -> p.require(x), file + call);
        }
      }
      passed++;
    }
    expect(passed == 18 && optional == 2, passed + " cases, " + optional + " optional");
    System.out.println(passed + " cases passed, " + optional + " optional ones left out");
  }

  record Operating(float vibration, float flow) {}          // another order: found by name
  record Swapped(float flow, float vibrations) {}
  private record Beam(long w, BigDecimal L) {}

  static void guards() {
    Proof pump = stored("pump.json");
    double past = 0.300000011920929;         // the double after the end, which rounds to it
    expect(!pump.covers(0.5, past), "a double");
    expect(pump.covers(new Operating((float) past, 0.5f)), "a float is compared as it is");
    expect(!pump.covers(new Operating(0.5f, 0.2f)), "components are found by name");
    expect(!pump.covers(new Operating(0, Float.NaN)), "a float NaN");

    int[] calls = {0};
    Function<Operating, Float> flow = pump.guard(Operating.class, in -> {
      calls[0]++;
      return in.flow();
    });
    expect(flow.apply(new Operating(0, 1)) == 1 && calls[0] == 1, "a record");
    expectThrows(OutsideProofException.class, () -> flow.apply(new Operating(1, 1)), "outside");
    expect(calls[0] == 1, "the function did not run");
    expectThrows(IllegalArgumentException.class,
                 () -> pump.guard(Swapped.class, in -> 0), "a wrong name");

    DoubleBinaryOperator sum = pump.guard((a, b) -> a + b);
    expect(sum.applyAsDouble(1, 0.25) == 1.25, "two numbers");
    expectThrows(IllegalArgumentException.class, () -> pump.guard(x -> x), "one number");
    expectThrows(IllegalArgumentException.class, () -> pump.require(0.5), "one input");
    expect(pump.guardArray(x -> x.length).apply(new double[] {1, 0}) == 2, "an array");
    expectThrows(OutsideProofException.class,
                 () -> pump.guardFloats(x -> 0).apply(new float[] {1, 1}), "an array of floats");
    pump.require(Map.of("flow", 0.5, "vibration", 0));
    try {
      pump.require(0.5, 0.4);
    } catch (OutsideProofException e) {
      expect(e.input().equals("vibration") && e.value().equals(0.4), "the exception's fields");
    }

    Proof beam = stored("beam.json");
    expect(beam.covers(new Beam(25000, new BigDecimal("6.2"))) != beam.covers(
               new Beam(25000, new BigDecimal(6.2).add(new BigDecimal("1e-40")))),
           "a BigDecimal is compared exactly");
    expect(!beam.covers(Map.of("w", Long.MAX_VALUE, "L", 6)), "a long");
  }

  static Map<String, Object> day(double level) {
    return obj("kind", "noise-dose", "country", "US", "law", "29-cfr-1910-95",
               "periods", arr(obj("level", level, "hours", 4)));
  }

  static void checker() throws IOException {
    expect(require(day(90)).verdict().equals("complies"), "require");
    expectThrows(NotProvenException.class, () -> require(day(100)), "not proved");
    require(SAMPLES.resolve("beam.ec0b4cdea0a9.cert.json"));
    Path bad = Path.of("../certificates/valid_stability_square_two_pins.json");
    try {
      require(bad);
      throw new AssertionError("bad news");
    } catch (NotProvenException e) {
      expect(e.verdict().equals("mechanism") && e.reason().contains("\"mechanism\"))"),
             e.getMessage());
    }
    expect(require(bad, "mechanism").ok(), "expected bad news");
    expectThrows(NotProvenException.class, () -> require(day(90), "mechanism"), "another verdict");
    Proof.load(SAMPLES.resolve("pump.json"), Mode.CHECK);
    expect(dump(new double[] {0.5, 2}).equals("[0.5,2.0]"), "an array of doubles");
    expect(dump(new Beam(1, BigDecimal.TEN)).equals("{\"w\":1,\"L\":10}"), "a record");

    Path dir = Files.createTempDirectory("englib-proofs-");
    expectThrows(IllegalArgumentException.class, () -> requireProofs(dir), "an empty folder");
    List<String> files = List.of("beam.json", "beam.ec0b4cdea0a9.cert.json");
    for (String f : files) Files.copy(SAMPLES.resolve(f), dir.resolve(f));
    expect(requireProofs(dir) == 1, "a folder of stored proofs");
    for (String f : files) Files.delete(dir.resolve(f));
    Files.delete(dir);
  }

  /** Run in a second process, whose ENGLIB_CHECK names no program (Java cannot change its own). */
  static void withoutChecker() {
    expectThrows(CheckerMissingException.class, () -> require(day(90)), "no checker");
    expectThrows(IllegalStateException.class, () -> check(day(90)), "as before");
    expectThrows(CheckerMissingException.class, () -> Proof.load(SAMPLES.resolve("pump.json")),
                 "without a mode, the checker runs");
    stored("pump.json");
  }

  public static void main(String[] args) throws Exception {
    if (args.length > 0) { withoutChecker(); return; }
    cases();
    guards();
    checker();
    String java = ProcessHandle.current().info().command().orElse("java");
    ProcessBuilder second = new ProcessBuilder(java, "-cp",
        System.getProperty("java.class.path"), "StoredProofsTest", "without").inheritIO();
    second.environment().put("ENGLIB_CHECK", "/nowhere/englib-check");
    second.environment().remove("ENGLIB_IMAGE");
    second.environment().remove("ENGLIB_MODE");
    expect(second.start().waitFor() == 0, "without a checker");
    System.out.println("all tests passed");
  }
}
