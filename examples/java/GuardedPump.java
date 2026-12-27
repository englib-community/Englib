// A small neural network watches a pump. It was proved once, with Python, that inside the ranges
// flow 0 to 1 and vibration 0 to 0.3 it never raises the alarm; the proof is stored in
// ../stored-proofs/pump.json. This program guards the network with it: a call outside these ranges
// is refused, because nothing is proved there. See docs/other-languages.md.
//
//   java GuardedPump.java                                        (Java 22+)
//   javac -d build englib/Englib.java GuardedPump.java && java -cp build GuardedPump
//
// The proof is about this network with each product and each sum rounded to float, which is what
// Java does (Math.fma rounds once for both, and would need another proof). That the network is an
// accurate model of the pump is another question. See DISCLAIMER.md.

import static englib.Englib.*;

import java.nio.file.Path;
import java.util.function.Function;

public final class GuardedPump {
  /** The inputs: the names are those of the proof. */
  record Operating(float flow, float vibration) {}

  /** The outputs: the greater one wins. */
  record Answer(float normal, float alarm) {}

  static Answer network(Operating in) {
    float a = Math.max(0, 2 * in.flow() - in.vibration() + 0.5f);
    float b = Math.max(0, -in.flow() + 3 * in.vibration() - 0.25f);
    return new Answer(-a + 0.5f * b + 3.5f, a + 2 * b - 2);
  }

  public static void main(String[] args) {
    // Mode.STORED trusts the files; without it, load runs the checker on them once.
    Proof pump = Proof.load(Path.of("../stored-proofs/pump.json"), Mode.STORED);
    Function<Operating, Answer> answer = pump.guard(Operating.class, GuardedPump::network);

    Answer y = answer.apply(new Operating(0.5f, 0.2f));
    System.out.println(pump.claim() + ": " + y.normal() + " > " + y.alarm());
    try {
      answer.apply(new Operating(0.5f, 0.4f));
    } catch (OutsideProofException e) {
      System.out.println(e.getMessage());
      return;
    }
    throw new AssertionError("the call outside was not refused");
  }
}
