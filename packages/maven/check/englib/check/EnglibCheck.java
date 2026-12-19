// EnglibCheck.java: the Englib certificate checker, compiled, for Java (17 or later).
//
// The program is in one jar per platform, the classifiers linux-x86_64, linux-aarch64, macos-arm64
// and windows-x86_64 of io.github.englib-community:englib-check, each holding the program of the
// GitHub release of its version with its SHA-256. path() copies the program of this platform out of
// the class path once, into a cache folder (ENGLIB_CACHE, else the user's cache folder), checks its
// SHA-256 and returns its path. main() runs it with the command line's arguments.

package englib.check;

import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.HexFormat;
import java.util.Locale;

/** The Englib certificate checker compiled for this platform, found on the class path. */
public final class EnglibCheck {
  private EnglibCheck() {}

  /**
   * The platform of this machine as the release archives name it (linux-x86_64, linux-aarch64,
   * macos-arm64, windows-x86_64), or null when there is no compiled checker for it.
   *
   * @return the platform, or null
   */
  public static String platform() {
    String os = System.getProperty("os.name", "").toLowerCase(Locale.ROOT);
    String arch = System.getProperty("os.arch", "").toLowerCase(Locale.ROOT);
    boolean x64 = arch.equals("amd64") || arch.equals("x86_64");
    boolean arm = arch.equals("aarch64") || arch.equals("arm64");
    if (os.startsWith("linux") && x64) return "linux-x86_64";
    if (os.startsWith("linux") && arm) return "linux-aarch64";
    if (os.startsWith("mac") && arm) return "macos-arm64";
    if (os.startsWith("windows") && x64) return "windows-x86_64";
    return null;
  }

  /**
   * The path of the compiled checker, copied out of the jar of this platform on first use and
   * checked against its SHA-256.
   *
   * @return the path of the program
   * @throws IOException when the program cannot be written to the cache folder
   * @throws IllegalStateException when there is no checker for this platform on the class path
   */
  public static synchronized Path path() throws IOException {
    String platform = platform();
    if (platform == null) {
      throw new IllegalStateException("englib-check: no compiled checker for "
          + System.getProperty("os.name") + " " + System.getProperty("os.arch")
          + " (there is one for linux-x86_64, linux-aarch64, macos-arm64 and windows-x86_64)");
    }
    String base = "/englib/check/" + platform + "/";
    String expected;
    try (InputStream in = EnglibCheck.class.getResourceAsStream(base + "englib-check.sha256")) {
      if (in == null) {
        throw new IllegalStateException("englib-check: the jar of " + platform + " is not on "
            + "the class path (io.github.englib-community:englib-check, classifier "
            + platform + ")");
      }
      expected = new String(in.readAllBytes(), StandardCharsets.US_ASCII).trim().split("\\s+")[0];
    }
    Path dir = cacheFolder().resolve("check-" + expected.substring(0, 16));
    // Windows runs a program only under a name ending in .exe.
    Path exe = dir.resolve(platform.startsWith("windows") ? "englib-check.exe" : "englib-check");
    if (Files.isRegularFile(exe) && sha256(exe).equals(expected)) {
      makeExecutable(exe);
      return exe;
    }
    Files.createDirectories(dir);
    Path part = Files.createTempFile(dir, "englib-check", ".part");
    try {
      try (InputStream in = EnglibCheck.class.getResourceAsStream(base + "englib-check")) {
        if (in == null) throw new IllegalStateException("englib-check: no program in the jar");
        Files.copy(in, part, StandardCopyOption.REPLACE_EXISTING);
      }
      if (!sha256(part).equals(expected)) {
        throw new IllegalStateException("englib-check: the program in the jar of " + platform
            + " does not have the SHA-256 recorded with it");
      }
      makeExecutable(part);
      Files.move(part, exe, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE);
    } finally {
      Files.deleteIfExists(part);
    }
    return exe;
  }

  /**
   * Runs the checker with these arguments and exits with its status (0 every certificate
   * verified, 1 one rejected, 2 a usage error).
   *
   * @param args the checker's arguments, such as --json and certificate files
   */
  public static void main(String[] args) {
    try {
      Path exe = path();
      String[] cmd = new String[args.length + 1];
      cmd[0] = exe.toString();
      System.arraycopy(args, 0, cmd, 1, args.length);
      System.exit(new ProcessBuilder(cmd).inheritIO().start().waitFor());
    } catch (IOException | IllegalStateException e) {
      System.err.println(e.getMessage());
      System.exit(2);
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      System.exit(2);
    }
  }

  /**
   * ENGLIB_CACHE, else XDG_CACHE_HOME/englib, else the usual cache folder of the user
   * (LOCALAPPDATA on Windows).
   */
  private static Path cacheFolder() {
    String own = System.getenv("ENGLIB_CACHE");
    if (own != null && !own.isEmpty()) return Path.of(own);
    String xdg = System.getenv("XDG_CACHE_HOME");
    if (xdg != null && !xdg.isEmpty()) return Path.of(xdg, "englib");
    String local = System.getenv("LOCALAPPDATA");
    if (local != null && !local.isEmpty()) return Path.of(local, "englib", "cache");
    Path home = Path.of(System.getProperty("user.home"));
    boolean mac = System.getProperty("os.name", "").toLowerCase(Locale.ROOT).startsWith("mac");
    return mac ? home.resolve("Library/Caches/englib") : home.resolve(".cache/englib");
  }

  /** The SHA-256 of a file, in hexadecimal. */
  private static String sha256(Path file) throws IOException {
    try (InputStream in = Files.newInputStream(file)) {
      MessageDigest md = MessageDigest.getInstance("SHA-256");
      byte[] buf = new byte[1 << 16];
      for (int n; (n = in.read(buf)) > 0; ) md.update(buf, 0, n);
      return HexFormat.of().formatHex(md.digest());
    } catch (NoSuchAlgorithmException e) {
      throw new IllegalStateException(e);
    }
  }

  /** Sets the execute bits (Unix); a failure is left to the run that follows. */
  private static void makeExecutable(Path file) {
    file.toFile().setExecutable(true, false);
  }
}
