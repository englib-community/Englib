// @englib/check: the Englib certificate checker, compiled for this platform.
//
// The program itself is in one package per platform (@englib/check-linux-x64,
// @englib/check-linux-arm64, @englib/check-darwin-arm64, @englib/check-win32-x64), an optional
// dependency of this one: npm installs only the package that fits the machine. path() gives the
// program.
"use strict";

const { chmodSync, statSync } = require("node:fs");
const { dirname, join } = require("node:path");

/** The platforms with a compiled checker, as `${process.platform}-${process.arch}`. */
const PLATFORMS = ["linux-x64", "linux-arm64", "darwin-arm64", "win32-x64"];

/** The path of the compiled checker for this platform; throws when there is none. */
function path() {
  const key = `${process.platform}-${process.arch}`;
  if (!PLATFORMS.includes(key)) {
    throw new Error(`englib-check: no compiled checker for ${key} (there is one for ` +
      `${PLATFORMS.join(", ")}); use the container image or build it with Lean`);
  }
  const pkg = `@englib/check-${key}`;
  let dir;
  try {
    dir = dirname(require.resolve(`${pkg}/package.json`));
  } catch {
    throw new Error(`englib-check: ${pkg} is not installed (it is an optional dependency ` +
      "of @englib/check: install without --omit=optional or --no-optional)");
  }
  const exe = join(dir, "bin", process.platform === "win32" ? "englib-check.exe" : "englib-check");
  const mode = statSync(exe).mode;
  if (process.platform !== "win32" && (mode & 0o111) !== 0o111) {
    try { chmodSync(exe, mode | 0o111); } catch { /* read-only: it may run anyway */ }
  }
  return exe;
}

module.exports = { path, PLATFORMS };
