#!/usr/bin/env node
// The englib-check command: runs the compiled checker with this command line's arguments and
// exits with its status (0 every certificate verified, 1 one rejected, 2 a usage error).
"use strict";

const { spawnSync } = require("node:child_process");
const { path } = require("..");

let exe;
try {
  exe = path();
} catch (e) {
  console.error(e.message);
  process.exit(2);
}
const run = spawnSync(exe, process.argv.slice(2), { stdio: "inherit" });
if (run.error) {
  console.error(`englib-check: ${exe} did not run: ${run.error.message}`);
  process.exit(2);
}
process.exit(run.status ?? 2);
