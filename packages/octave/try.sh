#!/usr/bin/env bash
# Installs an Octave package made by packages/stage_matlab.py in an empty folder, and tests it there:
#
#   packages/octave/try.sh ARCHIVE [CHECKER-ARCHIVE]
#
# With CHECKER-ARCHIVE, an englib-check-X.Y.Z-PLATFORM.tar.xz of the same release, englib.setup reads
# it instead of downloading it. The tests that need another version of the checker than that of the
# release are left out: ENGLIB_CHECK, if set, names a checker for all of them.
set -euo pipefail
package="$(realpath "$1")"
checker="${2:+$(realpath "$2")}"
work="$(mktemp -d)"
trap 'rm -r "$work"' EXIT
export HOME="$work/home" XDG_DATA_HOME="$work/data"
mkdir -p "$HOME" "$work/prefix"
cd "$work"
oct() { octave --no-gui --quiet --norc --eval "
  pkg prefix '$work/prefix' '$work/prefix'; pkg local_list '$work/list'; $1"; }
oct "pkg install '$package'; pkg describe englib"
oct "pkg load englib; folder = fileparts(fileparts(which('englib.require')));
     assert(strncmp(folder, '$work/prefix', numel('$work/prefix')));
     addpath(fullfile(folder, 'examples', 'matlab'));
     guarded_pump; englib_test('nochecker')"
if [ -n "${ENGLIB_CHECK:-}" ]; then
  oct "pkg load englib; addpath(fullfile(fileparts(fileparts(which('englib.require'))), ...
       'examples', 'matlab')); englib_test"
fi
unset ENGLIB_CHECK ENGLIB_HOME
if [ -n "$checker" ]; then arguments="'archive', '$checker'"; else arguments=""; fi
oct "pkg load englib; program = englib.setup($arguments); disp(program);
     day = struct('kind', 'noise-dose', 'country', 'US', 'law', '29-cfr-1910-95', ...
                  'periods', struct('level', {90 95}, 'hours', {4 2}));
     englib.require(day); englib.setup"
echo "the package is installed and tested"
