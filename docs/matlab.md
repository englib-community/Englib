# Englib in MATLAB and Octave

This page takes you from nothing to a first proof in five minutes, in MATLAB (also MATLAB Online) or
Octave. It needs **no Python**.

## 1. Install the toolbox

* **MATLAB**: in the Home tab, press **Add-Ons**, then **Get Add-Ons**, search for **Englib** and
  press **Add**. Or download `Englib-X.Y.Z.mltbx` from the
  [releases](https://github.com/englib-community/Englib/releases) and double-click it. (It is not enough
  to unzip it or to put it in a folder: the toolbox has to be *installed*, so that MATLAB knows the
  package `englib`.) The toolbox is on the
  [File Exchange](https://www.mathworks.com/matlabcentral/fileexchange/185644-englib).
* **Octave**: `pkg install "https://github.com/englib-community/Englib/releases/download/vX.Y.Z/englib-octave-X.Y.Z.tar.gz"`,
  then `pkg load englib`.

Check that it is there: `which englib.setup` shows a path.

## 2. Download the checker, once

```matlab
englib.setup
```

The toolbox holds no program. This line downloads the checker of your release from GitHub (about
6 to 9 MB), compares its SHA-256 with the one written in the toolbox, unpacks it in a folder of
your user, and checks an example with it. It ends with `Englib: the checker of release X.Y.Z is ready.`
In MATLAB Online the folder may be emptied between sessions: run `englib.setup` again.

## 3. A first proof: a steel beam

An IPE 300 beam of 6 m carries 20 N/mm. The limits are 235 N/mm² for the stress and 30 mm for the
deflection. Use N and mm everywhere.

```matlab
beam = struct('kind', 'beam', 'support', 'simple', 'profile', 'IPE 300', ...
              'span', 6000, 'uniform', 20, 'point', 0, 'modulus', 210000, ...
              'stress', 235, 'deflection', 30);
r = englib.check(beam);
r.ok
r.summary
```

`r.ok` is `1`, and the summary says that the stress is 161.6 (31 % to spare), the deflection 19.2 mm,
and that a lighter profile would also pass (IPE 270).

A beam that is too weak is refused, with what to do:

```matlab
beam.profile = 'IPE 200';
r = englib.check(beam);
r.error
```

```text
the stress may reach 463.201235, more than the limit 235 (97.2% too high). Fix: use IPE 270 (36.1 kg/m)
```

In your own scripts, `englib.require(beam)` stops with the error `englib:NotProven` unless the claim is
proved, and does nothing otherwise.

## What a `struct` of this kind is

You describe a claim in a `struct`. The field `kind` says which check to use, and every kind has a page
that lists its fields: [the 484 kinds](certificate-kinds.md). The checker never trusts your numbers:
it proves the claim for them, or says what is wrong.

A claim about **a whole range of inputs** (every span from 5.8 to 6.2 m, every load from 20 to
25 kN/m) is what makes a proof different from a calculation: see the kinds `robust` and `beam`, and
the guides for [civil engineers](civil-engineering.md) and for [mechanics](mechanics.md).

## What needs Python as well

`englib.solve`, `frequencies`, `within`, `root`, `linprog`, `ivp` and `buckling` run Python, and need
`pip install "englib-cert[numpy,check]"` ([daily usage](daily-usage.md#matlab-and-octave)). A Python
may not be available in MATLAB Online.

## If something goes wrong

* `Unable to resolve the name 'englib.setup'`: the toolbox is not installed (step 1).
* `englib.setup` stops with a message about the archive: it says what to do; the usual remedy is to
  download the archive of your platform from the release page and give it to
  `englib.setup('archive', 'file.zip')`.
* Other errors have an identifier (`englib:NotProven`, `englib:CheckerMissing`, ...): see
  [other languages](other-languages.md#matlab-and-octave).
