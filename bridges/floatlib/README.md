# Englib's rounding is FloatLib's

A project of its own, which proves that the rounding Englib's checkers compute with is the rounding
of [FloatLib](https://github.com/lean-dojo/FloatLib) (MIT license; arXiv:2609.19352), so that
FloatLib's theorems apply to it. Neither Englib nor its checker depends on FloatLib: only this
project does, at a pinned commit.

```bash
cd bridges/floatlib
lake update          # resolves Englib (this repository), FloatLib and Mathlib
lake build
```

[`EnglibFloatLib.lean`](EnglibFloatLib.lean) covers rounding to nearest (ties to even), up and down,
for the finite numbers of `binary16`, `binary32`, `binary64` and `binary128`. It does not cover
infinities, NaN, signed zeros or overflow.
