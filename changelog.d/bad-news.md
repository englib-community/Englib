- **Bad news is no longer an `OK`**: a certificate that is right and proves that something is wrong (a
  mechanism, an alarm, a negative net present value, a single point of failure, ...) is reported as
  `WARN` with the reason, and has the field `badNews` in JSON. `englib-check --strict` exits with 1 for it;
  without `--strict` the exit status is still 0, with a last line on standard error.
- **GitHub Action: a certificate that proves bad news now fails the step**, with an annotation that says
  why. Set the new input `fail-on-bad-news` to `false` to allow it.
