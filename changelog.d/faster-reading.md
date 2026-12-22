- Faster reading of certificates: the command-line checker finds the kind and the top-level
  fields of a certificate with one quick look (`Englib.Run.scanTop`, no JSON tree) instead of
  two full parses before the check, so each certificate is parsed once instead of three times.
  Verdicts and messages are unchanged.
