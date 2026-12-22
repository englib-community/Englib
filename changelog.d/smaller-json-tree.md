- Less memory when checking large certificates: the JSON parser shares each field name, small
  integer and value equal to the one at the same place in the element before, instead of
  keeping copies (30–50% lower peak memory on certificates with long arrays of objects), and
  the checker no longer keeps the text of a certificate while checking it. Verdicts and
  messages are unchanged.
