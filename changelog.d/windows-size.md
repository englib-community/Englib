- The Windows checker is about as small as on Linux: it is linked without the `deriving` handlers
  (a meta import, used only when compiling), which pulled in Lean's elaborator.
