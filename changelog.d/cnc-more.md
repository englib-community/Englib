- CNC: `G10 L2` (set a work offset), `G90.1` and `G91.1` (centre of an arc by coordinates or from the start), `G64 P Q`;
  the arcs of `G18` and `G19` are held by boxes round each piece of the arc (cut at the extreme points of the circle),
  not by one box.
- CNC: parameters and expressions (`#1 = 10`, `X[#1 * 2 + 5]`, exact fractions, set by a line of their own); `IF`, `WHILE`, `GOTO` stay refused.
- CNC: `G20` (inches, rounded to a micrometre, the tool wider by 3 µm), `GOTO`, `IF`, `WHILE`, functions and `MOD`, the parameters `#5001` ... of the controller, `G76` and `G87` (the tool anywhere in the square of the shift).
- CNC: `AND`, `OR`, `XOR` (values and conditions) and `G65` (a macro call: the arguments are the local variables `#1` to `#33`).
