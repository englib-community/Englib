(* ::Package:: *)

(* Englib for Mathematica: check results in one line. Each function sends a request to
   "python3 -m englib" (from this Englib copy; set ENGLIB_PYTHON for another Python, which
   needs numpy and scipy). Exact numbers stay exact; machine reals are sent as the exact
   value of the binary number. Not tested automatically: Englib's CI has no Mathematica.

     Get["/path/to/Englib/mathematica/Englib.wl"]
     EnglibSolve[K, f, LinearSolve[N[K], N[f]], "Limit" -> 18/1000]
     EnglibWithin[w L^2/8/(557*10^-6), {{w, 20000, 25000}, {L, 58/10, 62/10}},
                  "High" -> 235*10^6]
*)

BeginPackage["Englib`"];

EnglibSolve::usage = "EnglibSolve[K, f, x, opts] proves that x is close to the exact solution \
of K.u == f. Option \"Limit\" -> m also proves every |u_i| <= m.";
EnglibFrequencies::usage = "EnglibFrequencies[K, M, opts] locates the natural frequencies (Hz) \
of M.x'' + K.x == 0. Options: \"Count\", \"Above\" (Hz), \"Avoid\" -> {{lo, hi}, ...}, \"Shapes\".";
EnglibBuckling::usage = "EnglibBuckling[K, KG, opts] proves stability for every load factor up \
to \"Factor\" (stiffness K - mu KG) and locates the buckling factors. Options: \"Factor\", \
\"Count\", \"Required\".";
EnglibWithin::usage = "EnglibWithin[expr, {{x, lo, hi}, ...}, \"Low\" -> a, \"High\" -> b] proves \
a <= expr <= b for every input in its range.";
EnglibRoot::usage = "EnglibRoot[expr, {x, x0} or {x, lo, hi}, {{y, lo, hi}, ...}, opts] proves \
that expr == 0 has a solution near x0 (or in [lo, hi]). Options: \"Unique\", \"Rel\".";
Englib::notproved = "NOT PROVED `1`: `2`";

Begin["`Private`"];

$home = DirectoryName[$InputFileName, 2];
$python = Replace[Environment["ENGLIB_PYTHON"], $Failed -> "python3"];

(* Numbers as exact text. *)
num[x_Integer] := ToString[x];
num[x_Rational] := ToString[Numerator[x]] <> "/" <> ToString[Denominator[x]];
num[x_Real] := num[Rationalize[x, 0]];
num[x_?NumericQ] := num[N[x]];
enc[x_?NumericQ] := num[x];
enc[l_List] := enc /@ l;
enc[a_Association] := enc /@ a;
enc[x : (_String | True | False)] := x;

(* An expression as an Englib text formula. *)
fn = <|Sin -> "sin", Cos -> "cos", Tan -> "tan", ArcTan -> "atan", ArcSin -> "asin",
  ArcCos -> "acos", Sqrt -> "sqrt", Log -> "log", Exp -> "exp"|>;
text[Pi] = "pi";
text[E] = "exp(1)";
text[x_Symbol] := SymbolName[x];
text[x_?NumericQ] := "(" <> num[x] <> ")";
text[Plus[a__]] := "(" <> StringRiffle[text /@ {a}, " + "] <> ")";
text[Times[a__]] := "(" <> StringRiffle[text /@ {a}, " * "] <> ")";
text[Power[E, b_]] := "exp(" <> text[b] <> ")";
text[Power[a_, b_]] := "(" <> text[a] <> ")**(" <> text[b] <> ")";
text[Log[b_, a_]] := "(log(" <> text[a] <> ") / log(" <> text[b] <> "))";
text[(f : Alternatives @@ Keys[fn])[a_]] := fn[f] <> "(" <> text[a] <> ")";
text[other_] := (Message[Englib::notproved, "formula", "not allowed: " <> ToString[other]];
  Throw[$Failed, Englib]);

range[{x_Symbol, lo_, hi_}] := SymbolName[x] -> {enc[lo], enc[hi]};
range[{x_Symbol, v_}] := SymbolName[x] -> enc[v];

call[check_String, args_Association] := Module[{req, out, r},
  req = ExportString[<|"check" -> check, "args" -> args|>, "RawJSON", "Compact" -> True];
  out = RunProcess[{$python, "-m", "englib"}, All, req,
    ProcessEnvironment -> Join[Association[GetEnvironment[]],
      <|"PYTHONPATH" -> FileNameJoin[{$home, "python"}], "ENGLIB_HOME" -> $home|>]];
  r = Quiet@Check[ImportString[Last[StringSplit[out["StandardOutput"], "\n"]], "RawJSON"],
    $Failed];
  If[r === $Failed, Return[Failure["NoAnswer", <|"MessageTemplate" -> "`1`",
    "MessageParameters" -> {out["StandardError"]}|>]]];
  If[TrueQ[r["ok"]],
    Success["Proved", Join[<|"MessageTemplate" -> "`what`: `summary`"|>, r]],
    Message[Englib::notproved, r["what"], r["error"]];
    Failure["NotProven", Join[<|"MessageTemplate" -> "`what`: `error`"|>, r]]]];

opts[o_List, keys_Association] := Association @ KeyValueMap[
  Function[{name, key}, If[OptionValue[o, name] === None, Nothing,
    key -> enc[OptionValue[o, name]]]], keys];

Options[EnglibSolve] = {"Limit" -> None};
EnglibSolve[K_, f_, x_, o : OptionsPattern[]] := call["solve",
  Join[<|"K" -> enc[K], "f" -> enc[f], "x" -> enc[x]|>,
    opts[{o, Sequence @@ Options[EnglibSolve]}, <|"Limit" -> "limit"|>]]];

Options[EnglibFrequencies] = {"Count" -> None, "Above" -> None, "Avoid" -> None,
  "Shapes" -> None};
EnglibFrequencies[K_, M_, o : OptionsPattern[]] := call["frequencies",
  Join[<|"K" -> enc[K], "M" -> enc[M]|>,
    opts[{o, Sequence @@ Options[EnglibFrequencies]},
      <|"Count" -> "count", "Above" -> "above", "Avoid" -> "avoid", "Shapes" -> "shapes"|>]]];

Options[EnglibBuckling] = {"Factor" -> None, "Count" -> None, "Required" -> None};
EnglibBuckling[K_, KG_, o : OptionsPattern[]] := call["buckling",
  Join[<|"K" -> enc[K], "KG" -> enc[KG]|>,
    opts[{o, Sequence @@ Options[EnglibBuckling]},
      <|"Factor" -> "factor", "Count" -> "count", "Required" -> "required"|>]]];

Options[EnglibWithin] = {"Low" -> None, "High" -> None};
EnglibWithin[expr_, ranges_List, o : OptionsPattern[]] := Catch[call["within",
  Join[<|"formula" -> text[expr], "ranges" -> Association[range /@ ranges]|>,
    opts[{o, Sequence @@ Options[EnglibWithin]}, <|"Low" -> "low", "High" -> "high"|>]]],
  Englib];

Options[EnglibRoot] = {"Unique" -> None, "Rel" -> None};
EnglibRoot[expr_, {x_Symbol, at__}, ranges_List : {}, o : OptionsPattern[]] := Catch[
  call["root", Join[<|"formula" -> text[expr], "unknown" -> SymbolName[x],
    "x" -> If[Length[{at}] == 1, enc[First[{at}]], enc[{at}]],
    "ranges" -> Association[range /@ ranges]|>,
    opts[{o, Sequence @@ Options[EnglibRoot]}, <|"Unique" -> "unique", "Rel" -> "rel"|>]]],
  Englib];

End[];
EndPackage[];
