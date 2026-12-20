"""Producers of grammar certificates: a context-free grammar is LL(1), hence unambiguous
(``cfg-ll1``), or ambiguous, with a string and two leftmost derivations (``cfg-ambiguous``), or
has no useless production (``cfg-useful``).

A grammar is a dict, as in the certificates::

    {"terminals": ["num", "+"], "nonterminals": ["E"], "start": "E",
     "productions": [{"lhs": "E", "rhs": ["E", "+", "E"]}, {"lhs": "E", "rhs": ["num"]}]}

``lark_grammar`` reads the EBNF of Lark grammar files (alternatives, groups, ``[...]``, ``?``,
``*``, ``+``) and gives plain productions; ``nonreserved`` lets a token such as a lowercase
word also match the keywords, as hand-written lexers often do. ``ll1_conflicts`` lists the
pairs of productions that share a lookahead, ``useless_symbols`` the nonterminals that derive no
string or cannot be reached (``cfg_useful_certificate`` proves there are none), and
``find_ambiguity`` searches for a string with two parse trees.
None of these is trusted: the certificates are checked.
"""

from __future__ import annotations

import random
import re
from typing import Iterable, Sequence

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "cfg_ambiguous_certificate",
    "antlr_grammar",
    "cfg_ll1_certificate",
    "cfg_useful_certificate",
    "find_ambiguity",
    "lark_grammar",
    "ll1_conflicts",
    "ll1_sets",
    "nonreserved",
    "useless_symbols",
]

END = None   # the end of the input, as a lookahead


def _prods(g: dict) -> list[tuple[str, list[str]]]:
    return [(p["lhs"], list(p["rhs"])) for p in g["productions"]]


# ---------------------------------------------------------------------------------------------
# Reading Lark grammars
# ---------------------------------------------------------------------------------------------

_TOKEN = re.compile(r'\s*(?:(?P<str>"(?:[^"\\]|\\.)*"i?)|(?P<re>/(?:[^/\\]|\\.)*/[imslux]*)'
                    r'|(?P<name>[A-Za-z_][A-Za-z_0-9]*)|(?P<op>[|()\[\]?*+]))')


def _lex(text: str) -> list[tuple[str, str]]:
    out, i = [], 0
    while i < len(text):
        if text[i:].strip() == "":
            break
        m = _TOKEN.match(text, i)
        if not m:
            raise ValueError(f"cannot read the grammar near {text[i:i + 30]!r}")
        kind = m.lastgroup
        out.append((kind, m.group(kind)))
        i = m.end()
    return out


def lark_grammar(text: str, start: str | None = None) -> dict:
    """The plain productions of a Lark grammar (rules in lowercase, tokens in uppercase,
    literals in quotes). A literal ``"is"`` becomes the terminal ``"is"`` (quotes included); a
    token ``UPPER`` stays a terminal. EBNF is desugared: a group or an optional part becomes a
    new nonterminal ``rule__N``, and ``x*`` the right-recursive ``rule__N → ε | x rule__N``.
    Directives (``%import``, ``%ignore``) and token definitions are skipped; templates, aliases
    (``-> name``) and priorities are not supported."""
    rules: dict[str, str] = {}
    order: list[str] = []
    current = None
    for raw in text.splitlines():
        line = raw.split("//")[0].rstrip() if '"' not in raw.split("//")[0] else raw.rstrip()
        if not line.strip() or line.lstrip().startswith("%"):
            continue
        m = re.match(r"\s*([?!]?)([A-Za-z_][A-Za-z_0-9]*)(\.\d+)?\s*:(.*)$", line)
        if m and not line.startswith((" ", "\t")):
            name = m.group(2)
            current = name if name[0].islower() or name[0] == "_" else None
            if current is not None:
                if "->" in m.group(4):
                    raise ValueError(f"rule {name}: aliases (->) are not supported")
                rules[current] = m.group(4)
                order.append(current)
            continue
        if current is not None and line.strip().startswith("|"):
            rules[current] += " " + line.strip()
    terminals: list[str] = []
    nonterminals: list[str] = list(order)
    prods: list[dict] = []
    counter = [0]

    def term(t: str) -> str:
        if t not in terminals:
            terminals.append(t)
        return t

    def fresh(base: str) -> str:
        counter[0] += 1
        name = f"{base}__{counter[0]}"
        nonterminals.append(name)
        return name

    def parse_alts(toks, i, base):
        alts = [[]]
        while i < len(toks):
            kind, v = toks[i]
            if kind == "op" and v == "|":
                alts.append([])
                i += 1
                continue
            if kind == "op" and v in ")]":
                break
            sym, i = parse_item(toks, i, base)
            alts[-1].append(sym)
        return alts, i

    def new_rule(base, alts):
        name = fresh(base)
        for a in alts:
            prods.append({"lhs": name, "rhs": a})
        return name

    def parse_item(toks, i, base):
        kind, v = toks[i]
        if kind == "str":
            sym, i = term(v), i + 1
        elif kind == "re":
            raise ValueError(f"rule {base}: inline regular expressions are not supported")
        elif kind == "name":
            sym = v if v[0].islower() or v[0] == "_" else term(v)
            i += 1
        elif kind == "op" and v == "(":
            alts, i = parse_alts(toks, i + 1, base)
            if i >= len(toks) or toks[i][1] != ")":
                raise ValueError(f"rule {base}: unbalanced (")
            i += 1
            sym = alts[0][0] if len(alts) == 1 and len(alts[0]) == 1 else new_rule(base, alts)
        elif kind == "op" and v == "[":
            alts, i = parse_alts(toks, i + 1, base)
            if i >= len(toks) or toks[i][1] != "]":
                raise ValueError(f"rule {base}: unbalanced [")
            i += 1
            return new_rule(base, alts + [[]]), i
        else:
            raise ValueError(f"rule {base}: unexpected {v!r}")
        if i < len(toks) and toks[i][0] == "op" and toks[i][1] in "?*+":
            op = toks[i][1]
            i += 1
            if op == "?":
                sym = new_rule(base, [[sym], []])
            else:
                star = fresh(base)
                prods.append({"lhs": star, "rhs": []})
                prods.append({"lhs": star, "rhs": [sym, star]})
                sym = star if op == "*" else new_rule(base, [[sym, star]])
        return sym, i

    for name in order:
        alts, i = parse_alts(_lex(rules[name]), 0, name)
        for a in alts:
            prods.append({"lhs": name, "rhs": a})
    used = {s for p in prods for s in p["rhs"]}
    missing = sorted(s for s in used if (s[0].islower() or s[0] == "_") and s not in rules
                     and s not in nonterminals)
    if missing:
        raise ValueError(f"rules used but not defined: {', '.join(missing)}")
    st = start or ("start" if "start" in rules else order[0])
    return {"terminals": terminals, "nonterminals": nonterminals, "start": st,
            "productions": prods}


def antlr_grammar(text: str, start: str | None = None) -> dict:
    """The plain productions of the parser rules of an ANTLR 4 grammar (``.g4``). Literals
    (``'('``) become terminals written in double quotes (``"("``), token names stay terminals,
    ``EOF`` is dropped (the end of the input is implicit), labels (``# Name``, ``x=``) are
    ignored. Lexer rules and ``fragment`` rules are skipped: the grammar is over tokens.
    Actions, predicates, options and ``~`` sets in parser rules are not supported. The start
    symbol is the first parser rule unless ``start`` is given. ANTLR chooses among alternatives
    by their order and by precedence rules; the plain grammar has none of that."""
    out, i, n = [], 0, len(text)
    while i < n:                                  # drop comments, keep literals
        c = text[i]
        if text.startswith("//", i):
            i = text.find("\n", i)
            i = n if i < 0 else i
        elif text.startswith("/*", i):
            j = text.find("*/", i + 2)
            i = n if j < 0 else j + 2
            out.append(" ")
        elif c == "'":
            j = i + 1
            while j < n and text[j] != "'":
                j += 2 if text[j] == "\\" else 1
            lit = text[i + 1:j].replace("\\'", "'")
            out.append('"' + lit.replace('"', '\\"') + '"')
            i = j + 1
        else:
            out.append(c)
            i += 1
    body = "".join(out)
    rules, lines = [], []
    for stmt in re.split(r";(?=(?:[^\"]|\"(?:[^\"\\]|\\.)*\")*$)", body):
        stmt = " ".join(stmt.split())
        m = re.match(r"(?:fragment\s+)?([A-Za-z_][A-Za-z_0-9]*)\s*:(.*)$", stmt, re.S)
        if not m or not m.group(1)[0].islower():
            continue
        name, rhs = m.group(1), m.group(2)
        if re.search(r"[{}~]|->", re.sub(r'"(?:[^"\\]|\\.)*"', "", rhs)):
            raise ValueError(f"rule {name}: actions, ~ sets and -> are not supported")
        rhs = re.sub(r"#\s*[A-Za-z_][A-Za-z_0-9]*", "", rhs)
        rhs = re.sub(r"\b[A-Za-z_][A-Za-z_0-9]*\s*\+?=\s*", "", rhs)
        rhs = re.sub(r"\bEOF\b", "", rhs)
        rules.append(name)
        lines.append(f"{name}: {rhs}")
    if not rules:
        raise ValueError("no parser rules found")
    return lark_grammar("\n".join(lines), start=start or rules[0])


def nonreserved(g: dict, token: str, pattern: str = r"[a-z][a-z0-9]*") -> dict:
    """The grammar where the token ``token`` (for example a lowercase word) may also be any
    keyword literal that matches ``pattern``: keywords that are not reserved. A new nonterminal
    ``token__word`` takes the place of ``token`` in every production."""
    word = f"{token}__word"
    rx = re.compile(pattern)
    keywords = [t for t in g["terminals"]
                if t.startswith('"') and rx.fullmatch(t.strip('"'))]
    prods = [{"lhs": p["lhs"], "rhs": [word if s == token else s for s in p["rhs"]]}
             for p in g["productions"]]
    prods += [{"lhs": word, "rhs": [token]}] + [{"lhs": word, "rhs": [k]} for k in keywords]
    return {"terminals": list(g["terminals"]), "nonterminals": list(g["nonterminals"]) + [word],
            "start": g["start"], "productions": prods}


# ---------------------------------------------------------------------------------------------
# Sets, LL(1) and useless symbols
# ---------------------------------------------------------------------------------------------

def ll1_sets(g: dict) -> tuple[set, dict, dict]:
    """The nullable nonterminals, ``FIRST`` and ``FOLLOW`` (least fixed points); ``None`` in
    ``FOLLOW`` is the end of the input."""
    N = set(g["nonterminals"])
    prods = _prods(g)
    null: set[str] = set()
    first: dict[str, set] = {A: set() for A in N}
    follow: dict[str, set] = {A: set() for A in N}
    follow[g["start"]].add(END)

    def fseq(seq):
        out = set()
        for X in seq:
            if X in N:
                out |= first[X]
                if X not in null:
                    return out, False
            else:
                out.add(X)
                return out, False
        return out, True

    changed = True
    while changed:
        changed = False
        for A, rhs in prods:
            f, n = fseq(rhs)
            if n and A not in null:
                null.add(A)
                changed = True
            if not f <= first[A]:
                first[A] |= f
                changed = True
            for i, X in enumerate(rhs):
                if X in N:
                    f, n = fseq(rhs[i + 1:])
                    new = f | (follow[A] if n else set())
                    if not new <= follow[X]:
                        follow[X] |= new
                        changed = True
    return null, first, follow


def _predict(g, sets, A, rhs):
    null, first, follow = sets
    N = set(g["nonterminals"])
    out = set()
    for X in rhs:
        if X in N:
            out |= first[X]
            if X not in null:
                return out
        else:
            out.add(X)
            return out
    return out | follow[A]


def ll1_conflicts(g: dict) -> list[tuple[str, object, int, int]]:
    """The LL(1) conflicts: ``(nonterminal, lookahead, p, q)`` for two productions ``p < q`` of
    one nonterminal that share a lookahead (``None``: the end of the input)."""
    sets = ll1_sets(g)
    seen: dict = {}
    out = []
    for p, (A, rhs) in enumerate(_prods(g)):
        for la in sorted(_predict(g, sets, A, rhs), key=lambda x: (x is None, x or "")):
            if (A, la) in seen:
                out.append((A, la, seen[(A, la)], p))
            else:
                seen[(A, la)] = p
    return out


def useless_symbols(g: dict) -> tuple[list[str], list[str]]:
    """The nonterminals that derive no string of tokens, and those that cannot be reached from
    the start symbol (through productions whose symbols all derive strings)."""
    N = set(g["nonterminals"])
    prods = _prods(g)
    productive: set[str] = set()
    changed = True
    while changed:
        changed = False
        for A, rhs in prods:
            if A not in productive and all(X not in N or X in productive for X in rhs):
                productive.add(A)
                changed = True
    reach = {g["start"]}
    todo = [g["start"]]
    while todo:
        A = todo.pop()
        for B, rhs in prods:
            if B == A and all(X not in N or X in productive for X in rhs):
                for X in rhs:
                    if X in N and X not in reach:
                        reach.add(X)
                        todo.append(X)
    return ([A for A in g["nonterminals"] if A not in productive],
            [A for A in g["nonterminals"] if A not in reach])


def cfg_useful_certificate(g: dict, name: str | None = None, strict: bool = True) -> dict:
    """A ``cfg-useful`` certificate: every production is used in some derivation of a string of
    tokens from the start symbol.

    For each nonterminal, ``productive`` gives a production of it whose nonterminals were found
    productive before it (``rank``: the order in which they were found), and ``reachable`` a
    production that reaches it from a nonterminal of lower ``rank`` (its depth from the start),
    through productions whose symbols all derive strings. Linear in the size of the grammar.

    With ``strict`` (the default), a grammar with useless nonterminals raises ``ValueError``
    naming them; otherwise the certificate lists what was found and the checker refuses it,
    naming the others."""
    N = set(g["nonterminals"])
    prods = _prods(g)
    # Productive: a worklist over productions, counting the nonterminals not yet productive.
    # (each nonterminal counted once per production, however often it appears there)
    missing = [len({X for X in rhs if X in N}) for _, rhs in prods]
    uses: dict[str, list[int]] = {A: [] for A in g["nonterminals"]}
    for p, (_, rhs) in enumerate(prods):
        for X in {X for X in rhs if X in N}:
            uses[X].append(p)
    rank: dict[str, int] = {}
    witness: dict[str, int] = {}
    todo = [p for p, m in enumerate(missing) if m == 0]
    while todo:
        p = todo.pop()
        A = prods[p][0]
        if A in rank:
            continue
        rank[A] = len(rank)
        witness[A] = p
        for q in uses[A]:
            missing[q] -= 1
            if missing[q] == 0:
                todo.append(q)
    usable = [p for p, (_, rhs) in enumerate(prods) if all(X not in N or X in rank for X in rhs)]
    by_lhs: dict[str, list[int]] = {A: [] for A in g["nonterminals"]}
    for p in usable:
        by_lhs[prods[p][0]].append(p)
    # Reachable: breadth first from the start, through usable productions.
    depth = {g["start"]: 0}
    parent: dict[str, int] = {}
    queue = [g["start"]]
    for A in queue:
        for p in by_lhs[A]:
            for X in prods[p][1]:
                if X in N and X not in depth:
                    depth[X] = depth[A] + 1
                    parent[X] = p
                    queue.append(X)
    unproductive = [A for A in g["nonterminals"] if A not in rank]
    unreachable = [A for A in g["nonterminals"] if A not in depth]
    if strict and (unproductive or unreachable):
        raise ValueError(f"useless nonterminals: derive no string of tokens {unproductive}, "
                         f"unreachable from {g['start']} {unreachable}")
    cert = {"kind": "cfg-useful", "grammar": g,
            "productive": [{"symbol": A, "production": witness[A], "rank": rank[A]}
                           for A in g["nonterminals"] if A in rank],
            "reachable": [{"symbol": A, "production": parent[A], "rank": depth[A]}
                          for A in g["nonterminals"] if A in parent]}
    if name:
        cert["name"] = name
    return cert


def cfg_ll1_certificate(g: dict, name: str | None = None) -> dict:
    """A ``cfg-ll1`` certificate: the sets and the table (when productions share a lookahead,
    the first one is in the table and the checker refuses, naming the conflicts)."""
    null, first, follow = sets = ll1_sets(g)
    table = []
    seen = set()
    for p, (A, rhs) in enumerate(_prods(g)):
        for la in sorted(_predict(g, sets, A, rhs), key=lambda x: (x is None, x or "")):
            if (A, la) in seen:
                continue
            seen.add((A, la))
            table.append({"symbol": A, "end": True, "production": p} if la is END
                         else {"symbol": A, "token": la, "production": p})
    cert = {"kind": "cfg-ll1", "grammar": g,
            "nullable": [A for A in g["nonterminals"] if A in null],
            "first": [{"symbol": A, "tokens": sorted(first[A])} for A in g["nonterminals"]
                      if first[A]],
            "follow": [dict({"symbol": A, "tokens": sorted(t for t in follow[A] if t is not END)},
                            **({"end": True} if END in follow[A] else {}))
                       for A in g["nonterminals"] if follow[A]],
            "table": table}
    if name is not None:
        cert["name"] = name
    return cert


# ---------------------------------------------------------------------------------------------
# Ambiguity
# ---------------------------------------------------------------------------------------------

class _Chart:
    """Parse trees of a string of tokens, counted (up to 2) and listed, by spans."""

    def __init__(self, g: dict, tokens: Sequence[str]):
        self.N = set(g["nonterminals"])
        self.by_lhs: dict[str, list[int]] = {}
        self.prods = _prods(g)
        for p, (A, _) in enumerate(self.prods):
            self.by_lhs.setdefault(A, []).append(p)
        self.w = list(tokens)
        self.memo: dict = {}
        self.busy: set = set()

    def count(self, X, i, j) -> int:
        """Parse trees of ``X`` over ``w[i:j]``, capped at 2 (2 also for a cycle)."""
        if X not in self.N:
            return 1 if j == i + 1 and self.w[i] == X else 0
        key = (X, i, j)
        if key in self.memo:
            return self.memo[key]
        if key in self.busy:
            return 2          # X derives itself over the same span: infinitely many trees
        self.busy.add(key)
        total = 0
        for p in self.by_lhs.get(X, []):
            total += self.seq(p, 0, i, j)
            if total >= 2:
                break
        self.busy.discard(key)
        self.memo[key] = min(total, 2)
        return self.memo[key]

    def seq(self, p, k, i, j) -> int:
        rhs = self.prods[p][1]
        if k == len(rhs):
            return 1 if i == j else 0
        key = ("s", p, k, i, j)
        if key in self.memo:
            return self.memo[key]
        total = 0
        for m in ([j] if k == len(rhs) - 1 else range(i, j + 1)):
            a = self.count(rhs[k], i, m)
            if a:
                b = self.seq(p, k + 1, m, j)
                total += a * b
                if total >= 2:
                    break
        self.memo[key] = min(total, 2)
        return self.memo[key]

    def trees(self, X, i, j, limit):
        """Up to ``limit`` leftmost derivations of ``X`` over ``w[i:j]``."""
        if X not in self.N:
            return [[]] if self.count(X, i, j) else []
        out = []
        for p in self.by_lhs.get(X, []):
            for d in self.seq_trees(p, 0, i, j, limit - len(out)):
                out.append([p] + d)
                if len(out) >= limit:
                    return out
        return out

    def seq_trees(self, p, k, i, j, limit):
        rhs = self.prods[p][1]
        if k == len(rhs):
            return [[]] if i == j else []
        out = []
        for m in ([j] if k == len(rhs) - 1 else range(i, j + 1)):
            if not self.count(rhs[k], i, m) or not self.seq(p, k + 1, m, j):
                continue
            for a in self.trees(rhs[k], i, m, limit):
                for b in self.seq_trees(p, k + 1, m, j, limit - len(out)):
                    out.append(a + b)
                    if len(out) >= limit:
                        return out
        return out


def _derive(g, start, ds):
    """Replay a leftmost derivation (as the checker does); the tokens, or None."""
    N = set(g["nonterminals"])
    prods = _prods(g)
    stack, out, ds = [start], [], list(ds)
    while stack:
        X = stack.pop(0)
        if X not in N:
            out.append(X)
            continue
        if not ds:
            return None
        p = ds.pop(0)
        if p >= len(prods) or prods[p][0] != X:
            return None
        stack = prods[p][1] + stack
    return out if not ds else None


def _minimal(g):
    """A shortest leftmost derivation for each productive nonterminal."""
    N = set(g["nonterminals"])
    prods = _prods(g)
    best: dict[str, tuple[int, list[int]]] = {}
    changed = True
    while changed:
        changed = False
        for p, (A, rhs) in enumerate(prods):
            if all(X not in N or X in best for X in rhs):
                size = sum(best[X][0] if X in N else 1 for X in rhs)
                if A not in best or size < best[A][0]:
                    best[A] = (size, [p] + [q for X in rhs if X in N for q in best[X][1]])
                    changed = True
    return {A: d for A, (_, d) in best.items()}


def _context(g, X):
    """A leftmost derivation from the start symbol with a hole at one occurrence of ``X``:
    ``(before, after)`` production lists, or None if ``X`` cannot be reached."""
    N = set(g["nonterminals"])
    prods = _prods(g)
    mini = _minimal(g)
    parent: dict[str, tuple[int, int]] = {g["start"]: (-1, -1)}
    todo = [g["start"]]
    while todo:
        A = todo.pop(0)
        for p, (B, rhs) in enumerate(prods):
            if B != A or any(Y in N and Y not in mini for Y in rhs):
                continue
            for k, Y in enumerate(rhs):
                if Y in N and Y not in parent:
                    parent[Y] = (p, k)
                    todo.append(Y)
    if X not in parent:
        return None
    before, after = [], []
    Y = X
    while Y != g["start"]:
        p, k = parent[Y]
        rhs = prods[p][1]
        left = [q for Z in rhs[:k] if Z in N for q in mini[Z]]
        right = [q for Z in rhs[k + 1:] if Z in N for q in mini[Z]]
        before = [p] + left + before
        after = after + right
        Y = prods[p][0]
    return before, after


def _random_string(g, X, rng, max_depth, mini):
    N = set(g["nonterminals"])
    prods = _prods(g)
    by_lhs: dict[str, list[int]] = {}
    for p, (A, _) in enumerate(prods):
        by_lhs.setdefault(A, []).append(p)
    out = []

    def go(Y, depth):
        if Y not in N:
            out.append(Y)
            return
        if depth >= max_depth:
            d = mini.get(Y)
            if d is None:
                raise RecursionError
            toks = _derive(g, Y, d)
            out.extend(toks)
            return
        choices = [p for p in by_lhs.get(Y, [])
                   if all(Z not in N or Z in mini for Z in prods[p][1])]
        p = rng.choice(choices)
        for Z in prods[p][1]:
            go(Z, depth + 1)

    go(X, 0)
    return out


def find_ambiguity(g: dict, strings: Iterable[Sequence[str]] = (), tries: int = 200,
                   max_depth: int = 6, max_len: int = 40, seed: int = 0,
                   symbols: Sequence[str] | None = None):
    """Search for a string with two parse trees. First the given ``strings`` (lists of tokens,
    from the start symbol); then, for each nonterminal of ``symbols`` (default: all), ``tries``
    random strings derived from it (depth ``max_depth``, at most ``max_len`` tokens), embedded
    in a shortest context from the start symbol. Returns ``(tokens, derivation, derivation,
    nonterminal)`` or None. Finding none proves nothing."""
    rng = random.Random(seed)
    mini = _minimal(g)
    strings = [list(s) for s in strings]
    candidates = [(g["start"], s) for s in strings]
    for X in (symbols or g["nonterminals"]):
        if X not in mini:
            continue
        for _ in range(tries):
            try:
                s = _random_string(g, X, rng, max_depth, mini)
            except RecursionError:
                break
            if len(s) <= max_len:
                candidates.append((X, s))
    given = len(strings)
    candidates = candidates[:given] + sorted(candidates[given:], key=lambda c: len(c[1]))
    seen = set()
    for X, s in candidates:
        if (X, tuple(s)) in seen:
            continue
        seen.add((X, tuple(s)))
        ch = _Chart(g, s)
        if ch.count(X, 0, len(s)) < 2:
            continue
        two = ch.trees(X, 0, len(s), 2)
        if len(two) < 2:
            continue
        if X == g["start"]:
            return s, two[0], two[1], X
        ctx = _context(g, X)
        if ctx is None:
            continue
        before, after = ctx
        d1, d2 = before + two[0] + after, before + two[1] + after
        toks = _derive(g, g["start"], d1)
        if toks is not None and toks == _derive(g, g["start"], d2):
            return toks, d1, d2, X
    return None


def cfg_ambiguous_certificate(g: dict, tokens: Sequence[str], derivations: Sequence[Sequence[int]],
                              name: str | None = None) -> dict:
    """A ``cfg-ambiguous`` certificate: the string and its two leftmost derivations (as
    ``find_ambiguity`` returns them)."""
    cert = {"kind": "cfg-ambiguous", "grammar": g, "string": list(tokens),
            "derivations": [list(d) for d in derivations]}
    if name is not None:
        cert["name"] = name
    return cert
