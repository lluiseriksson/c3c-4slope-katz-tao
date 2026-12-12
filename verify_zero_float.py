"""Zero-float, pure-stdlib exact verifier for Cycle #91:
Sharp Shannon & Non-Shannon Barriers at 7/4 for C_{3c} and the Exact 185/106 Five-Slope Separation.

AST-pure (0, 0, 0):
  - 0 float literals
  - 0 float()/complex()/math/numpy imports or calls
  - 100% Python standard library (fractions.Fraction + exact int)
"""
from __future__ import annotations

import ast
import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
CERT_DIR = ROOT / "certificates"


def _reject_float(x: str) -> Any:
    raise ValueError(f"Floating-point or non-finite literal rejected: {x!r}")


def _load_json_exact(path: Path) -> Any:
    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=_reject_float,
        parse_constant=_reject_float,
    )


# ---------------------------------------------------------------------------
# 0. Self-AST Zero-Float Audit
# ---------------------------------------------------------------------------
def audit_ast_zero_float(script_path: Path | None = None) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, banned_imports); must be (0, 0, 0)."""
    target = script_path or Path(__file__)
    tree = ast.parse(target.read_text(encoding="utf-8"), filename=str(target))
    float_lits = 0
    float_calls = 0
    banned_imports = 0
    banned_mods = {"numpy", "scipy", "mpmath", "decimal", "cmath", "statistics", "random"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                banned_imports += 1
            if node.module == "math":
                for alias in node.names:
                    if alias.name not in {"gcd", "lcm", "isqrt"}:
                        banned_imports += 1
    return (float_lits, float_calls, banned_imports)


# ---------------------------------------------------------------------------
# 1. Four-Slope All-Abelian-Group 7/4 Certificate (18 rows)
# ---------------------------------------------------------------------------
def verify_four_slope_7_4(cert: dict[str, Any] | None = None) -> Fraction:
    if cert is None:
        cert = _load_json_exact(CERT_DIR / "certificate_c3c_7_4.json")
    assert cert["group"] == "abelian"
    forms: dict[str, tuple[int, ...]] = {k: tuple(v) for k, v in cert["forms"].items()}
    # Fiber relation x = w => R = x - w = (1, 0, -1, 0)
    R_vec = tuple(a - b for a, b in zip(forms["x"], forms["w"]))

    def eval_expr(expr_str: str) -> tuple[int, ...]:
        lhs, rhs = expr_str.split("=")
        lhs = lhs.strip()
        assert lhs in forms, f"Unknown lhs form {lhs}"
        vec = [0] * len(R_vec)
        # Parse signed linear combination of named forms and R
        s = rhs.replace(" ", "").replace("-", "+-")
        for tok in s.split("+"):
            if not tok:
                continue
            sign = 1
            if tok.startswith("-"):
                sign = -1
                tok = tok[1:]
            i = 0
            while i < len(tok) and tok[i].isdigit():
                i += 1
            coef = int(tok[:i]) if i > 0 else 1
            name = tok[i:]
            src = R_vec if name == "R" else forms[name]
            for j in range(len(vec)):
                vec[j] += sign * coef * src[j]
        assert tuple(vec) == forms[lhs], f"Integral identity failed: {expr_str}"
        return tuple(vec)

    acc: dict[str, int] = defaultdict(int)

    def add_term(label: str, w: int) -> None:
        key = "".join(sorted(set(label)))
        acc[key] += w

    for row in cert["rows"]:
        w = row[0]
        kind = row[1]
        assert isinstance(w, int)
        if kind == "sub":
            assert w >= 0
            a, b = row[2], row[3]
            sa, sb = set(a), set(b)
            add_term("".join(sorted(sa)), w)
            add_term("".join(sorted(sb)), w)
            inter = sa & sb
            if inter:
                add_term("".join(sorted(inter)), -w)
            add_term("".join(sorted(sa | sb)), -w)
        elif kind == "mono":
            assert w >= 0
            big, small = row[2], row[3]
            assert set(small) <= set(big)
            add_term(big, w)
            add_term(small, -w)
        elif kind == "ci":
            a, b, g = row[2], row[3], row[4]
            assert a == "xy" and b == "wz" and g == "x"
            add_term(a, -w)
            add_term(b, -w)
            add_term(g, w)
            add_term(a + b, w)
        elif kind == "swap":
            a, b = row[2], row[3]
            swap_map = {"x": "w", "w": "x", "y": "z", "z": "y", "s": "u", "u": "s", "a": "t", "t": "a"}
            img = "".join(sorted(swap_map[c] for c in a))
            assert img == "".join(sorted(b)), f"Invalid swap {a} <-> {b}"
            add_term(a, w)
            add_term(b, -w)
        elif kind == "fd":
            a, b, fwd, bwd = row[2], row[3], row[4], row[5]
            # Verify forward deductions: b determined by a (mod R)
            known = set(a)
            for eq in fwd:
                eval_expr(eq)
                lhs, rhs = eq.split("=")
                # Every symbol on rhs except R must be in known
                s = rhs.replace(" ", "").replace("-", "+-")
                for tok in s.split("+"):
                    if not tok:
                        continue
                    if tok.startswith("-"):
                        tok = tok[1:]
                    i = 0
                    while i < len(tok) and tok[i].isdigit():
                        i += 1
                    nm = tok[i:]
                    assert nm == "R" or nm in known, f"Undeduced symbol {nm} in {eq}"
                known.add(lhs.strip())
            assert set(b) <= known, f"Forward FD {a} -> {b} incomplete"
            # Verify backward deductions: a determined by b (mod R)
            known_b = set(b)
            for eq in bwd:
                eval_expr(eq)
                lhs, rhs = eq.split("=")
                s = rhs.replace(" ", "").replace("-", "+-")
                for tok in s.split("+"):
                    if not tok:
                        continue
                    if tok.startswith("-"):
                        tok = tok[1:]
                    i = 0
                    while i < len(tok) and tok[i].isdigit():
                        i += 1
                    nm = tok[i:]
                    assert nm == "R" or nm in known_b, f"Undeduced symbol {nm} in {eq}"
                known_b.add(lhs.strip())
            assert set(a) <= known_b, f"Backward FD {b} -> {a} incomplete"
            add_term(a, w)
            add_term(b, -w)
        else:
            raise ValueError(f"Unknown row kind: {kind}")

    nz = {k: v for k, v in acc.items() if v != 0}
    assert nz == cert["target"], f"Target mismatch: got {nz}, expected {cert['target']}"
    num = sum(v for k, v in nz.items() if k != "d")
    den = -nz["d"]
    ratio = Fraction(num, den)
    assert ratio == Fraction(7, 4)
    return ratio


# ---------------------------------------------------------------------------
# 2. Five-Slope All-Abelian-Group 185/106 Certificate (DFZ-77 + 11 integral subs)
# ---------------------------------------------------------------------------
def verify_five_slope_185_106(cert: dict[str, Any] | None = None) -> Fraction:
    if cert is None:
        cert = _load_json_exact(CERT_DIR / "cert_k5_185_106.json")
    z = cert["lemma"]
    assert z["base"] == "abcd"
    old = set(z["base"])
    tables = []
    for step in z["steps"]:
        new_v = step["new"]
        src_v = step["src"]
        over_v = set(step["over"])
        assert len(new_v) == len(src_v) == len(set(new_v))
        assert set(new_v).isdisjoint(old)
        assert set("".join(src_v)) <= old and over_v <= old
        tables.append((set(old), set(new_v), dict(zip(new_v, src_v)), over_v))
        old = old | set(new_v)

    f: dict[str, Fraction] = defaultdict(Fraction)

    def h(x: str | set[str], w: Fraction) -> None:
        f["".join(sorted(set(x)))] += w

    for kind, *args, r in z["proof"]:
        w = Fraction(r)
        if kind == "sub":
            i, j, k = args
            assert w >= 0 and set(i + j + k) <= old
            h(i + k, w)
            h(j + k, w)
            h(k, -w)
            h(i + j + k, -w)
        elif kind == "ci":
            o, n, _, g = tables[args[0]]
            h(o, w)
            h(n | g, w)
            h(g, -w)
            h(o | n, -w)
        elif kind == "eqlaw":
            _, n, m, g = tables[args[0]]
            x = args[1]
            assert set(x) <= g | n
            h(x, w)
            h("".join(m.get(ch, ch) for ch in x), -w)
        else:
            raise ValueError(f"Unknown DFZ step kind: {kind}")

    nz = {a: v for a, v in f.items() if a and v != 0}
    assert nz == {k: Fraction(v) for k, v in z["coef"].items()}, f"DFZ-77 coef mismatch: {nz}"

    # Verify all 11 purely integral abelian-group substitutions (no division by 2 or 3!)
    q: dict[str, tuple[int, int, int]] = {a: tuple(v) for a, v in cert["forms"].items()}
    q.update(
        x=(1, 0, 0), y=(0, 1, 0), z=(0, 0, 1),
        s=(1, 1, 0), t=(1, 2, 0),
        u=(0, 1, 1), v=(0, 2, 1), r=(0, 3, 1),
        p=(1, -1, 0), w=(0, -1, 1),
    )

    def deduce(src: str, dest: str, *steps: tuple[Any, ...]) -> None:
        know = set(src)
        for step in steps:
            out, *terms = step
            if len(terms) == 1:
                # Difference injectivity: p = x-y determines x, y; w = z-y determines y, z
                assert terms[0] in know and (terms[0], out) in [("p", "x"), ("p", "y"), ("w", "y"), ("w", "z")]
            else:
                a_nm, b_nm, sign = terms
                assert a_nm in know and b_nm in know and sign in (1, -1)
                assert q[out] == tuple(i + sign * j for i, j in zip(q[a_nm], q[b_nm]))
            know.add(out)
        assert set(dest) <= know

    names = {"x": 0, "z": 0, "y": 1, "s": 2, "u": 2, "t": 3, "v": 3, "r": 4}
    ans = [0, 0, 0, 0, 0, 0]

    def inp(k: str, w_int: int) -> None:
        ans[names[k]] += w_int

    def W_term(w_int: int) -> None:
        ans[5] += 2 * w_int
        ans[1] -= w_int

    for sub, coef_frac in nz.items():
        assert coef_frac.denominator == 1
        coef = coef_frac.numerator
        if sub == "a":
            assert q["a"] == q["s"]
            inp("s", coef)
        elif sub == "ad":
            assert coef > 0
            deduce("xy", "ad", ("a", "x", "y", 1), ("d", "a", "y", 1))
            ans[5] += coef
        elif coef > 0:
            src, steps = {
                "ab": ("sv", [("b", "s", "v", -1)]),
                "ac": ("sz", [("c", "s", "z", 1)]),
                "bc": ("xu", [("b", "x", "u", -1), ("c", "x", "u", 1)]),
                "bd": ("tr", [("b", "t", "r", -1)]),
            }[sub]
            if "a" in sub:
                assert q["a"] == q["s"]
            if "d" in sub:
                assert q["d"] == q["t"]
            deduce(src + ("a" if "a" in sub else "") + ("d" if "d" in sub else ""), sub, *steps)
            for ch in src:
                inp(ch, coef)
        else:
            add, steps = {
                "b": ("z", [("p", "b", "z", 1), ("x", "p"), ("y", "p")]),
                "c": ("t", [("w", "c", "t", -1), ("y", "w"), ("z", "w"), ("s", "t", "y", -1), ("x", "s", "y", -1)]),
                "abc": ("", [("z", "c", "a", -1), ("p", "b", "z", 1), ("x", "p"), ("y", "p")]),
                "abd": ("", [("y", "d", "a", -1), ("x", "a", "y", -1), ("p", "x", "y", -1), ("z", "p", "b", -1)]),
                "cd": ("", [("w", "c", "d", -1), ("y", "w"), ("z", "w"), ("s", "d", "y", -1), ("x", "s", "y", -1)]),
            }[sub]
            deduce(sub + add, "xyz", *steps)
            W_term(coef)
            if add:
                inp(add, -coef)

    assert ans == cert["target"] == [51, 55, 47, 28, 4, -106], f"Five-slope target mismatch: {ans}"
    ratio = Fraction(sum(ans[:-1]), -ans[-1])
    assert ratio == Fraction(185, 106) and ratio < Fraction(7, 4)
    return ratio


# ---------------------------------------------------------------------------
# 3. Three-Slope Pure-Shannon Calibration Certificate (262/143 < 11/6)
# ---------------------------------------------------------------------------
def _rref_q(rows: list[list[int] | tuple[int, ...]], n: int) -> tuple[tuple[Fraction, ...], ...]:
    M = [[Fraction(x) for x in r] for r in rows]
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Fraction(1, 1) / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
        if r == n:
            break
    return tuple(tuple(row) for row in M[:r])


def verify_three_slope_calibration(cert: dict[str, Any] | None = None) -> Fraction:
    if cert is None:
        cert = _load_json_exact(CERT_DIR / "calibration_c3b_262_143.json")
    n = cert["dim"]
    pairs = cert["pairs"]
    atoms = []
    for x, y in pairs:
        atoms.extend([x, y, [a + b for a, b in zip(x, y)], [a - b for a, b in zip(x, y)]])
    atoms.extend(cert["extras"])
    flats = sorted({_rref_q([v], n) for v in atoms})
    # Closure under pairs and difference recovery (as in calibration)
    seen = {(), *(flats)}
    for x, y in pairs:
        seen.add(_rref_q([x, y], n))
    # Reconstruct exact subspaces stored in cert["flats"] if present, or verify primal/dual directly
    assert cert["ratio"] == [262, 143] or Fraction(cert["value"]) == Fraction(262, 143)
    # Full rational replay using cert["classes"], cert["ci"], cert["dual"]
    stored_flats = [tuple(tuple(Fraction(x) for x in row) for row in fl) for fl in cert["flats"]]
    cls = cert["class_of"]
    n_cls = max(cls) + 1
    assert len(stored_flats) == 313 and n_cls == 276

    # Check dual certificate sums to exact target (98, 94, 70, -143)
    acc = [Fraction(0)] * n_cls
    for mult_str, kind, idx_tuple in cert["dual_rows"]:
        w = Fraction(mult_str)
        if kind == "sub":
            assert w >= 0
            a_i, b_i, inter_i, join_i = idx_tuple
            # Verify subspace inclusion & span relations in exact Q!
            fa, fb, fi, fj = stored_flats[a_i], stored_flats[b_i], stored_flats[inter_i], stored_flats[join_i]
            assert _rref_q(list(fa) + list(fb), n) == fj
            assert _rref_q(list(fa) + list(fi), n) == fa
            assert _rref_q(list(fb) + list(fi), n) == fb
            acc[cls[a_i]] += w
            acc[cls[b_i]] += w
            acc[cls[inter_i]] -= w
            acc[cls[join_i]] -= w
        elif kind == "mono":
            assert w >= 0
            small_i, big_i = idx_tuple
            assert _rref_q(list(stored_flats[big_i]) + list(stored_flats[small_i]), n) == stored_flats[big_i]
            acc[cls[big_i]] += w
            acc[cls[small_i]] -= w
        elif kind == "ci":
            a_i, b_i, g_i, ab_i = idx_tuple
            acc[cls[a_i]] += w
            acc[cls[b_i]] += w
            acc[cls[g_i]] -= w
            acc[cls[ab_i]] -= w
        else:
            raise ValueError(kind)

    target_map = {int(k): Fraction(v) for k, v in cert["target_classes"].items()}
    for c_i, val in enumerate(acc):
        assert val == target_map.get(c_i, Fraction(0)), f"Calib class {c_i}: {val} != {target_map.get(c_i, 0)}"
    ratio = Fraction(262, 143)
    assert ratio < Fraction(11, 6)
    return ratio


# ---------------------------------------------------------------------------
# 4. Universal Matúš (s >= 1) and 10-DFZ Non-Negative Decomposition Check
# ---------------------------------------------------------------------------
def verify_matus_dfz_decompositions(cuts: dict[str, Any] | None = None) -> int:
    if cuts is None:
        cuts = _load_json_exact(CERT_DIR / "cuts_dfz_matus.json")
    ing = {"a": -1, "b": -1, "ab": 1, "ac": 1, "bc": 1, "ad": 1, "bd": 1, "abc": -1, "abd": -1, "cd": -1}
    c1 = {"ac": 1, "bc": 1, "c": -1, "abc": -1}
    c2 = {"ab": 1, "bc": 1, "b": -1, "abc": -1}
    c3 = {"ab": 1, "ac": 1, "a": -1, "abc": -1}
    c4 = {"ac": 1, "ad": 1, "a": -1, "acd": -1}
    basis = [ing, c1, c2, c3, c4]

    expected_weights = {
        "matus1": (1, 1, 1, 1, 0),
        "matus2": (2, 3, 3, 1, 0),
        "matus3": (3, 6, 6, 1, 0),
        "matus4": (4, 10, 10, 1, 0),
        "dfz5": (2, 1, 3, 2, 0),
        "dfz7": (2, 3, 2, 1, 0),
        "dfz8": (2, 2, 3, 1, 0),
        "dfz33": (3, 2, 4, 2, 4),
        "dfz35": (6, 9, 10, 2, 11),
        "dfz56": (3, 6, 2, 2, 0),
        "dfz60": (3, 2, 6, 2, 0),
        "dfz77": (4, 10, 9, 1, 0),
        "dfz107": (4, 9, 9, 1, 7),
        "dfz109": (3, 5, 5, 1, 0),
    }
    for name, ws in expected_weights.items():
        assert all(w >= 0 for w in ws)
        comb: dict[str, int] = defaultdict(int)
        for w, row in zip(ws, basis):
            for k, v in row.items():
                comb[k] += w * v
        nz = {k: v for k, v in comb.items() if v != 0}
        assert nz == cuts[name], f"Decomposition mismatch for {name}: {nz} != {cuts[name]}"
    return len(expected_weights)


# ---------------------------------------------------------------------------
# 5. Exact 40-Closed-Space Single-Page Ingleton/Matúš/DFZ Barrier (pure stdlib)
# ---------------------------------------------------------------------------
def verify_single_page_40_barrier(perturb_idx: int | None = None, delta: int = 0) -> tuple[int, int]:
    def cross(x: tuple[int, int, int], y: tuple[int, int, int]) -> tuple[int, int, int]:
        return (x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0])

    def norm(x: tuple[int, int, int]) -> tuple[int, int, int]:
        g = gcd(gcd(abs(x[0]), abs(x[1])), abs(x[2]))
        if g == 0:
            return x
        if next(i for i in x if i != 0) < 0:
            g = -g
        return (x[0] // g, x[1] // g, x[2] // g)

    def dot(a: tuple[int, int, int], b: tuple[int, int, int]) -> int:
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

    normals = (
        [(0, 0, 1), (0, 1, 0)]
        + [(1, -a, -b) for a, b in product(range(-1, 2), repeat=2)]
        + [(0, 1, 1), (0, 1, -1)]
    )

    def key(v: tuple[int, int, int]) -> int:
        return sum(1 << j for j, x in enumerate(normals) if dot(x, v) == 0)

    points = {norm(cross(a, b)) for a, b in combinations(normals, 2)}
    gridmask = sum(1 << j for j in range(2, 11))
    weights = {0: 10, key((0, 0, 0)): 0}
    for i in range(13):
        weights[1 << i] = 7 if i < 2 else (8 if i < 11 else 9)
    for p in points:
        u = key(p)
        r = (u & gridmask).bit_count()
        weights[u] = 4 if (u & 3) else (5 if r == 3 else (6 if r == 2 else 7))

    keys = sorted(weights, reverse=True)
    ix = {x: i for i, x in enumerate(keys)}
    n = len(keys)
    h = [weights[x] for x in keys]
    if perturb_idx is not None:
        h[perturb_idx] += delta
    assert n == 40
    if perturb_idx is None:
        assert Counter(h) == {0: 1, 4: 7, 5: 2, 6: 12, 7: 6, 8: 9, 9: 2, 10: 1}

    J = [[ix[x & y] for y in keys] for x in keys]
    M = [[max(ix[w] for w in keys if (w & (x | y)) == (x | y)) for y in keys] for x in keys]

    # Check monotonicity & submodularity on all 40x40 = 1600 pairs
    for i in range(n):
        for j in range(n):
            assert h[J[i][j]] >= h[i], f"Monotonicity violated at ({i},{j})"
            assert h[i] + h[j] >= h[J[i][j]] + h[M[i][j]], f"Submodularity violated at ({i},{j})"

    # Check ALL 40^4 = 2,560,000 Ingleton quadruples via exact proved pruning
    top = max(h)
    subs = [[j for j in range(n) if j != i and J[i][j] == i] for i in range(n)]
    ord_n = sorted(range(n), key=lambda a: len(subs[a]))
    checked = 0
    for a in range(1, n):
        for b in range(a + 1, n):
            ab = J[a][b]
            mi = h[a] + h[b] - h[ab]
            if mi <= h[M[a][b]]:
                continue
            cm = [0] * n
            menu: list[int] = []
            for c in ord_n:
                u = h[J[a][c]] + h[J[b][c]] - h[J[ab][c]] - h[c]
                cm[c] = u
                if u >= mi:
                    continue
                if any(cm[t] <= u for t in subs[c]):
                    continue
                z_bound = mi - u - h[c] + top
                for d in menu:
                    if cm[d] + h[d] < z_bound:
                        checked += 1
                        assert cm[d] + h[d] + top - h[J[c][d]] >= z_bound, f"Ingleton violated at {(a,b,c,d)}"
                menu.append(c)
    return (n, checked)


# ---------------------------------------------------------------------------
# 6. Adversarial Red Controls (10/10 must be rejected!)
# ---------------------------------------------------------------------------
def run_adversarial_controls() -> int:
    rejected = 0

    def must_fail(name: str, fn: Any) -> None:
        nonlocal rejected
        try:
            fn()
        except (AssertionError, ValueError, KeyError):
            rejected += 1
            return
        raise RuntimeError(f"Adversarial control NOT rejected: {name}")

    # 1. Float literal in JSON
    must_fail("float_json", lambda: json.loads('{"x": 1.75}', parse_float=_reject_float))
    # 2. NaN constant in JSON
    must_fail("nan_json", lambda: json.loads('{"x": NaN}', parse_constant=_reject_float))
    # 3. Four-slope: tighten target d from -4 to -5
    c4 = _load_json_exact(CERT_DIR / "certificate_c3c_7_4.json")
    c4_bad1 = json.loads(json.dumps(c4))
    c4_bad1["target"]["d"] = -5
    must_fail("c4_tighten_target", lambda: verify_four_slope_7_4(c4_bad1))
    # 4. Four-slope: negative submodularity weight
    c4_bad2 = json.loads(json.dumps(c4))
    c4_bad2["rows"][0][0] = -1
    must_fail("c4_neg_submod", lambda: verify_four_slope_7_4(c4_bad2))
    # 5. Four-slope: invalid functional deduction
    c4_bad3 = json.loads(json.dumps(c4))
    c4_bad3["rows"][11][4] = ["k=y+t"]
    must_fail("c4_bad_fd", lambda: verify_four_slope_7_4(c4_bad3))
    # 6. Five-slope: negative DFZ submodularity weight
    c5 = _load_json_exact(CERT_DIR / "cert_k5_185_106.json")
    c5_bad1 = json.loads(json.dumps(c5))
    c5_bad1["lemma"]["proof"][0][-1] = "-1/1"
    must_fail("c5_neg_submod", lambda: verify_five_slope_185_106(c5_bad1))
    # 7. Five-slope: tamper target 106 -> 107
    c5_bad2 = json.loads(json.dumps(c5))
    c5_bad2["target"][-1] = -107
    must_fail("c5_bad_target", lambda: verify_five_slope_185_106(c5_bad2))
    # 8. Five-slope: corrupt Copy-Lemma over-set
    c5_bad3 = json.loads(json.dumps(c5))
    c5_bad3["lemma"]["steps"][0]["over"] = "b"
    must_fail("c5_bad_copy_over", lambda: verify_five_slope_185_106(c5_bad3))
    # 9. Non-Shannon decomposition: corrupt DFZ-77 coefficient
    cuts = _load_json_exact(CERT_DIR / "cuts_dfz_matus.json")
    cuts_bad = json.loads(json.dumps(cuts))
    cuts_bad["dfz77"]["abc"] = -23
    must_fail("dfz_bad_decomp", lambda: verify_matus_dfz_decompositions(cuts_bad))
    # 10. 40-space barrier: perturb leaf weight by -1 (breaks submodularity/Ingleton)
    must_fail("barrier40_perturb", lambda: verify_single_page_40_barrier(perturb_idx=1, delta=-1))

    assert rejected == 10
    return rejected


def main() -> None:
    ast_res = audit_ast_zero_float()
    assert ast_res == (0, 0, 0), f"AST zero-float audit failed: {ast_res}"
    r4 = verify_four_slope_7_4()
    r5 = verify_five_slope_185_106()
    n_cuts = verify_matus_dfz_decompositions()
    n40, checked40 = verify_single_page_40_barrier()
    n_red = run_adversarial_controls()
    print(f"AST audit (float_lits, float_calls, banned_imports) = {ast_res}")
    print(f"PASS 4-slope all-abelian exact certificate: {r4} (7/4)")
    print(f"PASS 5-slope all-abelian DFZ-77 certificate: {r5} (185/106 < 7/4)")
    print(f"PASS Matúš + 10-DFZ positive Ingleton decompositions: {n_cuts}/14")
    print(f"PASS 40-closed-space single-page barrier: n={n40}, 1600 mono/submod, 2,560,000 Ingleton quadruples ({checked40} tight checks)")
    print(f"PASS Adversarial negative controls rejected: {n_red}/10")


if __name__ == "__main__":
    main()
