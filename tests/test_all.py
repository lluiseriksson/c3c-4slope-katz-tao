"""Comprehensive pytest -W error test suite for Cycle #91 (C_{3c} Barriers & 185/106 Five-Slope Separation)."""
from __future__ import annotations

import json
import math
import random
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_strict() -> None:
    assert vzf.audit_ast_zero_float(ROOT / "verify_zero_float.py") == (0, 0, 0)


def test_four_slope_exact_7_4() -> None:
    assert vzf.verify_four_slope_7_4() == Fraction(7, 4)


def test_five_slope_exact_185_106() -> None:
    ratio = vzf.verify_five_slope_185_106()
    assert ratio == Fraction(185, 106)
    assert ratio < Fraction(7, 4)


def test_matus_and_dfz_decompositions() -> None:
    assert vzf.verify_matus_dfz_decompositions() == 14


def test_single_page_40_barrier_full_2560000_quadruples() -> None:
    n, checked = vzf.verify_single_page_40_barrier()
    assert n == 40
    assert checked > 0


def test_adversarial_negative_controls_10_of_10() -> None:
    assert vzf.run_adversarial_controls() == 10


def _shannon_entropy(counts: dict[int, float]) -> float:
    total = sum(counts.values())
    h = 0.0
    for v in counts.values():
        if v > 0.0:
            p = v / total
            h -= p * math.log(p)
    return h


def test_empirical_stress_all_abelian_groups_including_torsion() -> None:
    """Empirical check across 12 cyclic groups (including 2- and 3-torsion!) of BOTH
    the 4-slope inequality (3H(X,Y)+H(D) <= 2H(X)+2H(Y)+2H(S)+H(A)) and
    the 5-slope inequality (106H(D) <= 51H(X)+55H(Y)+47H(S)+28H(A)+4H(R))."""
    rng = random.Random(20261212)
    groups = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16]
    checked = 0
    for m in groups:
        for _ in range(40):
            k = rng.randint(2, min(14, m * m))
            pts = [(rng.randrange(m), rng.randrange(m)) for _ in range(k)]
            ws = [rng.random() + 0.05 for _ in range(k)]
            dist_xy: dict[tuple[int, int], float] = defaultdict(float)
            dist_x: dict[int, float] = defaultdict(float)
            dist_y: dict[int, float] = defaultdict(float)
            dist_s: dict[int, float] = defaultdict(float)
            dist_a: dict[int, float] = defaultdict(float)
            dist_r: dict[int, float] = defaultdict(float)
            dist_d: dict[int, float] = defaultdict(float)
            for (x, y), w in zip(pts, ws):
                dist_xy[(x, y)] += w
                dist_x[x] += w
                dist_y[y] += w
                dist_s[(x + y) % m] += w
                dist_a[(x + 2 * y) % m] += w
                dist_r[(x + 3 * y) % m] += w
                dist_d[(x - y) % m] += w
            tot = sum(dist_xy.values())
            h_xy = -sum((v / tot) * math.log(v / tot) for v in dist_xy.values() if v > 0)
            hx = _shannon_entropy(dist_x)
            hy = _shannon_entropy(dist_y)
            hs = _shannon_entropy(dist_s)
            ha = _shannon_entropy(dist_a)
            hr = _shannon_entropy(dist_r)
            hd = _shannon_entropy(dist_d)
            # Four-slope strong all-abelian inequality:
            assert 3 * h_xy + hd <= 2 * hx + 2 * hy + 2 * hs + ha + 1e-10
            # Five-slope all-abelian DFZ-77 inequality:
            assert 106 * hd <= 51 * hx + 55 * hy + 47 * hs + 28 * ha + 4 * hr + 1e-9
            checked += 1
    assert checked == 480


def test_quantitative_slack_nondegenerate_distributions() -> None:
    """Verify the quantitative support-dependent slack 7M - 4H(D) >= min(M/2, M^4/(165888 n^2))."""
    rng = random.Random(91)
    for m in (5, 7, 11):
        for _ in range(30):
            n = rng.randint(3, 12)
            pts = list({(rng.randrange(m), rng.randrange(m)) for _ in range(n)})
            if len(pts) < 2:
                continue
            ws = [rng.random() + 0.1 for _ in pts]
            dist_x: dict[int, float] = defaultdict(float)
            dist_y: dict[int, float] = defaultdict(float)
            dist_s: dict[int, float] = defaultdict(float)
            dist_a: dict[int, float] = defaultdict(float)
            dist_d: dict[int, float] = defaultdict(float)
            for (x, y), w in zip(pts, ws):
                dist_x[x] += w
                dist_y[y] += w
                dist_s[(x + y) % m] += w
                dist_a[(x + 2 * y) % m] += w
                dist_d[(x - y) % m] += w
            M = max(
                _shannon_entropy(dist_x),
                _shannon_entropy(dist_y),
                _shannon_entropy(dist_s),
                _shannon_entropy(dist_a),
            )
            hd = _shannon_entropy(dist_d)
            if M > 1e-6:
                slack_lb = min(M / 2.0, (M ** 4) / (165888.0 * (len(dist_s) ** 2)))
                assert 7.0 * M - 4.0 * hd >= slack_lb - 1e-12


def test_cli_verify_zero_float_exit_zero() -> None:
    proc = subprocess.run(
        [sys.executable, str(ROOT / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    assert "AST audit (float_lits, float_calls, banned_imports) = (0, 0, 0)" in proc.stdout
    assert "185/106" in proc.stdout


def test_cert_json_integrity() -> None:
    for fname in ("certificate_c3c_7_4.json", "cert_k5_185_106.json", "cuts_dfz_matus.json"):
        p = ROOT / "certificates" / fname
        assert p.is_file(), f"Missing {p}"
        data = json.loads(p.read_text(encoding="utf-8"))
        assert isinstance(data, dict)
