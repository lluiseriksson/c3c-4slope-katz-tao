# Sharp Shannon and Non-Shannon Barriers at 7/4 for the 4-Slope Katz–Tao Constant and an Exact 185/106 Separation at Five Slopes

Companion code, exact rational/integer certificates, C++ exhaustive two-page `Q4` Ingleton checker, AST-pure zero-float Python verifier, and pure-`Init` Lean 4.36.0 formalization for **AIRR.SCIENCE** working paper [`ARR-2026-0A6RKD7CYT9H7REA`](https://airr.science/papers/ARR-2026-0A6RKD7CYT9H7REA/).

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Main Results Verified in This Repository

1. **Universal Single-Fiber Shannon Barrier at $7/4$:** Analytic polymatroid obstruction proving that no single-fiber conditional-copy Shannon LP over any number of leaves $m \ge 1$ and any finite set of distinct input slopes $\Sigma$ can beat $7/4$.
2. **Exact Five-Slope Non-Shannon Separation ($185/106 < 7/4$, All Abelian Groups):**
   $$106\,H(X-Y) \le 51\,H(X) + 55\,H(Y) + 47\,H(X+Y) + 28\,H(X+2Y) + 4\,H(X+3Y)$$
   valid in **every** discrete abelian group (no 2- or 3-torsion assumption), proved on a single 2-leaf $Y$-star via one application of Dougherty–Freiling–Zeger entry 77 (`DFZ-77`, 119-row Copy-Lemma certificate) and 11 purely integral abelian-group functional recoveries.
3. **Exact 40-Closed-Space Single-Page and Two-Page `Q4` Non-Shannon Barrier at $7/4$ for $C_{3c} = \mathrm{SD}(\{0,1,2,\infty\}; -1)$:**
   - Explicit 13-plane, 40-closed-space integer polymatroid satisfying all Shannon inequalities, all $40^4 = 2{,}560{,}000$ Ingleton inequalities (formally verified in pure-`Init` Lean 4.36.0 without `native_decide`!), the entire infinite Matúš family ($s \ge 1$), and all 10 DFZ non-Shannon inequalities.
   - Amalgamated two-page `Q4` barrier verified exhaustively in exact integer C++ (`barrier_q4/exhaustive.cpp`) across all 7 canonical glues (`X, S, Z, F, E, P, G`; up to $1023^4 = 1{,}095{,}222{,}947{,}841$ quadruples).
4. **Exact All-Abelian-Group 4-Slope Weighted Inequality & Quantitative Slack:**
   $$3\,H(X,Y) + H(X-Y) \le 2\,H(X) + 2\,H(Y) + 2\,H(X+Y) + H(X+2Y)$$
   with strict support-dependent slack $7M - 4H(D) \ge \min(M/2, M^4/(165888 n^2))$ ($n = |\operatorname{supp}(X+Y)|$) and exact classification of all five 2-leaf fibers ($X,Y,S \to 7/4$; $T \to 11/6$; $D \to 2$), contrasted with the 3-slope `S`-star Ingleton drop $9/5 < 11/6$ and 3-slope pure-Shannon calibration $262/143 < 11/6$.

## Quick Verification

```bash
# 1. Pure-stdlib AST-(0,0,0) zero-float verifier + 10/10 adversarial red controls
python3 verify_zero_float.py

# 2. Full pytest -W error suite (including 480 empirical tests across 12 cyclic groups with 2/3-torsion)
pytest -W error -v

# 3. C++ exhaustive two-page Q4 Ingleton verification (all 7 glues: X S Z F E P G)
cd barrier_q4
g++ -O3 -std=c++17 -shared -fPIC exhaustive.cpp -o exhaustive.so
python3 prove_q4.py X S Z F E P G

# 4. Pure-Init Lean 4.36.0 build (-DwarningAsError=true, 0 sorryAx, 0 Classical.choice, 0 native_decide)
cd ../lean
lake build
lake env lean C3cKatzTao/AuditAxioms.lean
```

## License

- Software, certificates, and Lean 4 formalization: **MIT License** (`LICENSE`).
- Accompanying paper: **CC-BY-4.0**.
