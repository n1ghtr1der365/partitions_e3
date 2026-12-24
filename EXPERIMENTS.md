# Experiments Log — `partitions_e3` (`arXiv:2408.13346`)

## 2026-12-24 — Category Sweep, Openness Check & Triage

### Sweep & Candidate Comparison
Swept `WrittenOnTheWallII` and `Arxiv` (`origin/main @ 5f2098d`):
- `WrittenOnTheWallII/GraphConjecture180`: 0 PRs, 0 repos. 8-worker SA (~1.5M evals across $n = 9..15$) + structured graph zoo hit `gap = 0` repeatedly, never `< 0`.
- `Arxiv/2409.17724/ForestCuts`: 0 PRs, 0 relevant repos. 8-worker SA (~6.6M evals across $n = 9..15$, $m = 3n - 7$) hit `best_forest_cuts = 1`, never `0`.
- `Arxiv/2603.22010/BollobasMeir`: Already has external work (`lavidal/SolvedConjectures`, `shaivsaga/formal-math-shelf`).
- **`Arxiv/2408.13346/PartitionsElementarySymmetric` (selected):** 0 PRs, 0 repos, 0 Palomar entries, and a direct elementary proof angle!

### Brute-Force Calibration ($n = 18..26$)
Exact brute-force enumeration of all partitions $\mathcal{P}(n)$ matching Lean's `oddCount 3 n` and `distinctCount 3 n`:
- $n = 18$: $o_3 = 42, d_3 = 45$ ($-3$)
- $n = 19$: $o_3 = 54, d_3 = 52$ ($+2$)
- $n = 20$: $o_3 = 60, d_3 = 60$ ($0$)
- $n = 21$: $o_3 = 76, d_3 = 69$ ($+7$)
- $n = 22$: $o_3 = 84, d_3 = 82$ ($+2$)
- $n = 23$: $o_3 = 104, d_3 = 99$ ($+5$)
- $n = 24$: $o_3 = 117, d_3 = 114$ ($+3$)
- $n = 25$: $o_3 = 142, d_3 = 129$ ($+13$)
- $n = 26$: $o_3 = 159, d_3 = 149$ ($+10$)

### Elementary Bound Triage
- Injectivity of $\mathrm{pre}_3$ on $\mathcal{O}_{\ge 2\text{ ones}}(n)$ gives $o_3(n) \ge 1 + D(n - 2)$.
- Forbidding $a b = c d$ inside $S = \{1, 2, 3, 4, 5, 6, 8, 9, 10, 12\}$ leaves $585 / 1024 = 57.1\%$ of subsets.
- Numerically, $D(n - 2) \ge p_3(n) + D_4(n) + R_S(n)$ holds for all $n \ge 90$ (checked up to $n = 200$).

### Complete Elementary Proof & Exact Verification
- Designed a 100% elementary proof (zero complex analysis / Hardy–Ramanujan) combining:
  1. Injectivity of $\mathrm{pre}_3$ on $\mathcal{O}_{\ge 2}(n)$ $\implies o_3(n) \ge 1 + D(n - 2)$,
  2. Forbidden $a b = c d$ on $S = \{1,2,3,4,5,6,8,9,10,12\}$ ($585/1024$ good) $\implies d_3(n) \le 1 + p_3(n) + R_S(n)$ for $n \ge 40$,
  3. Monotonicity of $G_S(m)$ for $m \ge 19$ + greedy matching of $547/585$ good subsets $\implies D(n-2) - R_S(n) \ge \frac{430}{1024} D(n-50) - \frac{38}{887} D(n+42)$ for $n \ge 82$,
  4. Power-of-2 injection on $\mathcal{O}_{\text{no } 1}(m)$ + $\binom{3t}{t}/(m+1)$ lower bound on $D(m)$ + exact induction from $t = 199$ ($m \ge 99\,102$) $\implies D(m-1) \ge \frac{43}{44} D(m)$ and $D(m) \ge 150 m^2$, closing all $n \ge 100\,000$.
- `python src/verify_proof.py` verified every finite case ($21 \le n \le 100\,000$) and every tail constant in exact integer arithmetic in ~7.9s. Written up in `PROOF.md`.
