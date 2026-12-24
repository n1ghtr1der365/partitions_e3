# Partitions and Elementary Symmetric Polynomials: $o_3(n) \ge d_3(n)$

**Status:** `CANDIDATE_NEW` — complete elementary mathematical proof for **all $n \ge 21$** in [`PROOF.md`](PROOF.md) (with all finite cases $21 \le n \le 100\,000$ and tail constants independently verified in exact integer arithmetic by [`src/verify_proof.py`](src/verify_proof.py)), plus a **zero-`sorry`, zero-`native_decide` Lean 4 formalization for all $n \ge 100\,000$** (`Arxiv2408_13346.oddCount_three_ge_distinctCount_three_of_ge_100000`, Palomar-ready `partial_result`).

## Problem Statement

Upstream formalization: [`FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean) (added in PR `#10016`, 2026-12-09).

Reference: C. Ballantine, G. Beck, and M. Merca, *Partitions and elementary symmetric polynomials — an experimental approach*, [`arXiv:2408.13346`](https://arxiv.org/abs/2408.13346) (2024), Conjecture 1(ii).

For an integer partition $\lambda$ of $n$, let $\mathrm{pre}_3(\lambda)$ be the multiset of products of $3$ parts of $\lambda$ taken from distinct positions (the monomials of $e_3$ evaluated at the parts of $\lambda$). Define:
- $o_3(n) = |\{m \in \mathrm{pre}_3(\mathcal{P}(n)) : \forall x \in m,\; x \text{ odd}\}|$,
- $d_3(n) = |\{m \in \mathrm{pre}_3(\mathcal{P}(n)) : m \text{ has distinct elements}\}|$.

**Conjecture 1(ii):** For all $n \ge 21$, $d_3(n) \le o_3(n)$.

## Pre-Flight Openness Check (2026-12-24)

- `google-deepmind/formal-conjectures`: 0 open PRs (only merged `#10016` adding the statement).
- Public GitHub repos: 0 repos for `oddCount_three_ge_distinctCount_three` / `2408.13346`.
- Public GitHub code: only `dsj1984/whatssettled-data` catalog and external work on the $j = 2$ cases (`oneski/left-to-solve-dossiers` for $o_2 \ge d_2$, `kolinhuang0427/open-math-results` for $e_2 p_4(n)$).
- Palomar Registry: 0 entries for `2408.13346` / `oddCount_three_ge_distinctCount_three`.

## Proof Architecture (Elementary, Zero Analytic Number Theory)

Even though $\mathrm{pre}_3$ is not injective on all of $\mathcal{P}(n)$ (a collision exists at $n = 234$ by `arXiv:2606.00420`), we bypass collisions completely:

1. **Injective lower bound on $o_3(n)$ (`PartitionsE3/Lemma1.lean`):**
   On the subset $\mathcal{O}_{\ge 2\text{ ones}}(n)$ of odd-part partitions of $n$ containing at least two $1$s, $\mathrm{pre}_3$ is **strictly injective**:
   - The multiplicity of $1$ in $\mathrm{pre}_3(\lambda)$ is $\binom{c}{3}$, distinguishing $c = 2$ from $c \ge 3$ and uniquely determining $c \ge 3$.
   - Given $c \ge 2$, the remaining parts $1 < y_1 \le \dots \le y_r$ are uniquely recovered by induction: after peeling off all triples from $\{1^c, y_1, \dots, y_{t-1}\}$, the minimum remaining element of $\mathrm{pre}_3(\lambda)$ is $1 \cdot 1 \cdot y_t = y_t$.
   - Hence by Euler's partition theorem (`Nat.Partition.card_odds_eq_card_distincts`), $o_3(n) \ge 1 + D(n - 2)$ for all $n \ge 3$.

2. **Forbidden-4-tuple upper bound on $d_3(n)$ (`PartitionsE3/Lemma2.lean`):**
   - For $\ell(\lambda) \ge 4$, `Nodup (pre 3 λ)` forces all parts of $\lambda$ to be distinct.
   - For $\ell(\lambda) \ge 5$, `Nodup (pre 3 λ)` forbids any 4-tuple $\{a, b, c, d\} \subseteq \lambda$ with $a b = c d$.
   - Restricting to $S_{10} = \{1, 2, 3, 4, 5, 6, 8, 9, 10, 12\}$, only **585 of 1024** subsets ($57.1\%$) avoid the 17 equal-pair-product 4-tuples, giving $d_3(n) \le 1 + p_3(n) + R_S(n)$ for all $n \ge 40$, with $p_3(n) \le n^2$.

3. **Abel summation & $G_S$ monotonicity (`PartitionsE3/Lemma3.lean`):**
   - $G_S(m) = |\{\lambda \in \mathcal{D}(m) : \lambda \cap S_{10} = \emptyset\}|$ is non-decreasing for $m \ge 19$ (and $G_S(k) \le G_S(m)$ for all $k \le m$ whenever $m \ge 20$).
   - Abel summation over the $S_{10}$ sum histogram yields
     $$1024 \cdot 887 \cdot R_S(n) + 430 \cdot 887 \cdot D(n - 50) \le 1024 \cdot 887 \cdot D(n - 2) + 38 \cdot 1024 \cdot D(n + 42) \quad (n \ge 110).$$

4. **Elementary growth & quadratic lower bound on $D(m)$ (`PartitionsE3/Lemma4.lean`):**
   - A power-of-2 injection on odd-part partitions with no part $1$, combined with a binomial lower bound $\binom{3t}{t} \le (m + 1) D(m)$ and induction from $t = 199$ ($m \ge 99\,102$), proves $43 D(m) \le 44 D(m - 1)$ and $150 m^2 \le D(m)$ for all $m \ge 99\,102$.
   - Combining Lemmas 1–4 proves **$d_3(n) \le o_3(n)$ for all $n \ge 100\,000$** in Lean 4.

5. **Finite range $21 \le n \le 99\,999$ (`src/verify_proof.py`):**
   - Independently verified in exact integer arithmetic (passes in ~8s, zero floating-point tolerances): direct partition enumeration for $21 \le n \le 40$, exact `o_3(n) ≥ d_3(n)` for small $n$, and exact integer DP confirming $D(n - 2) \ge p_3(n) + R_S(n)$ for all $90 \le n \le 100\,000$ (plus $41 \le n \le 89$ directly).

## Lean 4 Formalization & Palomar Compatibility

- **Toolchain:** `leanprover/lean4:v4.35.0-rc2` (`Mathlib v4.35.0-rc2`).
- **Main theorem:** `Arxiv2408_13346.oddCount_three_ge_distinctCount_three_of_ge_100000` in [`Challenge.lean`](Challenge.lean) and proved in [`PartitionsE3/Lemma4.lean`](PartitionsE3/Lemma4.lean) (exported by [`Solution.lean`](Solution.lean)).
- **Axioms:** Only standard Lean axioms `[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 `native_decide`).
- **Palomar metadata:** [`formalization.yaml`](formalization.yaml) (`scope: "partial_result"`) and [`comparator.json`](comparator.json) use the flattened plain-ASCII namespace `Arxiv2408_13346` for `leanexport`/comparator compatibility, with all auxiliary definitions (`pre`, `oddCount`, `distinctCount`) matching upstream verbatim.

## Verification Commands

```bash
# 1. Exact integer verification of finite cases (21 <= n <= 100,000) and all tail constants (~8s)
python src/verify_proof.py

# 2. Lean 4 kernel verification of all n >= 100,000 (0 sorry, standard axioms only)
lake build
```
