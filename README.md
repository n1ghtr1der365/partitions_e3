# Partitions and Elementary Symmetric Polynomials: $o_3(n) \ge d_3(n)$

**Status:** `CANDIDATE_NEW` — complete elementary mathematical proof in [`PROOF.md`](PROOF.md), with all finite cases ($21 \le n \le 100\,000$) and tail constants independently verified in exact integer arithmetic by [`src/verify_proof.py`](src/verify_proof.py). Lean 4 formalization pending.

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

## Proof Strategy (from Triage)

Even though $\mathrm{pre}_3$ is not injective on all of $\mathcal{P}(n)$ (a collision exists at $n = 234$ by `arXiv:2606.00420`), we can bypass collisions completely:

1. **Injective lower bound on $o_3(n)$:**
   On the subset $\mathcal{O}_{\ge 2\text{ ones}}(n)$ of odd-part partitions of $n$ containing at least two $1$s, $\mathrm{pre}_3$ is **strictly injective**:
   - The multiplicity of $1$ in $\mathrm{pre}_3(\lambda)$ is $\binom{c}{3}$, which distinguishes $c = 2$ from $c \ge 3$ and uniquely determines $c$ when $c \ge 3$.
   - Given $c \ge 2$, the remaining parts $1 < y_1 \le y_2 \le \dots \le y_r$ are uniquely recovered by induction: after peeling off all triples from $\{1^c, y_1, \dots, y_{t-1}\}$, the minimum remaining element of $\mathrm{pre}_3(\lambda)$ is $1 \cdot 1 \cdot y_t = y_t$.
   - Hence by Euler's partition theorem, $o_3(n) \ge 1 + |\mathcal{O}_{\ge 2\text{ ones}}(n)| = 1 + |\mathcal{O}(n - 2)| = 1 + D(n - 2)$, where $D(m)$ is the number of partitions of $m$ into distinct parts.

2. **Forbidden-4-tuple upper bound on $d_3(n)$:**
   - For $\ell(\lambda) \ge 4$, `Nodup (pre 3 λ)` forces all parts of $\lambda$ to be distinct ($\lambda \in \mathcal{D}(n)$).
   - For $\ell(\lambda) \ge 5$, `Nodup (pre 3 λ)` forbids any 4-tuple $\{a, b, c, d\} \subseteq \lambda$ with $a b = c d$ (since $a b x = c d x$ for any 5th part $x$).
   - Restricting to the 10-element set $S = \{1, 2, 3, 4, 5, 6, 8, 9, 10, 12\}$, only **585 of 1024** subsets ($57.1\%$) avoid $a b = c d$.
   - Let $P_S(q) = \sum_{A \subseteq S \text{ good}} q^{\sum A}$ and $R_S(n) = [q^n]\bigl(P_S(q) \prod_{m \notin S}(1 + q^m)\bigr)$. For all $n \ge 40$, $d_3(n) \le 1 + p_3(n) + R_S(n)$.
   - Numerically verified via `src/bounds.py`: $D(n - 2) \ge p_3(n) + D_4(n) + R_S(n)$ holds for all $n \ge 90$ (and even earlier without $D_4(n)$).

3. **Closing the proof:**
   - Establish an elementary growth bound on $G_S(n) = [q^n] \prod_{m \notin S} (1 + q^m)$ (e.g., $G_S(n) \le c \cdot G_S(n - 62)$ for all $n \ge N_0$) to prove $D(n - 2) \ge p_3(n) + R_S(n)$ for **all** $n \ge N_0$.
   - Verify the finite range $21 \le n < N_0$ directly (using exact `o_3(n)` vs `d_3(n)` for small $n$, and the DP bound for intermediate $n$).

## Running the Triage / Bounds Script

```bash
python src/bounds.py
```
