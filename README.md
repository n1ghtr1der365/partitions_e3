# Ballantine–Beck–Merca Conjecture 1(ii): $o_3(n) \ge d_3(n)$

This repository contains a **complete, self-contained elementary proof** (requiring zero analytic number theory) of Conjecture 1(ii) of Ballantine, Beck, and Merca (*Partitions and elementary symmetric polynomials — an experimental approach*, [`arXiv:2408.13346`](https://arxiv.org/abs/2408.13346)) for **all $n \ge 21$**, together with a **zero-`sorry`, zero-`native_decide` Lean 4 formalization** of the entire infinite tail **$n \ge 100\,000$**.

---

## The Problem

By Euler's classical partition theorem (1748), the number of partitions of $n$ into **odd parts** equals the number of partitions of $n$ into **distinct parts**.

Ballantine, Beck, and Merca (`arXiv:2408.13346`) study an analogue of Euler's theorem obtained by passing every partition through the monomials of an elementary symmetric polynomial. Given an integer partition $\lambda = (\lambda_1, \dots, \lambda_\ell)$ of $n$, define $\mathrm{pre}_j(\lambda)$ to be the multiset of all products of $j$ parts chosen from distinct positions:

$$\mathrm{pre}_j(\lambda) = \lbrace \lambda_{i_1} \lambda_{i_2} \cdots \lambda_{i_j} \mid 1 \le i_1 < i_2 < \cdots < i_j \le \ell \rbrace.$$

For example, at $n = 11$ and $j = 3$:
- For $\lambda = (5, 3, 2, 1)$, the four triple products are $5\cdot 3\cdot 2 = 30$, $5\cdot 3\cdot 1 = 15$, $5\cdot 2\cdot 1 = 10$, and $3\cdot 2\cdot 1 = 6$, so $\mathrm{pre}_3(\lambda) = \lbrace 30, 15, 10, 6 \rbrace$. All elements are pairwise distinct, though some are even.
- For $\lambda' = (5, 3, 1, 1, 1)$, all parts are odd, so every triple product in $\mathrm{pre}_3(\lambda')$ is odd, even though values repeat (e.g., $5 \cdot 3 \cdot 1 = 15$ occurs three times).
- Any partition with fewer than $3$ parts maps to the empty multiset $\emptyset$, which is vacuously both all-odd and pairwise distinct.

As $\lambda$ ranges over all partitions $\mathcal{P}(n)$ of $n$, we count the **distinct multisets** in the image $\mathrm{pre}_3(\mathcal{P}(n))$ satisfying each condition:

$$o_3(n) = \bigl|\lbrace m \in \mathrm{pre}_3(\mathcal{P}(n)) \mid \text{every element of } m \text{ is odd} \rbrace\bigr|,$$

$$d_3(n) = \bigl|\lbrace m \in \mathrm{pre}_3(\mathcal{P}(n)) \mid m \text{ has pairwise distinct elements} \rbrace\bigr|.$$

When $j = 1$, $\mathrm{pre}_1(\lambda) = \lambda$, so $o_1(n) = d_1(n)$ identically by Euler's theorem. For $j = 3$, two competing effects break the exact equality:
1. **Small-length partitions boost $d_3(n)$:** Every partition of length $3$ has a singleton multiset $\mathrm{pre}_3(\lambda) = \lbrace abc \rbrace$, which is automatically duplicate-free. For small $n \le 20$, these short partitions can push $d_3(n)$ above $o_3(n)$.
2. **Collisions and multiplicative constraints:** The map $\mathrm{pre}_3$ is not injective on $\mathcal{P}(n)$ (a collision exists at $n = 234$; see `arXiv:2606.00420`), so $o_3(n)$ cannot simply be equated to the number of odd-part partitions. Conversely, for a partition of length $\ge 5$ to have all distinct triple products, it cannot even contain four parts satisfying $ab = cd$ (since $abx = cdx$ for any fifth part $x$).

**Theorem (Ballantine–Beck–Merca Conjecture 1(ii)).** For every integer $n \ge 21$,

$$d_3(n) \le o_3(n).$$

Upstream formal statement: [`FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean).

---

## Summary of Results

| Component | Coverage | Verification Method | Axioms / Dependencies |
| :--- | :--- | :--- | :--- |
| **Lean 4 Formalization** (`Solution.lean`, `PartitionsE3/`) | **All $n \ge 100\,000$** | Lean 4 kernel (`v4.35.0-rc2`, `lake build`) | `[propext, Classical.choice, Quot.sound]` only (0 `sorry`, 0 `native_decide`) |
| **Exact Finite & Constant Verifier** (`src/verify_proof.py`) | **$21 \le n \le 100\,000$** + all tail constants | Exact arbitrary-precision integer arithmetic (~8s) | Python 3 standard library only |
| **Complete Elementary Proof** (`PROOF.md`) | **All $n \ge 21$** | Human-readable proof matching Lean 4 + `verify_proof.py` | Self-contained (zero Hardy–Ramanujan asymptotics) |

**Why is the Lean 4 theorem stated for $n \ge 100\,000$?**  
To remain strictly compatible with Palomar Registry verification, the Lean 4 formalization avoids `native_decide` (which introduces the untrusted compiler axiom `Lean.ofReduceBool`). Evaluating a $100\,000$-entry partition DP table purely inside Lean 4's call-by-name kernel is computationally prohibitive, so the Lean 4 proof settles all infinitely many cases $n \ge 100\,000$ while [`src/verify_proof.py`](src/verify_proof.py) independently checks every remaining finite case $21 \le n \le 99\,999$ in exact integer arithmetic.

---

## How the Proof Works

The proof bypasses both global non-injectivity of $\mathrm{pre}_3$ and analytic partition asymptotics via four elementary steps:

1. **Injective lower bound on $o_3(n)$ ([`PartitionsE3/Lemma1.lean`](PartitionsE3/Lemma1.lean)):**  
   Restrict $\mathrm{pre}_3$ to odd-part partitions containing at least two $1$s. On this subset, $\mathrm{pre}_3$ **is strictly injective**: the multiplicity of $1$ in $\mathrm{pre}_3(\lambda)$ equals $\binom{c}{3}$ (recovering the number $c$ of $1$s), and the remaining parts $1 < y_1 \le \dots \le y_r$ are uniquely reconstructed by peeling off the smallest remaining product $1 \cdot 1 \cdot y_t = y_t$ one part at a time. Combining this with Euler's theorem (`Nat.Partition.card_odds_eq_card_distincts`) yields

   $$o_3(n) \ge 1 + D(n - 2) \qquad (n \ge 3),$$

   where $D(m)$ denotes the number of partitions of $m$ into distinct parts.

2. **Forbidden 4-tuple upper bound on $d_3(n)$ ([`PartitionsE3/Lemma2.lean`](PartitionsE3/Lemma2.lean)):**  
   For $\ell(\lambda) \ge 4$, duplicate-free $\mathrm{pre}_3(\lambda)$ forces all parts of $\lambda$ to be distinct; for $\ell(\lambda) \ge 5$, it forbids any 4-tuple $\lbrace a, b, c, d \rbrace \subseteq \lambda$ with $ab = cd$. Testing just the 10-element set $S_{10} = \lbrace 1, 2, 3, 4, 5, 6, 8, 9, 10, 12 \rbrace$ already eliminates **439 of its 1024 subsets** (leaving 585 admissible subsets, or $57.1\%$), giving

   $$d_3(n) \le 1 + p_3(n) + R_S(n) \qquad (n \ge 40), \qquad p_3(n) \le n^2,$$

   where $p_3(n)$ counts 3-part partitions and $R_S(n)$ counts distinct-part partitions whose intersection with $S_{10}$ is admissible.

3. **Monotonicity of $G_S$ and kernel-checked Abel summation ([`PartitionsE3/Lemma3.lean`](PartitionsE3/Lemma3.lean)):**  
   Let $G_S(m)$ count distinct-part partitions of $m$ disjoint from $S_{10}$. We prove $G_S$ is non-decreasing for $m \ge 19$ (and $G_S(k) \le G_S(m)$ for all $k \le m$ whenever $m \ge 20$). Inside Lean 4, `PartitionsE3/Lemma3.lean` derives the key linear inequality directly via **Abel summation over the exact subset-sum histogram of subsets of $S_{10}$ avoiding the 17 equal-pair-product quadruples, with the finite prefix-sum inequalities checked inside the Lean 4 kernel via `decide +kernel`** (independent of Python):

   $$1024 \cdot 887 \cdot R_S(n) + 430 \cdot 887 \cdot D(n - 50) \le 1024 \cdot 887 \cdot D(n - 2) + 38 \cdot 1024 \cdot D(n + 42) \qquad (n \ge 110).$$

   *(Separately, [`PROOF.md`](PROOF.md) also presents an equivalent greedy-matching derivation verified in Python as an expository argument; the compared Lean theorem relies solely on the kernel-checked Abel summation in `PartitionsE3/Lemma3.lean`.)*

4. **Elementary growth and quadratic lower bound on $D(m)$ ([`PartitionsE3/Lemma4.lean`](PartitionsE3/Lemma4.lean)):**  
   A power-of-2 injection on odd-part partitions with no part $1$, combined with a binomial lower bound $\binom{3t}{t} \le (m + 1) D(m)$ and induction from $t = 199$ ($m \ge 99\,102$), proves

   $$43 \, D(m) \le 44 \, D(m - 1) \qquad \text{and} \qquad 150 \, m^2 \le D(m) \qquad (m \ge 99\,102).$$

   Iterating the ratio bound 92 times from $n - 50$ to $n + 42$ closes **$d_3(n) \le o_3(n)$ for all $n \ge 100\,000$**.

5. **Finite verification for $21 \le n \le 99\,999$ ([`src/verify_proof.py`](src/verify_proof.py), outside Lean):**  
   - For $80 \le n \le 100\,000$: checks the sufficient recurrence-based bound $D(n - 2) \ge \lfloor n^2/12 \rfloor + n + R_S(n)$ using Euler's pentagonal recurrence for $D(n)$ (cross-checked against direct DP up to $n = 200$) and exact polynomial division for $G_S(n)$.
   - For $21 \le n \le 79$: uses a conditional procedure that first compares $1 + D(n - 2)$ against $1 + p_3(n) + |\mathcal{D}_{\ge 4}^{\text{nodup}}(n)|$ (which already succeeds for all $47 \le n \le 79$), and for the 26 remaining cases ($21 \le n \le 46$) computes exact $o_3(n)$ directly from $\mathcal{O}(n)$ and verifies $o_3(n) \ge 1 + p_3(n) + |\mathcal{D}_{\ge 4}^{\text{nodup}}(n)|$.

---

## Repository Structure

| Path | Description |
| :--- | :--- |
| [`Challenge.lean`](Challenge.lean) | Palomar challenge interface: verbatim upstream definitions (`pre`, `oddCount`, `distinctCount`) and target theorem `Arxiv2408_13346.oddCount_three_ge_distinctCount_three_of_ge_100000` |
| [`Solution.lean`](Solution.lean) | Palomar solution entry point exporting the zero-`sorry` proof |
| [`PartitionsE3/`](PartitionsE3/) | Modular Lean 4 proof (`Defs.lean`, `Lemma1.lean`, `Lemma2.lean`, `Lemma3.lean`, `Lemma4.lean`) |
| [`PROOF.md`](PROOF.md) | Complete human-readable elementary proof for all $n \ge 21$ |
| [`src/verify_proof.py`](src/verify_proof.py) | Standalone exact-integer verifier for $21 \le n \le 100\,000$ and all tail constants |
| [`formalization.yaml`](formalization.yaml) & [`comparator.json`](comparator.json) | Palomar Registry metadata (`scope: partial_result`, plain-ASCII namespace `Arxiv2408_13346`) |

---

## Reproducing Verification

### 1. Lean 4 Formal Proof ($n \ge 100\,000$)
Requires Lean 4 (`leanprover/lean4:v4.35.0-rc2` via `elan`):
```bash
lake build
```
To inspect the axioms used by the main theorem:
```bash
printf 'import Solution\n#print axioms Arxiv2408_13346.oddCount_three_ge_distinctCount_three_of_ge_100000\n' | lake env lean --stdin
```
Expected output:
```text
'Arxiv2408_13346.oddCount_three_ge_distinctCount_three_of_ge_100000' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. Exact Integer Verification ($21 \le n \le 100\,000$)
Requires Python 3 (no external packages):
```bash
python src/verify_proof.py
```

---

## References

- C. Ballantine, G. Beck, and M. Merca, *Partitions and elementary symmetric polynomials — an experimental approach*, [`arXiv:2408.13346`](https://arxiv.org/abs/2408.13346) (2024).
- Google DeepMind, *Formal Conjectures*: [`FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean).

## License

Licensed under the [Apache License 2.0](LICENSE).
