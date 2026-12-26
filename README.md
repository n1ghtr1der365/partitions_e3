# Ballantine–Beck–Merca Conjecture 1(ii): $o_3(n) \ge d_3(n)$

This repository contains a **complete, self-contained elementary proof and Lean 4 formalization** (requiring zero analytic number theory, zero `sorry`, and zero `native_decide`) of Conjecture 1(ii) of Ballantine, Beck, and Merca (*Partitions and elementary symmetric polynomials — an experimental approach*, [`arXiv:2408.13346`](https://arxiv.org/abs/2408.13346)) for **all integers $n \ge 21$**.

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

## Summary of Verification

The entire theorem `Arxiv2408_13346.oddCount_three_ge_distinctCount_three` (for **all $n \ge 21$**) is formally proved inside Lean 4 (`v4.35.0-rc2`) using only the three standard axioms `[propext, Classical.choice, Quot.sound]`, with **0 `sorry`** and **0 `native_decide`**:

| Range | Lean 4 Modules | Proof Method |
| :--- | :--- | :--- |
| **$n \ge 12\,600$** | [`Lemma1.lean`](PartitionsE3/Lemma1.lean)–[`Lemma4.lean`](PartitionsE3/Lemma4.lean) | Injective lower bound on $o_3(n)$, forbidden 4-tuple upper bound over $S_{10}$, kernel-checked Abel summation, and an elementary 2-block binomial lower bound on $D(m)$ |
| **$80 \le n < 12\,600$** | [`FiniteMidCheck.lean`](PartitionsE3/FiniteMidCheck.lean), [`FiniteMid.lean`](PartitionsE3/FiniteMid.lean) | Generating-function polynomials packed into GMP `Nat` integers in base $2^{370}$ via Kronecker substitution, Newton-identity band compression, and a single bitwise range check (`decide +kernel`) with a full algebraic soundness proof |
| **$21 \le n < 80$** | [`FiniteSmallCheck.lean`](PartitionsE3/FiniteSmallCheck.lean), [`FiniteSmall.lean`](PartitionsE3/FiniteSmall.lean) | Factored Kronecker upper bound over $S_{11} \cup T_{10}$ in base $2^{26}$ (closing $49 \le n < 80$ directly) plus 1,170 pre-sorted odd-part witnesses for $21 \le n \le 48$ with unified disjointness from $\mathcal{O}_{\ge 2\text{ ones}}(n)$ |

An independent exact-integer Python script ([`src/verify_proof.py`](src/verify_proof.py)) is also included as a standalone cross-check of the finite range $21 \le n \le 100\,000$ and tail constants.

---

## How the Proof Works

1. **Injective lower bound on $o_3(n)$ ([`PartitionsE3/Lemma1.lean`](PartitionsE3/Lemma1.lean)):**  
   Restrict $\mathrm{pre}_3$ to odd-part partitions containing at least two $1$s. On this subset, $\mathrm{pre}_3$ **is strictly injective**: the multiplicity of $1$ in $\mathrm{pre}_3(\lambda)$ equals $\binom{c}{3}$ (recovering the number $c$ of $1$s), and the remaining parts $1 < y_1 \le \dots \le y_r$ are uniquely reconstructed by peeling off the smallest remaining product $1 \cdot 1 \cdot y_t = y_t$ one part at a time. Combining this with Euler's theorem (`Nat.Partition.card_odds_eq_card_distincts`) yields

   $$o_3(n) \ge 1 + D(n - 2) \qquad (n \ge 3),$$

   where $D(m)$ denotes the number of partitions of $m$ into distinct parts.

2. **Forbidden 4-tuple upper bound on $d_3(n)$ ([`PartitionsE3/Lemma2.lean`](PartitionsE3/Lemma2.lean)):**  
   For $\ell(\lambda) \ge 4$, duplicate-free $\mathrm{pre}_3(\lambda)$ forces all parts of $\lambda$ to be distinct; for $\ell(\lambda) \ge 5$, it forbids any 4-tuple $\lbrace a, b, c, d \rbrace \subseteq \lambda$ with $ab = cd$. Testing just the 10-element set $S_{10} = \lbrace 1, 2, 3, 4, 5, 6, 8, 9, 10, 12 \rbrace$ already eliminates **439 of its 1024 subsets** (leaving 585 admissible subsets, or $57.1\%$), giving

   $$d_3(n) \le 1 + p_3(n) + R_S(n) \qquad (n \ge 40), \qquad p_3(n) \le \lfloor n^2/12 \rfloor + n,$$

   where $p_3(n)$ counts 3-part partitions and $R_S(n)$ counts distinct-part partitions whose intersection with $S_{10}$ is admissible.

3. **Monotonicity of $G_S$ and kernel-checked Abel summation ([`PartitionsE3/Lemma3.lean`](PartitionsE3/Lemma3.lean)):**  
   Let $G_S(m)$ count distinct-part partitions of $m$ disjoint from $S_{10}$. We prove $G_S$ is non-decreasing for $m \ge 19$ (and $G_S(k) \le G_S(m)$ for all $k \le m$ whenever $m \ge 20$). Abel summation over the exact subset-sum histogram of subsets of $S_{10}$ avoiding the 17 equal-pair-product quadruples (with the finite prefix-sum inequalities checked via `decide +kernel`) yields

   $$1024 \cdot 887 \cdot R_S(n) + 430 \cdot 887 \cdot D(n - 50) \le 1024 \cdot 887 \cdot D(n - 2) + 38 \cdot 1024 \cdot D(n + 42) \qquad (n \ge 110).$$

4. **Asymptotic tail $n \ge 12\,600$ ([`PartitionsE3/Lemma4.lean`](PartitionsE3/Lemma4.lean)):**  
   A power-of-2 injection on odd-part partitions with no part $1$, combined with a 2-block binomial lower bound $2^{7t-1}\binom{7t}{t} \le (m + 1) D(m)$ (for $103t^2 + 9t \le 4m$) and a weighted stars-and-bars upper bound, proves

   $$43 \, D(m) \le 44 \, D(m - 1) \qquad \text{and} \qquad 150 \, m^2 \le D(m) \qquad (m \ge 12\,513),$$

   closing **$d_3(n) \le o_3(n)$ for all $n \ge 12\,600$**.

5. **Mid-range $80 \le n < 12\,600$ ([`PartitionsE3/FiniteMidCheck.lean`](PartitionsE3/FiniteMidCheck.lean), [`PartitionsE3/FiniteMid.lean`](PartitionsE3/FiniteMid.lean)):**  
   Packs the generating functions for $G_S$, $D$, and $R_S$ up to $N = 12\,600$ into single GMP `Nat` integers in base $B = 2^{370}$ (having proved $D(12\,600) < 2^{350}$ via an elementary 20-block Markov bound at $x = 127/128$). Large-part factors ($k > 1145$) are compressed into 10 bands via Newton's identities and power-of-2 geometric-series power sums, while $k \in [13, 1145]$ uses a shift-and-add loop with bitwise truncation; a closed-form quadratic generating function and a single bitwise subtraction verify $12\,D(n - 2) \ge n^2 + 12n + 12\,R_S(n)$ for all $80 \le n < 12\,600$ inside the Lean 4 kernel (`decide +kernel`, verified by both Lean 4 and `con-ron --verified`).

6. **Small range $21 \le n < 80$ ([`PartitionsE3/FiniteSmallCheck.lean`](PartitionsE3/FiniteSmallCheck.lean), [`PartitionsE3/FiniteSmall.lean`](PartitionsE3/FiniteSmall.lean)):**  
   Extends the forbidden-quadruple filter to $S_{11} = \lbrace 1,\dots,10,12 \rbrace$ together with forbidden singletons in $T_{10} = \lbrace 14,15,16,18,20,21,24,27,28,30 \rbrace$, packed in base $2^{26}$ (with $D(80) < 2^{26}$ proved via a 16-block Markov bound at $x = 9/10$). Subtracting $D_{\le 3}(n)$ closes $49 \le n < 80$ directly against $1 + D(n - 2)$. For $21 \le n \le 48$, 1,170 explicit odd-part witnesses are verified in-kernel to be strictly sorted by $\mathrm{pre}_3$ and disjoint from $\mathcal{O}_{\ge 2\text{ ones}}(n)$ (by a unified minimum-part sum bound), closing all remaining cases $21 \le n \le 48$.

---

## Repository Structure

| Path | Description |
| :--- | :--- |
| [`Challenge.lean`](Challenge.lean) | Palomar challenge interface: verbatim upstream definitions (`pre`, `oddCount`, `distinctCount`) and target theorem `Arxiv2408_13346.oddCount_three_ge_distinctCount_three` (`21 ≤ n`) |
| [`Solution.lean`](Solution.lean) | Palomar solution entry point exporting the zero-`sorry` proof |
| [`PartitionsE3.lean`](PartitionsE3.lean) | Top-level assembly dispatching `21 ≤ n < 80`, `80 ≤ n < 12600`, and `12600 ≤ n` |
| [`PartitionsE3/`](PartitionsE3/) | Modular Lean 4 proof (`Defs`, `Lemma1`–`Lemma4`, `FiniteMidCheck`, `FiniteMid`, `FiniteSmallCheck`, `FiniteSmall`) |
| [`PROOF.md`](PROOF.md) | Human-readable elementary proof |
| [`src/verify_proof.py`](src/verify_proof.py) | Independent standalone exact-integer cross-check for $21 \le n \le 100\,000$ |
| [`formalization.yaml`](formalization.yaml) & [`comparator.json`](comparator.json) | Palomar Registry metadata (`scope: full_proof`, plain-ASCII namespace `Arxiv2408_13346`) |

---

## Reproducing Verification

Requires Lean 4 (`leanprover/lean4:v4.35.0-rc2` via `elan`):
```bash
lake build
```
To inspect the axioms used by the main theorem:
```bash
printf 'import Solution\n#print axioms Arxiv2408_13346.oddCount_three_ge_distinctCount_three\n' | lake env lean --stdin
```
Expected output:
```text
'Arxiv2408_13346.oddCount_three_ge_distinctCount_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## References

- C. Ballantine, G. Beck, and M. Merca, *Partitions and elementary symmetric polynomials — an experimental approach*, [`arXiv:2408.13346`](https://arxiv.org/abs/2408.13346) (2024).
- Google DeepMind, *Formal Conjectures*: [`FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean).

## License

Licensed under the [Apache License 2.0](LICENSE).
