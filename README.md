# Elementary Proof & Lean 4 Formalization of Ballantine–Beck–Merca Conjecture 1(ii)

> **Conjecture 1(ii) (`arXiv:2408.13346`):** For every integer $n \ge 21$, $o_3(n) \ge d_3(n)$.

This repository contains a **complete, self-contained elementary proof** (requiring zero analytic number theory) of Conjecture 1(ii) of Ballantine, Beck, and Merca (*Partitions and elementary symmetric polynomials — an experimental approach*, [`arXiv:2408.13346`](https://arxiv.org/abs/2408.13346)) for **all $n \ge 21$**, together with a **zero-`sorry`, zero-`native_decide` Lean 4 formalization** of the entire infinite tail **$n \ge 100\,000$**.

---

## Summary of Results

| Component | Coverage | Verification Method | Axioms / Dependencies |
| :--- | :--- | :--- | :--- |
| **Lean 4 Formalization** (`Solution.lean`, `PartitionsE3/`) | **All $n \ge 100\,000$** | Lean 4 kernel (`v4.35.0-rc2`, `lake build`) | `[propext, Classical.choice, Quot.sound]` only (0 `sorry`, 0 `native_decide`) |
| **Exact Finite & Constant Verifier** (`src/verify_proof.py`) | **$21 \le n \le 100\,000$** + all tail constants | Exact arbitrary-precision integer arithmetic (~8s) | Python 3 standard library only |
| **Complete Elementary Proof** (`PROOF.md`) | **All $n \ge 21$** | Human-readable proof matching Lean 4 + `verify_proof.py` | Self-contained (zero Hardy–Ramanujan asymptotics) |

**Why the split at $n = 100\,000$?**  
To remain strictly compatible with Palomar Registry verification, the Lean 4 formalization avoids `native_decide` (which introduces the compiler axiom `Lean.ofReduceBool`). Evaluating a $100\,000$-entry partition DP table purely inside Lean 4's call-by-name kernel is computationally prohibitive, so the Lean 4 proof establishes all infinitely many cases $n \ge 100\,000$ while [`src/verify_proof.py`](src/verify_proof.py) independently checks every remaining finite case $21 \le n \le 99\,999$ in exact integer arithmetic.

---

## Problem Statement

For an integer partition $\lambda \in \mathcal{P}(n)$, let $\mathrm{pre}_3(\lambda)$ denote the multiset of all products of $3$ parts of $\lambda$ chosen at distinct positions (the monomials of the elementary symmetric polynomial $e_3$ evaluated at the parts of $\lambda$). Define:
- $o_3(n) = \bigl|\{m \in \mathrm{pre}_3(\mathcal{P}(n)) : \forall x \in m,\; x \text{ is odd}\}\bigr|$,
- $d_3(n) = \bigl|\{m \in \mathrm{pre}_3(\mathcal{P}(n)) : m \text{ has pairwise distinct elements}\}\bigr|$.

**Theorem (Ballantine–Beck–Merca Conjecture 1(ii)).** *For every integer $n \ge 21$, $d_3(n) \le o_3(n)$.*

Upstream formal statement: [`FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean).

---

## Proof Architecture

Although $\mathrm{pre}_3$ is not globally injective on $\mathcal{P}(n)$ (a collision occurs at $n = 234$; see `arXiv:2606.00420`), the proof avoids collisions entirely via four elementary lemmas:

1. **Injective lower bound on $o_3(n)$ ([`PartitionsE3/Lemma1.lean`](PartitionsE3/Lemma1.lean)):**  
   Restricted to odd-part partitions containing at least two $1$s ($\mathcal{O}_{\ge 2}(n)$), $\mathrm{pre}_3$ is **strictly injective**: the multiplicity of $1$ in $\mathrm{pre}_3(\lambda)$ is $\binom{c}{3}$, and the remaining parts $1 < y_1 \le \dots \le y_r$ are uniquely recovered by peeling off the minimum remaining product $1 \cdot 1 \cdot y_t = y_t$ at each step. By Euler's partition theorem (`Nat.Partition.card_odds_eq_card_distincts`),
   $$o_3(n) \ge 1 + D(n - 2) \qquad (n \ge 3),$$
   where $D(m)$ is the number of partitions of $m$ into distinct parts.

2. **Forbidden 4-tuple upper bound on $d_3(n)$ ([`PartitionsE3/Lemma2.lean`](PartitionsE3/Lemma2.lean)):**  
   For $\ell(\lambda) \ge 4$, `Nodup (pre 3 λ)` forces all parts of $\lambda$ to be distinct; for $\ell(\lambda) \ge 5$, it forbids any 4-tuple $\{a, b, c, d\} \subseteq \lambda$ with $a b = c d$ (since $a b x = c d x$ for any fifth part $x$). Restricting to $S_{10} = \{1, 2, 3, 4, 5, 6, 8, 9, 10, 12\}$, only **585 of 1024** subsets ($57.1\%$) avoid the 17 equal-pair-product 4-tuples, yielding
   $$d_3(n) \le 1 + p_3(n) + R_S(n) \qquad (n \ge 40), \qquad p_3(n) \le n^2.$$

3. **Monotonicity of $G_S$ & Abel summation ([`PartitionsE3/Lemma3.lean`](PartitionsE3/Lemma3.lean)):**  
   The restricted distinct-part count $G_S(m) = |\{\lambda \in \mathcal{D}(m) : \lambda \cap S_{10} = \emptyset\}|$ is non-decreasing for $m \ge 19$ (and satisfies $G_S(k) \le G_S(m)$ for all $k \le m$ whenever $m \ge 20$). Abel summation over the $S_{10}$ subset-sum histogram gives
   $$1024 \cdot 887 \cdot R_S(n) + 430 \cdot 887 \cdot D(n - 50) \le 1024 \cdot 887 \cdot D(n - 2) + 38 \cdot 1024 \cdot D(n + 42) \qquad (n \ge 110).$$

4. **Elementary growth & quadratic lower bound on $D(m)$ ([`PartitionsE3/Lemma4.lean`](PartitionsE3/Lemma4.lean)):**  
   A power-of-2 injection on odd-part partitions with no part $1$, combined with a binomial lower bound $\binom{3t}{t} \le (m + 1) D(m)$ and induction from $t = 199$ ($m \ge 99\,102$), proves $43 D(m) \le 44 D(m - 1)$ and $150 m^2 \le D(m)$ for all $m \ge 99\,102$. Combining Lemmas 1–4 establishes **$d_3(n) \le o_3(n)$ for all $n \ge 100\,000$**.

5. **Finite verification for $21 \le n \le 99\,999$ ([`src/verify_proof.py`](src/verify_proof.py)):**  
   Verifies $D(n - 2) \ge p_3(n) + R_S(n)$ for all $80 \le n \le 100\,000$ via Euler's pentagonal recurrence (cross-checked against direct DP), and checks $21 \le n \le 79$ directly by exact partition enumeration.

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
