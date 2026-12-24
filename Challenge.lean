module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Advertised Statement: `Arxiv2408_13346.oddCount_three_ge_distinctCount_three_of_ge_100000`

For a partition $\lambda$, $\mathrm{pre}_j(\lambda)$ is the multiset of monomials of the
elementary symmetric polynomial $e_j$ evaluated at the parts of $\lambda$. Conjecture 1(ii) of
Ballantine, Beck, and Merca (`arXiv:2408.13346`) states that $o_3(n) \ge d_3(n)$ for all $n \ge 21$,
where $o_j(n)$ and $d_j(n)$ count the elements of $\mathrm{pre}_j(\mathcal{P}(n))$ with only odd
parts and with distinct parts, respectively.

This file formalizes the asymptotic/tail theorem for all $n \ge 100\,000$ (leaving only the finite
range $21 \le n \le 99\,999$, which is verified in exact integer arithmetic by `src/verify_proof.py`).
All auxiliary definitions (`pre`, `oddCount`, `distinctCount`) are reproduced verbatim from
`google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`), with the namespace
flattened from `Arxiv.«2408.13346»` to plain ASCII `Arxiv2408_13346` for Palomar `leanexport`
compatibility.
-/

namespace Arxiv2408_13346

/-- $\mathrm{pre}_j(\lambda)$: the multiset of products of $j$ parts of $\lambda$ chosen at
distinct positions, that is, the monomials of $e_j$ evaluated at the parts of $\lambda$. -/
def pre (j : ℕ) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.powersetCard j).map Multiset.prod

/-- $o_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with only odd parts. -/
noncomputable def oddCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ ∀ x ∈ m, Odd x}.ncard

/-- $d_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with distinct parts. -/
noncomputable def distinctCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ m.Nodup}.ncard

/-- **Conjecture 1 (ii) for all $n \ge 100\,000$.** $o_3(n) \ge d_3(n)$ for all $n \ge 100\,000$. -/
theorem oddCount_three_ge_distinctCount_three_of_ge_100000 {n : ℕ} (hn : 100000 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  sorry

end Arxiv2408_13346
