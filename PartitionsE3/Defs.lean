module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Arxiv.«2408.13346»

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

/-- Number of partitions of `n` into distinct parts. -/
def D (n : ℕ) : ℕ := (Nat.Partition.distincts n).card

/-- Number of partitions of `n` into exactly 3 positive parts. -/
def p3 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n => p.parts.card = 3).card

/-- The 10-element forbidden-tuple base set $S = \{1, 2, 3, 4, 5, 6, 8, 9, 10, 12\}$. -/
def S10 : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12}

/-- A finite set `A` is good if it contains no 4 distinct elements `a, b, c, d` with `a * b = c * d`. -/
def IsGoodSubset (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a * b ≠ c * d

instance (A : Finset ℕ) : Decidable (IsGoodSubset A) := by
  unfold IsGoodSubset
  infer_instance

/-- Distinct-part partitions of `m` using no parts from `S10`. -/
def distAvoidS10 (m : ℕ) : Finset (Nat.Partition m) :=
  (Nat.Partition.distincts m).filter fun p => ∀ x ∈ p.parts, x ∉ S10

/-- $G_S(m)$: number of distinct-part partitions of `m` avoiding `S10`. -/
def G_S (m : ℕ) : ℕ := (distAvoidS10 m).card

/-- Distinct-part partitions of `n` whose intersection with `S10` is good. -/
def distGoodS10 (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter fun p => IsGoodSubset (p.parts.toFinset ∩ S10)

/-- $R_S(n)$: number of distinct-part partitions of `n` whose intersection with `S10` is good. -/
def R_S (n : ℕ) : ℕ := (distGoodS10 n).card

end Arxiv.«2408.13346»
