module

public import PartitionsE3.Lemma1
public import PartitionsE3.Lemma2
public import PartitionsE3.Lemma3
public import PartitionsE3.Lemma4
public import PartitionsE3.FiniteMidCheck

@[expose] public section

namespace Arxiv2408_13346

open Finset Multiset

/-!
# Finite Range $80 \le n < 12\,600$ via Kronecker Product Tree

We verify `D (n - 2) ≥ (n * n / 12 + n) + R_S n` for all `80 ≤ n ≤ 12600` directly inside the
Lean 4 kernel (zero `native_decide`, standard axioms only) by packing generating-function
coefficients into GMP `Nat` integers in base `B = 2 ^ 351`.
-/

/-- Helper: `2 * ∑ a ∈ Finset.Icc 1 k, a = k * (k + 1)`. -/
private lemma two_mul_sum_Icc_one (k : ℕ) : 2 * ∑ a ∈ Finset.Icc 1 k, a = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
    linarith

/-- Sharp upper bound on 3-part partitions: `p3 n ≤ n * n / 12 + n`. -/
lemma p3_le_div12_add (n : ℕ) : p3 n ≤ n * n / 12 + n := by
  unfold p3
  let S := Finset.univ.filter fun p : Nat.Partition n => p.parts.card = 3
  let T := (Finset.Icc 1 (n / 3)).sigma fun a => Finset.Icc a ((n - a) / 2)
  have hinj : S.card ≤ T.card := by
    let toPair : Nat.Partition n → (a : ℕ) × ℕ := fun p =>
      let l := p.parts.sort (· ≤ ·)
      ⟨l.getD 0 0, l.getD 1 0⟩
    refine Finset.card_le_card_of_injOn toPair ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      have hcard : p.parts.card = 3 := (Finset.mem_filter.mp hp).2
      set l := p.parts.sort (· ≤ ·)
      have hlen : l.length = 3 := by simp [l, hcard]
      have hsort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort p.parts (· ≤ ·)
      have hperm : (l : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≤ ·)
      have hl : ∃ a b c, l = [a, b, c] := by
        match l, hlen with
        | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      rcases hl with ⟨a, b, c, hl_eq⟩
      have hab : a ≤ b := by
        rw [hl_eq, List.pairwise_cons] at hsort
        exact hsort.1 b (by simp)
      have hbc : b ≤ c := by
        rw [hl_eq, List.pairwise_cons, List.pairwise_cons] at hsort
        exact hsort.2.1 c (by simp)
      have ha_pos : 1 ≤ a := by
        have : a ∈ p.parts := hperm ▸ (by rw [hl_eq]; simp)
        exact p.parts_pos this
      have hsum : a + b + c = n := by
        have := congrArg Multiset.sum hperm
        rw [hl_eq, p.parts_sum] at this
        simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at this
        omega
      dsimp only [toPair]
      simp only [show p.parts.sort (· ≤ ·) = [a, b, c] from hl_eq, List.getD_cons_zero,
        List.getD_cons_succ, T, Finset.mem_sigma, Finset.mem_Icc]
      omega
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe] at hp1 hp2
      have hcard1 : p1.parts.card = 3 := (Finset.mem_filter.mp hp1).2
      have hcard2 : p2.parts.card = 3 := (Finset.mem_filter.mp hp2).2
      set l1 := p1.parts.sort (· ≤ ·)
      set l2 := p2.parts.sort (· ≤ ·)
      have hlen1 : l1.length = 3 := by simp [l1, hcard1]
      have hlen2 : l2.length = 3 := by simp [l2, hcard2]
      have hperm1 : (l1 : Multiset ℕ) = p1.parts := Multiset.sort_eq p1.parts (· ≤ ·)
      have hperm2 : (l2 : Multiset ℕ) = p2.parts := Multiset.sort_eq p2.parts (· ≤ ·)
      have hl1 : ∃ a b c, l1 = [a, b, c] := by
        match l1, hlen1 with
        | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      have hl2 : ∃ a b c, l2 = [a, b, c] := by
        match l2, hlen2 with
        | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      rcases hl1 with ⟨a1, b1, c1, hl1_eq⟩
      rcases hl2 with ⟨a2, b2, c2, hl2_eq⟩
      dsimp only [toPair] at heq
      simp only [show p1.parts.sort (· ≤ ·) = [a1, b1, c1] from hl1_eq,
        show p2.parts.sort (· ≤ ·) = [a2, b2, c2] from hl2_eq,
        List.getD_cons_zero, List.getD_cons_succ, Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hsum1 : a1 + b1 + c1 = n := by
        have := congrArg Multiset.sum hperm1; rw [hl1_eq, p1.parts_sum] at this
        simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at this; omega
      have hsum2 : a1 + b1 + c2 = n := by
        have := congrArg Multiset.sum hperm2; rw [hl2_eq, p2.parts_sum] at this
        simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at this; omega
      have hc : c1 = c2 := by omega
      subst hc
      exact Nat.Partition.ext (by rw [← hperm1, ← hperm2, hl1_eq, hl2_eq])
  have hTcard : T.card ≤ n * n / 12 + n := by
    rw [Finset.card_sigma]
    simp only [Nat.card_Icc]
    set k := n / 3
    have h2sum : 2 * ∑ a ∈ Finset.Icc 1 k, ((n - a) / 2 + 1 - a) ≤
        ∑ a ∈ Finset.Icc 1 k, (n + 2 - 3 * a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have := (Finset.mem_Icc.mp ha).2
      omega
    have hsum_eval : ∑ a ∈ Finset.Icc 1 k, (n + 2 - 3 * a) + 3 * ∑ a ∈ Finset.Icc 1 k, a =
        k * (n + 2) := by
      have hadd : ∑ a ∈ Finset.Icc 1 k, ((n + 2 - 3 * a) + 3 * a) =
          ∑ a ∈ Finset.Icc 1 k, (n + 2) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have := (Finset.mem_Icc.mp ha).2
        omega
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, smul_eq_mul] at hadd
      exact hadd
    have htri := two_mul_sum_Icc_one k
    have hk_le : 3 * k ≤ n := Nat.mul_div_le n 3
    have h12 : 12 * ∑ a ∈ Finset.Icc 1 k, ((n - a) / 2 + 1 - a) ≤ n * n + 12 * n := by
      -- `4 * ∑ (n + 2 - 3a) = 4k(n + 2) - 6k(k + 1) = k(4n + 2 - 6k)`
      -- `12 * ∑ ≤ 6 * ∑ (n+2-3a) = 3k(2n + 1 - 3k) ≤ n^2 + 12n`!
      have hlin : 2 * ∑ a ∈ Finset.Icc 1 k, (n + 2 - 3 * a) + 3 * (k * (k + 1)) = 2 * (k * (n + 2)) := by
        omega
      -- Use `3 * k * (2 * n - 3 * k) ≤ n * n` (since `(n - 3*k)^2 ≥ 0`)
      have hsq : 3 * k * (2 * n) ≤ n * n + 9 * k * k := by
        nlinarith
      nlinarith
    omega
  exact le_trans hinj hTcard

/-! ### Part 2: Elementary Upper Bound `D 12600 < 2 ^ 350` -/

/-- Number of subsets of `S` with sum `m`. -/
def subsetCount (S : Finset ℕ) (m : ℕ) : ℕ :=
  (S.powerset.filter fun A => A.sum id = m).card

lemma subsetCount_Icc_eq_D {N m : ℕ} (hm : m ≤ N) :
    subsetCount (Finset.Icc 1 N) m = D m := by
  unfold subsetCount D
  refine Finset.card_bij
    (fun A hA =>
      { parts := A.val
        parts_pos := fun {x} hx =>
          (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 (Finset.mem_val.mp hx))).1
        parts_sum := by
          have h := (Finset.mem_filter.mp hA).2
          change (A.val.map id).sum = m at h
          rwa [Multiset.map_id] at h })
    ?_ ?_ ?_
  · intro A _
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact A.nodup
  · intro A _ B _ heq
    exact Finset.val_injective (congrArg Nat.Partition.parts heq)
  · intro p hp
    have hnod : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    refine ⟨p.parts.toFinset, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx => Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hx), ?_⟩, ?_⟩
      · have hle := Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp hx)
        rw [p.parts_sum] at hle; omega
      · have hval : p.parts.toFinset.val = p.parts := Multiset.toFinset_val _ |>.trans (Multiset.dedup_eq_self.mpr hnod)
        change (p.parts.toFinset.val.map id).sum = m
        rw [Multiset.map_id, hval, p.parts_sum]
    · apply Nat.Partition.ext
      exact (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnod)

lemma subsetCount_avoidS10_eq_GS {N m : ℕ} (hm : m ≤ N) :
    subsetCount (Finset.Icc 1 N \ S10) m = G_S m := by
  unfold subsetCount G_S distAvoidS10
  refine Finset.card_bij
    (fun A hA =>
      { parts := A.val
        parts_pos := fun {x} hx =>
          (Finset.mem_Icc.mp (Finset.mem_sdiff.mp
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 (Finset.mem_val.mp hx))).1).1
        parts_sum := by
          have h := (Finset.mem_filter.mp hA).2
          change (A.val.map id).sum = m at h
          rwa [Multiset.map_id] at h })
    ?_ ?_ ?_
  · intro A hA
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨A.nodup, fun x hx => ?_⟩
    exact (Finset.mem_sdiff.mp
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 (Finset.mem_val.mp hx))).2
  · intro A _ B _ heq
    exact Finset.val_injective (congrArg Nat.Partition.parts heq)
  · intro p hp
    rw [Finset.mem_filter, Nat.Partition.distincts, Finset.mem_filter] at hp
    have hnod : p.parts.Nodup := hp.1.2
    have havoid : ∀ x ∈ p.parts, x ∉ S10 := hp.2
    refine ⟨p.parts.toFinset, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hx), ?_⟩,
        havoid x (Multiset.mem_toFinset.mp hx)⟩, ?_⟩
      · have hle := Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp hx)
        rw [p.parts_sum] at hle; omega
      · have hval : p.parts.toFinset.val = p.parts := (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnod)
        change (p.parts.toFinset.val.map id).sum = m
        rw [Multiset.map_id, hval, p.parts_sum]
    · apply Nat.Partition.ext
      exact (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnod)

lemma subsetCount_le_D {S : Finset ℕ} {N m : ℕ} (hS : S ⊆ Finset.Icc 1 N) (hm : m ≤ N) :
    subsetCount S m ≤ D m := by
  rw [← subsetCount_Icc_eq_D hm]
  unfold subsetCount
  refine Finset.card_le_card fun A hA => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  exact ⟨Finset.Subset.trans hA.1 hS, hA.2⟩

/-- Generating-function identity in `ℚ`: `∏ k ∈ S, (1 + x^k) = ∑ A ∈ S.powerset, x^(A.sum id)`. -/
private lemma prod_one_add_pow_eq_sum_powerset (S : Finset ℕ) (x : ℚ) :
    ∏ k ∈ S, (1 + x ^ k) = ∑ A ∈ S.powerset, x ^ (A.sum id) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert,
        Finset.sum_union (Finset.disjoint_left.mpr fun A hA1 hA2 => by
          rw [Finset.mem_image] at hA2
          rcases hA2 with ⟨B, _, rfl⟩
          exact ha (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a B)))]
    have himg : ∑ A ∈ S.powerset.image (insert a), x ^ (A.sum id) =
        x ^ a * ∑ B ∈ S.powerset, x ^ (B.sum id) := by
      rw [Finset.sum_image (fun B1 hB1 B2 hB2 heq => by
        have h1 : a ∉ B1 := fun h => ha (Finset.mem_powerset.mp hB1 h)
        have h2 : a ∉ B2 := fun h => ha (Finset.mem_powerset.mp hB2 h)
        have := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have h1 : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
      rw [Finset.sum_insert h1, id_eq, pow_add]
    rw [himg]; ring

/-- Markov bound in `ℚ`: `(D N : ℚ) * x ^ N ≤ ∏ k ∈ Icc 1 N, (1 + x ^ k)` for `0 ≤ x`. -/
private lemma D_mul_pow_le_prod (N : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    (D N : ℚ) * x ^ N ≤ ∏ k ∈ Finset.Icc 1 N, (1 + x ^ k) := by
  rw [prod_one_add_pow_eq_sum_powerset, ← subsetCount_Icc_eq_D (le_rfl : N ≤ N)]
  unfold subsetCount
  calc (((Finset.Icc 1 N).powerset.filter fun A => A.sum id = N).card : ℚ) * x ^ N
      = ∑ _A ∈ (Finset.Icc 1 N).powerset.filter (fun A => A.sum id = N), x ^ N := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ A ∈ (Finset.Icc 1 N).powerset.filter (fun A => A.sum id = N), x ^ (A.sum id) :=
        Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
    _ ≤ ∑ A ∈ (Finset.Icc 1 N).powerset, x ^ (A.sum id) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => pow_nonneg hx _)

/-- The 20 rational numerator upper bounds `u_j / 1000 ≥ (127/128)^(50*j + 1)`. -/
private def blockUList : List ℕ :=
  [993, 671, 453, 306, 207, 140, 95, 64, 44, 30, 20, 14, 9, 7, 5, 3, 2, 2, 1, 1]

private def blockU (j : Fin 20) : ℕ := blockUList.getD j.val 0

private lemma blockU_spec : ∀ j : Fin 20, 127 ^ (50 * j.val + 1) * 1000 ≤ blockU j * 128 ^ (50 * j.val + 1) := by
  decide +kernel

private lemma tail_x_bound : 127 ^ 1001 * 2500 ≤ 128 ^ 1001 := by decide +kernel

private lemma tail_pow_bound : 2501 ^ 250 * 100 ≤ 111 * 2500 ^ 250 := by decide +kernel

private lemma final_D_bound_nat :
    (∏ j : Fin 20, (1000 + blockU j) ^ 50) * 111 ^ 47 * 128 ^ 12600 <
      2 ^ 350 * 1000 ^ 1000 * 100 ^ 47 * 127 ^ 12600 := by
  have hprod : ∏ j : Fin 20, (1000 + blockU j) ^ 50 =
      blockUList.foldl (fun acc u => acc * (1000 + u) ^ 50) 1 := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
    decide +kernel
  rw [hprod]
  decide +kernel

private lemma prod_nonneg_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_rat {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (prod_nonneg_rat s f fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Elementary upper bound: `D 12600 < 2 ^ 350`. -/
lemma D_12600_lt_pow_350 : D 12600 < 2 ^ 350 := by
  let x : ℚ := 127 / 128
  have hx0 : 0 ≤ x := by norm_num [x]
  have hx1 : x ≤ 1 := by norm_num [x]
  have hmarkov := D_mul_pow_le_prod 12600 hx0
  have hsplit : Finset.Icc 1 12600 = Finset.Icc 1 1000 ∪ Finset.Icc 1001 12600 := by
    ext k; simp [Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 1000) (Finset.Icc 1001 12600) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj] at hmarkov
  have hblocks : Finset.Icc 1 1000 =
      (Finset.univ : Finset (Fin 20)).biUnion fun j => Finset.Icc (50 * j.val + 1) (50 * j.val + 50) := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨⟨(k - 1) / 50, by omega⟩, by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨j, h1, h2⟩
      have := j.isLt; omega
  have hblocks_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 20)))
      (fun j : Fin 20 => Finset.Icc (50 * j.val + 1) (50 * j.val + 50)) := by
    intro j1 _ j2 _ hne
    exact Finset.disjoint_left.mpr fun k h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2
      exact hne (Fin.ext (by omega))
  have hprod_low : ∏ k ∈ Finset.Icc 1 1000, (1 + x ^ k) ≤
      ∏ j : Fin 20, ((1000 + (blockU j : ℚ)) / 1000) ^ 50 := by
    rw [hblocks, Finset.prod_biUnion hblocks_disj]
    refine prod_le_prod_rat _ _ _
      (fun j _ => prod_nonneg_rat _ _ fun k _ => by positivity) fun j _ => ?_
    have hcard_j : (Finset.Icc (50 * j.val + 1) (50 * j.val + 50)).card = 50 := by
      simp [Nat.card_Icc]
    calc ∏ k ∈ Finset.Icc (50 * j.val + 1) (50 * j.val + 50), (1 + x ^ k)
        ≤ ∏ _k ∈ Finset.Icc (50 * j.val + 1) (50 * j.val + 50), ((1000 + (blockU j : ℚ)) / 1000) := by
          refine prod_le_prod_rat _ _ _ (fun k _ => by positivity) fun k hk => ?_
          have hk1 : 50 * j.val + 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hpow_le : x ^ k ≤ x ^ (50 * j.val + 1) := pow_le_pow_of_le_one hx0 hx1 hk1
          have hu : x ^ (50 * j.val + 1) ≤ (blockU j : ℚ) / 1000 := by
            have hnat : (127 ^ (50 * j.val + 1) * 1000 : ℚ) ≤ (blockU j : ℚ) * 128 ^ (50 * j.val + 1) := by
              exact_mod_cast blockU_spec j
            have h128 : (0 : ℚ) < 128 ^ (50 * j.val + 1) := by positivity
            dsimp only [x]
            rw [div_pow, div_le_div_iff₀ h128 (by norm_num : (0 : ℚ) < 1000)]
            linarith
          linarith
      _ = ((1000 + (blockU j : ℚ)) / 1000) ^ 50 := by rw [Finset.prod_const, hcard_j]
  have hprod_high : ∏ k ∈ Finset.Icc 1001 12600, (1 + x ^ k) ≤ ((111 : ℚ) / 100) ^ 47 := by
    have hcard_hi : (Finset.Icc 1001 12600).card = 11600 := by simp [Nat.card_Icc]
    have h1 : ∏ k ∈ Finset.Icc 1001 12600, (1 + x ^ k) ≤ ((2501 : ℚ) / 2500) ^ 11600 := by
      calc ∏ k ∈ Finset.Icc 1001 12600, (1 + x ^ k)
          ≤ ∏ _k ∈ Finset.Icc 1001 12600, ((2501 : ℚ) / 2500) := by
            refine prod_le_prod_rat _ _ _ (fun k _ => by positivity) fun k hk => ?_
            have hk1 : 1001 ≤ k := (Finset.mem_Icc.mp hk).1
            have hpow_le : x ^ k ≤ x ^ 1001 := pow_le_pow_of_le_one hx0 hx1 hk1
            have ht : x ^ 1001 ≤ 1 / 2500 := by
              have hnat : (127 ^ 1001 * 2500 : ℚ) ≤ (128 ^ 1001 : ℚ) := by exact_mod_cast tail_x_bound
              have h128 : (0 : ℚ) < 128 ^ 1001 := by positivity
              dsimp only [x]
              rw [div_pow, div_le_div_iff₀ h128 (by norm_num : (0 : ℚ) < 2500), one_mul]
              exact hnat
            calc 1 + x ^ k ≤ 1 + 1 / 2500 := add_le_add le_rfl (le_trans hpow_le ht)
              _ = 2501 / 2500 := by norm_num
        _ = ((2501 : ℚ) / 2500) ^ 11600 := by rw [Finset.prod_const, hcard_hi]
    have h2 : ((2501 : ℚ) / 2500) ^ 11600 ≤ ((2501 : ℚ) / 2500) ^ (250 * 47) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : ((2501 : ℚ) / 2500) ^ 250 ≤ (111 : ℚ) / 100 := by
      have hnat : (2501 ^ 250 * 100 : ℚ) ≤ 111 * 2500 ^ 250 := by exact_mod_cast tail_pow_bound
      rw [div_pow, div_le_div_iff₀ (by positivity : (0 : ℚ) < 2500 ^ 250) (by norm_num : (0 : ℚ) < 100)]
      linarith
    calc ∏ k ∈ Finset.Icc 1001 12600, (1 + x ^ k)
        ≤ ((2501 : ℚ) / 2500) ^ (250 * 47) := le_trans h1 h2
      _ = (((2501 : ℚ) / 2500) ^ 250) ^ 47 := pow_mul _ _ _
      _ ≤ ((111 : ℚ) / 100) ^ 47 := pow_le_pow_left₀ (by positivity) h3 47
  have hcomb : (D 12600 : ℚ) * ((127 : ℚ) / 128) ^ 12600 ≤
      (∏ j : Fin 20, ((1000 + (blockU j : ℚ)) / 1000) ^ 50) * ((111 : ℚ) / 100) ^ 47 :=
    le_trans hmarkov (mul_le_mul hprod_low hprod_high
      (prod_nonneg_rat _ _ fun _ _ => by positivity)
      (prod_nonneg_rat _ _ fun _ _ => by positivity))
  -- Clear denominators and apply `final_D_bound_nat`
  have hprod_eq : ∏ j : Fin 20, ((1000 + (blockU j : ℚ)) / 1000) ^ 50 =
      ((∏ j : Fin 20, (1000 + blockU j) ^ 50 : ℕ) : ℚ) / (1000 : ℚ) ^ 1000 := by
    have h1 : ∏ j : Fin 20, ((1000 + (blockU j : ℚ)) / 1000) ^ 50 =
        (∏ j : Fin 20, (1000 + (blockU j : ℚ)) ^ 50) / (∏ _j : Fin 20, (1000 : ℚ) ^ 50) := by
      simp_rw [div_pow, Finset.prod_div_distrib]
    rw [h1]
    congr 1
    · push_cast; rfl
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [hprod_eq, div_pow, div_pow] at hcomb
  have hfinal_q : (((∏ j : Fin 20, (1000 + blockU j) ^ 50 : ℕ) : ℚ) * (111 : ℚ) ^ 47 * (128 : ℚ) ^ 12600) <
      ((2 ^ 350 : ℕ) : ℚ) * (1000 : ℚ) ^ 1000 * (100 : ℚ) ^ 47 * (127 : ℚ) ^ 12600 := by
    have h := final_D_bound_nat
    exact_mod_cast h
  have hD_lt_q : (D 12600 : ℚ) < ((2 ^ 350 : ℕ) : ℚ) := by
    have hden : (0 : ℚ) < 1000 ^ 1000 * 100 ^ 47 * 128 ^ 12600 := by positivity
    have h' := mul_le_mul_of_nonneg_right hcomb (le_of_lt hden)
    have hL : (D 12600 : ℚ) * (127 ^ 12600 / 128 ^ 12600) * (1000 ^ 1000 * 100 ^ 47 * 128 ^ 12600) =
        (D 12600 : ℚ) * (1000 ^ 1000 * 100 ^ 47 * 127 ^ 12600) := by
      have h128 : (128 : ℚ) ^ 12600 ≠ 0 := by positivity
      calc (D 12600 : ℚ) * (127 ^ 12600 / 128 ^ 12600) * (1000 ^ 1000 * 100 ^ 47 * 128 ^ 12600)
          = (D 12600 : ℚ) * (1000 ^ 1000 * 100 ^ 47) * (127 ^ 12600 / 128 ^ 12600 * 128 ^ 12600) := by ring
        _ = (D 12600 : ℚ) * (1000 ^ 1000 * 100 ^ 47) * 127 ^ 12600 := by rw [div_mul_cancel₀ _ h128]
        _ = (D 12600 : ℚ) * (1000 ^ 1000 * 100 ^ 47 * 127 ^ 12600) := by ring
    have hR : (((∏ j : Fin 20, (1000 + blockU j) ^ 50 : ℕ) : ℚ) / 1000 ^ 1000) * (111 ^ 47 / 100 ^ 47) *
        (1000 ^ 1000 * 100 ^ 47 * 128 ^ 12600) =
        ((∏ j : Fin 20, (1000 + blockU j) ^ 50 : ℕ) : ℚ) * 111 ^ 47 * 128 ^ 12600 := by
      have h1000 : (1000 : ℚ) ^ 1000 ≠ 0 := by positivity
      have h100 : (100 : ℚ) ^ 47 ≠ 0 := by positivity
      calc (((∏ j : Fin 20, (1000 + blockU j) ^ 50 : ℕ) : ℚ) / 1000 ^ 1000) * (111 ^ 47 / 100 ^ 47) *
            (1000 ^ 1000 * 100 ^ 47 * 128 ^ 12600)
          = (((∏ j : Fin 20, (1000 + blockU j) ^ 50 : ℕ) : ℚ) / 1000 ^ 1000 * 1000 ^ 1000) *
            (111 ^ 47 / 100 ^ 47 * 100 ^ 47) * 128 ^ 12600 := by ring
        _ = ((∏ j : Fin 20, (1000 + blockU j) ^ 50 : ℕ) : ℚ) * 111 ^ 47 * 128 ^ 12600 := by
            rw [div_mul_cancel₀ _ h1000, div_mul_cancel₀ _ h100]
    rw [hL, hR] at h'
    have hlt : (D 12600 : ℚ) * (1000 ^ 1000 * 100 ^ 47 * 127 ^ 12600) <
        ((2 ^ 350 : ℕ) : ℚ) * (1000 ^ 1000 * 100 ^ 47 * 127 ^ 12600) := by linarith
    exact lt_of_mul_lt_mul_right hlt (by positivity)
  exact_mod_cast hD_lt_q

lemma D_lt_pow_350 {m : ℕ} (hm : m ≤ 12600) : D m < 2 ^ 350 :=
  lt_of_le_of_lt (D_mono hm) D_12600_lt_pow_350

/-! ### Part 3: Kronecker Polynomial Encoding & Product Tree Bridge -/

/-- Kronecker encoding of `f(0), ..., f(N)` in base `base`. -/
def encodePoly (base N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ m ∈ Finset.range (N + 1), f m * base ^ m

lemma encodePoly_lt {base N : ℕ} {f : ℕ → ℕ} (_hb : 1 ≤ base) (hf : ∀ m ≤ N, f m < base) :
    encodePoly base N f < base ^ (N + 1) := by
  induction N with
  | zero =>
    unfold encodePoly
    simpa using hf 0 (le_rfl)
  | succ N ih =>
    unfold encodePoly at ih ⊢
    rw [Finset.sum_range_succ]
    have hih := ih (fun m hm => hf m (by omega))
    have hfN := hf (N + 1) (le_rfl)
    calc ∑ m ∈ Finset.range (N + 1), f m * base ^ m + f (N + 1) * base ^ (N + 1)
        < base ^ (N + 1) + f (N + 1) * base ^ (N + 1) := Nat.add_lt_add_right hih _
      _ = (f (N + 1) + 1) * base ^ (N + 1) := by ring
      _ ≤ base * base ^ (N + 1) := Nat.mul_le_mul_right _ hfN
      _ = base ^ (N + 2) := by rw [pow_succ]; ring

lemma encodePoly_mod_pow {base N k : ℕ} {f : ℕ → ℕ} (hb : 1 ≤ base) (hk : k ≤ N)
    (hf : ∀ m ≤ N, f m < base) :
    encodePoly base N f % base ^ (k + 1) = encodePoly base k f := by
  unfold encodePoly
  have hsplit : ∑ m ∈ Finset.range (N + 1), f m * base ^ m =
      ∑ m ∈ Finset.range (k + 1), f m * base ^ m +
      base ^ (k + 1) * ∑ j ∈ Finset.range (N - k), f (k + 1 + j) * base ^ j := by
    have h1 : N + 1 = (k + 1) + (N - k) := by omega
    rw [h1, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [hsplit, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (encodePoly_lt hb (fun m hm => hf m (by omega)))

lemma encodePoly_div_pow {base N k : ℕ} {f : ℕ → ℕ} (hb : 1 ≤ base) (hk : k ≤ N)
    (hf : ∀ m ≤ N, f m < base) :
    encodePoly base N f / base ^ k = encodePoly base (N - k) (fun j => f (k + j)) := by
  unfold encodePoly
  have hsplit : ∑ m ∈ Finset.range (N + 1), f m * base ^ m =
      ∑ m ∈ Finset.range k, f m * base ^ m +
      base ^ k * ∑ j ∈ Finset.range (N - k + 1), f (k + j) * base ^ j := by
    have h1 : N + 1 = k + (N - k + 1) := by omega
    rw [h1, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  have hlow_lt : ∑ m ∈ Finset.range k, f m * base ^ m < base ^ k := by
    cases k with
    | zero => simp
    | succ k' => exact encodePoly_lt hb (fun m hm => hf m (by omega))
  rw [hsplit, Nat.add_mul_div_left _ _ (by positivity : 0 < base ^ k), Nat.div_eq_of_lt hlow_lt, zero_add]

lemma encodePoly_mul_mod {base N : ℕ} {f g : ℕ → ℕ} (hb : 1 ≤ base)
    (hconv : ∀ m ≤ N, (∑ i ∈ Finset.range (m + 1), f i * g (m - i)) < base) :
    (encodePoly base N f * encodePoly base N g) % base ^ (N + 1) =
      encodePoly base N (fun m => ∑ i ∈ Finset.range (m + 1), f i * g (m - i)) := by
  unfold encodePoly
  rw [Finset.sum_mul_sum]
  let P := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hprod_sum : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      f i * base ^ i * (g j * base ^ j) =
      ∑ p ∈ P, f p.1 * base ^ p.1 * (g p.2 * base ^ p.2) :=
    (Finset.sum_product' (Finset.range (N + 1)) (Finset.range (N + 1)) _).symm
  rw [hprod_sum]
  have hsplit := (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 + p.2 ≤ N)
    (fun p => f p.1 * base ^ p.1 * (g p.2 * base ^ p.2))).symm
  rw [hsplit]
  have hhigh_dvd : base ^ (N + 1) ∣ ∑ p ∈ P.filter (fun p => ¬ p.1 + p.2 ≤ N),
      f p.1 * base ^ p.1 * (g p.2 * base ^ p.2) := by
    refine Finset.dvd_sum fun p hp => ?_
    have hgt : N + 1 ≤ p.1 + p.2 := by have := (Finset.mem_filter.mp hp).2; omega
    have hterm : f p.1 * base ^ p.1 * (g p.2 * base ^ p.2) = (f p.1 * g p.2) * base ^ (p.1 + p.2) := by
      rw [pow_add]; ring
    rw [hterm]
    exact dvd_mul_of_dvd_right (pow_dvd_pow base hgt) _
  rcases hhigh_dvd with ⟨Q, hQ⟩
  rw [hQ, Nat.add_mul_mod_self_left]
  have hlow_eq : ∑ p ∈ P.filter (fun p => p.1 + p.2 ≤ N),
      f p.1 * base ^ p.1 * (g p.2 * base ^ p.2) =
      ∑ m ∈ Finset.range (N + 1), (∑ i ∈ Finset.range (m + 1), f i * g (m - i)) * base ^ m := by
    have hbij : P.filter (fun p => p.1 + p.2 ≤ N) =
        (Finset.range (N + 1)).biUnion (fun m => (Finset.range (m + 1)).image (fun i => (i, m - i))) := by
      ext ⟨i, j⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · intro ⟨⟨_, _⟩, hle⟩
        exact ⟨i + j, by omega, i, by omega, by ext <;> dsimp <;> omega⟩
      · rintro ⟨m, hm, i', hi', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        omega
    rw [hbij, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : base ^ i * base ^ (m - i) = base ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      calc f i * base ^ i * (g (m - i) * base ^ (m - i))
          = f i * g (m - i) * (base ^ i * base ^ (m - i)) := by ring
        _ = f i * g (m - i) * base ^ m := by rw [hpow]
    · intro m1 _ m2 _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
        rcases Finset.mem_image.mp hp1 with ⟨i1, hi1, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨i2, hi2, heq⟩
        have h1 : i1 ≤ m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
        have h2 : i2 ≤ m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi2)
        rcases Prod.mk.inj heq with ⟨rfl, hsub⟩
        exact hne (by omega)
  rw [hlow_eq]
  exact Nat.mod_eq_of_lt (encodePoly_lt hb hconv)

/-- Convolution of `subsetCount` over disjoint finite sets. -/
lemma subsetCount_union {S T : Finset ℕ} (hdisj : Disjoint S T) (m : ℕ) :
    subsetCount (S ∪ T) m = ∑ i ∈ Finset.range (m + 1), subsetCount S i * subsetCount T (m - i) := by
  unfold subsetCount
  let LHS := (S ∪ T).powerset.filter fun U => U.sum id = m
  let RHS := (Finset.range (m + 1)).sigma fun i =>
    (S.powerset.filter fun A => A.sum id = i) ×ˢ (T.powerset.filter fun B => B.sum id = m - i)
  have hRHS : RHS.card = ∑ i ∈ Finset.range (m + 1),
      (S.powerset.filter fun A => A.sum id = i).card *
      (T.powerset.filter fun B => B.sum id = m - i).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.card_product _ _
  rw [← hRHS]
  refine Finset.card_bij
    (fun U _ => ⟨(U ∩ S).sum id, (U ∩ S, U ∩ T)⟩)
    ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_filter, Finset.mem_powerset] at hU
    have hUeq : U = (U ∩ S) ∪ (U ∩ T) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hx => by rcases Finset.mem_union.mp (hU.1 hx) with hS | hT
                          · exact Or.inl ⟨hx, hS⟩
                          · exact Or.inr ⟨hx, hT⟩,
             fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
    have hdisjU : Disjoint (U ∩ S) (U ∩ T) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hsumU : (U ∩ S).sum id + (U ∩ T).sum id = m := by
      rw [← Finset.sum_union hdisjU, ← hUeq, hU.2]
    rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_powerset, Finset.mem_powerset]
    dsimp only
    exact ⟨by omega, ⟨Finset.inter_subset_right, rfl⟩, ⟨Finset.inter_subset_right, by omega⟩⟩
  · intro U1 hU1 U2 hU2 heq
    rw [Finset.mem_filter, Finset.mem_powerset] at hU1 hU2
    have hpair : (U1 ∩ S, U1 ∩ T) = (U2 ∩ S, U2 ∩ T) := eq_of_heq (Sigma.mk.inj heq).2
    rcases Prod.mk.inj hpair with ⟨hS_eq, hT_eq⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hU1.1 hx) with hS | hT
      · have : x ∈ U2 ∩ S := hS_eq ▸ Finset.mem_inter.mpr ⟨hx, hS⟩
        exact (Finset.mem_inter.mp this).1
      · have : x ∈ U2 ∩ T := hT_eq ▸ Finset.mem_inter.mpr ⟨hx, hT⟩
        exact (Finset.mem_inter.mp this).1
    · intro hx
      rcases Finset.mem_union.mp (hU2.1 hx) with hS | hT
      · have : x ∈ U1 ∩ S := hS_eq.symm ▸ Finset.mem_inter.mpr ⟨hx, hS⟩
        exact (Finset.mem_inter.mp this).1
      · have : x ∈ U1 ∩ T := hT_eq.symm ▸ Finset.mem_inter.mpr ⟨hx, hT⟩
        exact (Finset.mem_inter.mp this).1
  · intro ⟨i, ⟨A, B⟩⟩ hAB
    rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_powerset, Finset.mem_powerset] at hAB
    rcases hAB with ⟨hi, ⟨hAS, hAsum⟩, ⟨hBT, hBsum⟩⟩
    have hdisjAB : Disjoint A B :=
      Finset.disjoint_left.mpr fun x hA hB => Finset.disjoint_left.mp hdisj (hAS hA) (hBT hB)
    have hAS_eq : (A ∪ B) ∩ S = A := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxS⟩ => h.elim id fun hxB => absurd hxS (Finset.disjoint_right.mp hdisj (hBT hxB)),
             fun hxA => ⟨Or.inl hxA, hAS hxA⟩⟩
    have hBT_eq : (A ∪ B) ∩ T = B := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxT⟩ => h.elim (fun hxA => absurd hxT (Finset.disjoint_left.mp hdisj (hAS hxA))) id,
             fun hxB => ⟨Or.inr hxB, hBT hxB⟩⟩
    refine ⟨A ∪ B, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powerset, Finset.sum_union hdisjAB]
      dsimp only at hi hAsum hBsum
      refine ⟨Finset.union_subset_union hAS hBT, ?_⟩
      change A.sum id + B.sum id = m
      rw [hAsum, hBsum]; omega
    · simp only [hAS_eq, hBT_eq, hAsum]

lemma subsetCount_singleton (k m : ℕ) (hk : 1 ≤ k) :
    subsetCount {k} m = (if m = 0 then 1 else 0) + (if m = k then 1 else 0) := by
  unfold subsetCount
  have hpow : ({k} : Finset ℕ).powerset = {∅, {k}} := by
    ext A; simp [Finset.mem_powerset, Finset.subset_singleton_iff]
  rw [hpow]
  have hne : (∅ : Finset ℕ) ≠ {k} := (Finset.singleton_ne_empty k).symm
  by_cases h0 : m = 0
  · subst h0
    have : ({∅, {k}} : Finset (Finset ℕ)).filter (fun A => A.sum id = 0) = {∅} := by
      ext A; simp [Finset.mem_filter]; constructor
      · rintro ⟨rfl | rfl, hsum⟩
        · rfl
        · simp at hsum; omega
      · rintro rfl; simp
    rw [this]; simp [show 0 ≠ k by omega]
  · by_cases hk' : m = k
    · subst hk'
      have : ({∅, {m}} : Finset (Finset ℕ)).filter (fun A => A.sum id = m) = {{m}} := by
        ext A; simp [Finset.mem_filter]; constructor
        · rintro ⟨rfl | rfl, hsum⟩
          · simp at hsum; omega
          · rfl
        · rintro rfl; simp
      rw [this]; simp [h0]
    · have : ({∅, {k}} : Finset (Finset ℕ)).filter (fun A => A.sum id = m) = ∅ := by
        ext A; simp [Finset.mem_filter]; rintro (rfl | rfl) hsum
        · simp at hsum; exact h0 hsum.symm
        · simp at hsum; exact hk' hsum.symm
      rw [this]; simp [h0, hk']

lemma encodePoly_singleton {base N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    encodePoly base N (subsetCount {k}) = 1 + base ^ k := by
  unfold encodePoly
  have h1 : ∀ m, subsetCount {k} m * base ^ m =
      (if m = 0 then base ^ m else 0) + (if m = k then base ^ m else 0) := by
    intro m; rw [subsetCount_singleton k m hk1]; split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  simp [show 0 < N + 1 by omega, show k < N + 1 by omega]

/-! ### Part 4: Correctness of Kronecker Product Tree & Range Checker -/

lemma prodTreeFast_eq_encodePoly {base N lo hi : ℕ} (hb : 1 ≤ base) (hlo1 : 1 ≤ lo)
    (hlo_hi : lo ≤ hi) (hhiN : hi ≤ N)
    (hbound : ∀ S ⊆ Finset.Icc 1 N, ∀ m ≤ N, subsetCount S m < base) :
    prodTreeFast base (base ^ (N + 1)) N lo hi = encodePoly base N (subsetCount (Finset.Icc lo hi)) := by
  -- Strong induction on `hi - lo`
  induction hdiff : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h d ih =>
    rw [prodTreeFast]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      set mid := (lo + hi) / 2
      have hih1 := ih (mid - lo) (by omega) hlo1 (by omega : lo ≤ mid) (by omega : mid ≤ N) rfl
      have hih2 := ih (hi - (mid + 1)) (by omega) (by omega : 1 ≤ mid + 1) (by omega : mid + 1 ≤ hi) hhiN rfl
      rw [hih1, hih2]
      have hunion : Finset.Icc lo hi = Finset.Icc lo mid ∪ Finset.Icc (mid + 1) hi := by
        ext x; simp [Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc lo mid) (Finset.Icc (mid + 1) hi) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp [Finset.mem_Icc] at h1 h2; omega
      have hconv_eq : ∀ m, (∑ i ∈ Finset.range (m + 1),
            subsetCount (Finset.Icc lo mid) i * subsetCount (Finset.Icc (mid + 1) hi) (m - i)) =
            subsetCount (Finset.Icc lo hi) m := by
        intro m; rw [hunion, subsetCount_union hdisj]
      have hsub : Finset.Icc lo hi ⊆ Finset.Icc 1 N := by
        intro x hx; simp [Finset.mem_Icc] at hx ⊢; omega
      have hconv_lt : ∀ m ≤ N, (∑ i ∈ Finset.range (m + 1),
            subsetCount (Finset.Icc lo mid) i * subsetCount (Finset.Icc (mid + 1) hi) (m - i)) < base := by
        intro m hm; rw [hconv_eq m]; exact hbound _ hsub m hm
      have hmul_mod := encodePoly_mul_mod hb hconv_lt
      simp_rw [hconv_eq] at hmul_mod
      split_ifs with hdeg
      · exact hmul_mod
      · -- When `(lo + hi) * (hi - lo + 1) / 2 ≤ N`, the product is already `< base ^ (N + 1)`!
        have hsum_Icc : (Finset.Icc lo hi).sum id = (lo + hi) * (hi - lo + 1) / 2 := by
          have h1 : 2 * ∑ x ∈ Finset.Icc 1 hi, x = hi * (hi + 1) := two_mul_sum_Icc_one hi
          have h2 : 2 * ∑ x ∈ Finset.Icc 1 (lo - 1), x = (lo - 1) * lo := by
            have := two_mul_sum_Icc_one (lo - 1)
            rwa [Nat.sub_add_cancel hlo1] at this
          have hsd : Finset.Icc lo hi = Finset.Icc 1 hi \ Finset.Icc 1 (lo - 1) := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_Icc]; omega
          have hsub' : Finset.Icc 1 (lo - 1) ⊆ Finset.Icc 1 hi := by
            intro x hx; simp [Finset.mem_Icc] at hx ⊢; omega
          have hadd := Finset.sum_sdiff (f := fun x : ℕ => x) hsub'
          change ∑ x ∈ Finset.Icc lo hi, x = _
          rw [hsd]
          have h2eq : 2 * ∑ x ∈ Finset.Icc 1 hi \ Finset.Icc 1 (lo - 1), x = (lo + hi) * (hi - lo + 1) := by
            have h1' : hi * (hi + 1) = (lo - 1) * lo + (lo + hi) * (hi - lo + 1) := by
              zify [hlo1, hlo_hi]; ring
            omega
          omega
        have hzero : ∀ S ⊆ Finset.Icc lo hi, ∀ m, S.sum id < m → subsetCount S m = 0 := by
          intro S _ m hm
          unfold subsetCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro A hA heq
          have hle : A.sum id ≤ S.sum id := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA)
          omega
        have hS1_sum : (Finset.Icc lo mid).sum id + (Finset.Icc (mid + 1) hi).sum id ≤ N := by
          rw [← Finset.sum_union hdisj, ← hunion, hsum_Icc]; omega
        -- Therefore `encodePoly base N (subsetCount (Icc lo mid)) * encodePoly base N (subsetCount (Icc (mid+1) hi)) < base^(N+1)`!
        have hprod_lt : encodePoly base N (subsetCount (Finset.Icc lo mid)) *
            encodePoly base N (subsetCount (Finset.Icc (mid + 1) hi)) < base ^ (N + 1) := by
          set d1 := (Finset.Icc lo mid).sum id
          set d2 := (Finset.Icc (mid + 1) hi).sum id
          have heq1 : encodePoly base N (subsetCount (Finset.Icc lo mid)) =
              encodePoly base d1 (subsetCount (Finset.Icc lo mid)) := by
            unfold encodePoly
            have hsub1 : Finset.range (d1 + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
            symm
            refine Finset.sum_subset hsub1 fun m hm1 hm2 => ?_
            rw [Finset.mem_range] at hm1 hm2
            rw [hzero _ (by intro x hx; simp [Finset.mem_Icc] at hx ⊢; omega) m (by omega), zero_mul]
          have heq2 : encodePoly base N (subsetCount (Finset.Icc (mid + 1) hi)) =
              encodePoly base d2 (subsetCount (Finset.Icc (mid + 1) hi)) := by
            unfold encodePoly
            have hsub2 : Finset.range (d2 + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
            symm
            refine Finset.sum_subset hsub2 fun m hm1 hm2 => ?_
            rw [Finset.mem_range] at hm1 hm2
            rw [hzero _ (by intro x hx; simp [Finset.mem_Icc] at hx ⊢; omega) m (by omega), zero_mul]
          -- Every pair `(i, j)` with nonzero term has `i ≤ d1` and `j ≤ d2`, so `i + j ≤ d1 + d2 ≤ N`!
          have hno_high : ∀ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ¬ p.1 + p.2 ≤ N →
              subsetCount (Finset.Icc lo mid) p.1 * base ^ p.1 *
                (subsetCount (Finset.Icc (mid + 1) hi) p.2 * base ^ p.2) = 0 := by
            intro p _ hgt
            by_cases h1 : d1 < p.1
            · rw [hzero _ (by intro x hx; simp [Finset.mem_Icc] at hx ⊢; omega) p.1 h1]; simp
            · have h2 : d2 < p.2 := by omega
              rw [hzero _ (by intro x hx; simp [Finset.mem_Icc] at hx ⊢; omega) p.2 h2]; simp
          have hprod_eq : encodePoly base N (subsetCount (Finset.Icc lo mid)) *
              encodePoly base N (subsetCount (Finset.Icc (mid + 1) hi)) =
              encodePoly base N (subsetCount (Finset.Icc lo hi)) := by
            have h1 := hmul_mod
            -- Show the high part of the product is 0, so `p = p % modMask`
            have hsum_high : ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => ¬ p.1 + p.2 ≤ N),
                subsetCount (Finset.Icc lo mid) p.1 * base ^ p.1 *
                  (subsetCount (Finset.Icc (mid + 1) hi) p.2 * base ^ p.2) = 0 :=
              Finset.sum_eq_zero fun p hp => hno_high p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
            -- Compare `prod` directly with `encodePoly base N (subsetCount (Icc lo hi))`
            unfold encodePoly at h1 ⊢
            rw [Finset.sum_mul_sum]
            rw [← Finset.sum_product' (Finset.range (N + 1)) (Finset.range (N + 1))
                (fun i j => subsetCount (Finset.Icc lo mid) i * base ^ i *
                  (subsetCount (Finset.Icc (mid + 1) hi) j * base ^ j))]
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
                (fun p => p.1 + p.2 ≤ N), hsum_high, add_zero]
            have hlt_mod : (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 ≤ N),
                subsetCount (Finset.Icc lo mid) p.1 * base ^ p.1 *
                  (subsetCount (Finset.Icc (mid + 1) hi) p.2 * base ^ p.2)) =
                ∑ m ∈ Finset.range (N + 1), subsetCount (Finset.Icc lo hi) m * base ^ m := by
              -- Use `encodePoly_lt` via biUnion!
              have hbij : (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 ≤ N) =
                  (Finset.range (N + 1)).biUnion (fun m => (Finset.range (m + 1)).image (fun i => (i, m - i))) := by
                ext ⟨i, j⟩
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
                  Finset.mem_image]
                constructor
                · intro ⟨⟨_, _⟩, hle⟩; exact ⟨i + j, by omega, i, by omega, by ext <;> dsimp <;> omega⟩
                · rintro ⟨m, hm, i', hi', heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
              rw [hbij, Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1), ← hconv_eq m, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i hi_mem => ?_
                have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
                have hpow : base ^ i * base ^ (m - i) = base ^ m := by rw [← pow_add, Nat.add_sub_of_le hle]
                calc subsetCount (Finset.Icc lo mid) i * base ^ i *
                      (subsetCount (Finset.Icc (mid + 1) hi) (m - i) * base ^ (m - i))
                    = subsetCount (Finset.Icc lo mid) i * subsetCount (Finset.Icc (mid + 1) hi) (m - i) *
                        (base ^ i * base ^ (m - i)) := by ring
                  _ = subsetCount (Finset.Icc lo mid) i * subsetCount (Finset.Icc (mid + 1) hi) (m - i) *
                        base ^ m := by rw [hpow]
              · intro m1 _ m2 _ hne
                exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
                  rcases Finset.mem_image.mp hp1 with ⟨i1, hi1, rfl⟩
                  rcases Finset.mem_image.mp hp2 with ⟨i2, hi2, heq⟩
                  have h1 : i1 ≤ m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
                  have h2 : i2 ≤ m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi2)
                  rcases Prod.mk.inj heq with ⟨rfl, hsub⟩
                  exact hne (by omega)
            exact hlt_mod
          rw [hprod_eq]
          exact encodePoly_lt hb (fun m hm => hbound _ hsub m hm)
        rw [← Nat.mod_eq_of_lt hprod_lt]
        exact hmul_mod
    · simp only [hlt, ↓reduceDIte]
      have hlo_eq : lo = hi := by omega
      subst hlo_eq
      rw [Finset.Icc_self, encodePoly_singleton hlo1 hhiN]

lemma pHigh_eq_encodePoly {base N : ℕ} (hb : 2 ≤ base) (hN : 2 ≤ N) :
    1 + (base ^ (N + 1) - base ^ (N / 2 + 1)) / (base - 1) =
      encodePoly base N (subsetCount (Finset.Icc (N / 2 + 1) N)) := by
  set half := N / 2
  have hgeom : (base - 1) * ∑ k ∈ Finset.Icc (half + 1) N, base ^ k =
      base ^ (N + 1) - base ^ (half + 1) := by
    have hsum : ∀ a b, a ≤ b → (base - 1) * ∑ k ∈ Finset.Icc a b, base ^ k = base ^ (b + 1) - base ^ a := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton, pow_succ]
        have h1 : base ^ a ≤ base ^ a * base := Nat.le_mul_of_pos_right _ (by omega)
        zify [show 1 ≤ base by omega, h1]; ring
      | succ b hab ih =>
        have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
          ext x; simp [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), mul_add, ih]
        have hle1 : base ^ a ≤ base ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hle2 : base ^ (b + 1) ≤ base ^ (b + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpow : (base : ℤ) ^ (b + 1 + 1) = (base : ℤ) ^ (b + 1) * base := pow_succ _ _
        zify [show 1 ≤ base by omega, hle1, hle2, le_trans hle1 hle2]
        rw [hpow]; ring
    exact hsum (half + 1) N (by omega)
  have hdiv : (base ^ (N + 1) - base ^ (half + 1)) / (base - 1) =
      ∑ k ∈ Finset.Icc (half + 1) N, base ^ k := by
    rw [← hgeom, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv]
  -- Evaluate `subsetCount (Icc (half + 1) N) m` for all `m ≤ N`
  have hsc : ∀ m ≤ N, subsetCount (Finset.Icc (half + 1) N) m =
      if m = 0 ∨ (half + 1 ≤ m ∧ m ≤ N) then 1 else 0 := by
    intro m hm
    unfold subsetCount
    by_cases h0 : m = 0
    · subst h0
      have : ((Finset.Icc (half + 1) N).powerset.filter fun A => A.sum id = 0) = {∅} := by
        ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · intro ⟨hsub, hsum⟩
          by_contra hne
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hx_ge : half + 1 ≤ x := (Finset.mem_Icc.mp (hsub hx)).1
          have hle : x ≤ A.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
          omega
        · rintro rfl; simp
      rw [this]; simp
    · by_cases hhi : half + 1 ≤ m ∧ m ≤ N
      · have : ((Finset.Icc (half + 1) N).powerset.filter fun A => A.sum id = m) = {{m}} := by
          ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          constructor
          · intro ⟨hsub, hsum⟩
            have hcard_le1 : A.card ≤ 1 := by
              by_contra hgt
              have hge2 : 2 ≤ A.card := by omega
              have hsum_ge : 2 * (half + 1) ≤ A.sum id := by
                calc 2 * (half + 1) ≤ A.card * (half + 1) := Nat.mul_le_mul_right _ hge2
                  _ = ∑ _x ∈ A, (half + 1) := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ A.sum id := Finset.sum_le_sum fun x hx => (Finset.mem_Icc.mp (hsub hx)).1
              omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with hc0 | hc1
            · rw [Finset.card_eq_zero.mp hc0] at hsum; simp at hsum; omega
            · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
              simp at hsum; subst hsum; rfl
          · rintro rfl
            exact ⟨fun x hx => by simp at hx; subst hx; exact Finset.mem_Icc.mpr hhi, by simp⟩
        rw [this]; simp [h0, hhi]
      · have : ((Finset.Icc (half + 1) N).powerset.filter fun A => A.sum id = m) = ∅ := by
          ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
          intro hsub hsum
          have hne : A.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hsum; simp at hsum; exact h0 hsum.symm
          obtain ⟨x, hx⟩ := hne
          have hx_ge : half + 1 ≤ x := (Finset.mem_Icc.mp (hsub hx)).1
          have hle : x ≤ A.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
          omega
        rw [this]; simp [h0]; omega
  unfold encodePoly
  have hrew : ∑ m ∈ Finset.range (N + 1), subsetCount (Finset.Icc (half + 1) N) m * base ^ m =
      ∑ m ∈ Finset.range (N + 1), (if m = 0 then base ^ m else 0) +
      ∑ m ∈ Finset.range (N + 1), (if half + 1 ≤ m ∧ m ≤ N then base ^ m else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hsc m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    by_cases h0 : m = 0
    · subst h0; simp
    · by_cases hhi : half + 1 ≤ m ∧ m ≤ N
      · simp [h0, hhi]
      · simp [h0]
  rw [hrew]
  have h1 : ∑ m ∈ Finset.range (N + 1), (if m = 0 then base ^ m else 0) = 1 := by
    rw [Finset.sum_ite_eq']; simp
  have h2 : ∑ m ∈ Finset.range (N + 1), (if half + 1 ≤ m ∧ m ≤ N then base ^ m else 0) =
      ∑ k ∈ Finset.Icc (half + 1) N, base ^ k := by
    rw [← Finset.sum_filter]
    congr 1; ext m; simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  rw [h1, h2]

lemma goodS10Table_spec :
    ∀ d < 61, goodS10Table.getD d 0 = s10GoodCnt d := by
  decide +kernel

private lemma foldr_horner_eq (l : List ℕ) (base : ℕ) :
    l.foldr (fun c acc => c + acc * base) 0 =
      ∑ d ∈ Finset.range l.length, l.getD d 0 * base ^ d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.length_cons, ih, Finset.sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [Finset.sum_mul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pow_succ]; ring

lemma polyGoodS10_eq_encodePoly {base N : ℕ} (hN : 60 ≤ N) :
    polyGoodS10 base = encodePoly base N s10GoodCnt := by
  unfold polyGoodS10 encodePoly
  rw [foldr_horner_eq]
  have hlen : goodS10Table.length = 49 := by decide
  rw [hlen]
  have hsub : Finset.range 49 ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [goodS10Table_spec d (by have := Finset.mem_range.mp hd; omega)]
  · intro d hd1 hd2
    rw [Finset.mem_range] at hd1 hd2
    have h0 : s10GoodCnt d = 0 := by
      by_cases h61 : d < 61
      · rw [← goodS10Table_spec d h61]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      · unfold s10GoodCnt
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hB ⟨_, hsum⟩
        have hle := sum_le_60_of_subset_S10 (Finset.mem_powerset.mp hB)
        omega
    rw [h0, zero_mul]

/-! ### Part 4: Closed-Form Quadratic, Bitwise Check, and Newton-Band Soundness -/

private lemma geom_sum_mul_sub_one (B n : ℕ) (hB : 1 ≤ B) :
    (∑ i ∈ Finset.range (n + 1), B ^ i) * (B - 1) = B ^ (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ B ^ (n + 1) := Nat.one_le_pow _ _ hB
    have h2 : B ^ (n + 1) * (B - 1) = B ^ (n + 2) - B ^ (n + 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    rw [h2]
    have hle : B ^ (n + 1) ≤ B ^ (n + 2) := Nat.pow_le_pow_right hB (by omega)
    rw [show n + 1 + 1 = n + 2 from rfl]
    omega

private lemma geom_sum_Icc_mul_sub_one (B lo hi : ℕ) (hB : 1 ≤ B) (hle : lo ≤ hi) :
    (∑ i ∈ Finset.Icc lo hi, B ^ i) * (B - 1) = B ^ (hi + 1) - B ^ lo := by
  have hsplit : Finset.range (hi + 1) = Finset.range lo ∪ Finset.Icc lo hi := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range lo) (Finset.Icc lo hi) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have htot := geom_sum_mul_sub_one B hi hB
  rw [hsplit, Finset.sum_union hdisj, add_mul] at htot
  cases lo with
  | zero => simpa using htot
  | succ lo' =>
    have hlow := geom_sum_mul_sub_one B lo' hB
    rw [hlow] at htot
    have h1 : 1 ≤ B ^ (lo' + 1) := Nat.one_le_pow _ _ hB
    have h2 : B ^ (lo' + 1) ≤ B ^ (hi + 1) := Nat.pow_le_pow_right hB (by omega)
    omega

private lemma polyQuadClosed_eq_encodePoly {base N : ℕ} (hb : 2 ≤ base) :
    polyQuadClosed base N = encodePoly base N (fun n => n * n + 12 * n) := by
  have hb1 : 1 ≤ base := by omega
  have hbm1 : 0 < base - 1 := by omega
  let S0 := encodePoly base N (fun _ => 1)
  let S1 := encodePoly base N (fun n => n)
  let S2 := encodePoly base N (fun n => n * n)
  have hS0_mul : S0 * (base - 1) = base ^ (N + 1) - 1 := by
    simpa [S0, encodePoly] using geom_sum_mul_sub_one base N hb1
  have hS0_eq : (base ^ (N + 1) - 1) / (base - 1) = S0 := by
    rw [← hS0_mul, Nat.mul_div_cancel _ hbm1]
  have hS1_mul : ∀ k, encodePoly base k (fun n => n) * (base - 1) + encodePoly base k (fun _ => 1) =
      k * base ^ (k + 1) + 1 := by
    intro k
    induction k with
    | zero => simp [encodePoly]
    | succ k ih =>
      unfold encodePoly at ih ⊢
      rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1), add_mul]
      dsimp only at ih ⊢
      have hterm : (k + 1) * base ^ (k + 1) * (base - 1) =
          (k + 1) * base ^ (k + 2) - (k + 1) * base ^ (k + 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]; congr 1; rw [pow_succ]; ring
      have hle1 : (k + 1) * base ^ (k + 1) ≤ (k + 1) * base ^ (k + 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb1 (by omega))
      have h1 : 1 * base ^ (k + 1) = base ^ (k + 1) := one_mul _
      have h2 : k * base ^ (k + 1) + base ^ (k + 1) = (k + 1) * base ^ (k + 1) := by ring
      rw [show k + 1 + 1 = k + 2 from rfl]
      omega
  have hS1_eq : (N * base ^ (N + 1) + 1 - S0) / (base - 1) = S1 := by
    have h1 : S1 * (base - 1) + S0 = N * base ^ (N + 1) + 1 := hS1_mul N
    have hsub : N * base ^ (N + 1) + 1 - S0 = S1 * (base - 1) := by omega
    rw [hsub, Nat.mul_div_cancel _ hbm1]
  have hS2_mul : ∀ k, encodePoly base k (fun n => n * n) * (base - 1) +
      2 * encodePoly base k (fun n => n) + 1 =
      k * k * base ^ (k + 1) + encodePoly base k (fun _ => 1) := by
    intro k
    induction k with
    | zero => simp [encodePoly]
    | succ k ih =>
      unfold encodePoly at ih ⊢
      rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1),
          Finset.sum_range_succ (n := k + 1), add_mul, mul_add]
      dsimp only at ih ⊢
      have hterm : (k + 1) * (k + 1) * base ^ (k + 1) * (base - 1) =
          (k + 1) * (k + 1) * base ^ (k + 2) - (k + 1) * (k + 1) * base ^ (k + 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]; congr 1; rw [pow_succ]; ring
      have hle1 : (k + 1) * (k + 1) * base ^ (k + 1) ≤ (k + 1) * (k + 1) * base ^ (k + 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb1 (by omega))
      have hident2 : k * k * base ^ (k + 1) + 2 * ((k + 1) * base ^ (k + 1)) =
          (k + 1) * (k + 1) * base ^ (k + 1) + 1 * base ^ (k + 1) := by ring
      rw [show k + 1 + 1 = k + 2 from rfl]
      omega
  have hS2_eq : (N * N * base ^ (N + 1) + S0 - 1 - 2 * S1) / (base - 1) = S2 := by
    have h2 : S2 * (base - 1) + 2 * S1 + 1 = N * N * base ^ (N + 1) + S0 := hS2_mul N
    have hsub : N * N * base ^ (N + 1) + S0 - 1 - 2 * S1 = S2 * (base - 1) := by omega
    rw [hsub, Nat.mul_div_cancel _ hbm1]
  unfold polyQuadClosed
  dsimp only
  rw [hS0_eq, hS1_eq, hS2_eq]
  unfold S2 S1 encodePoly
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => by ring

private lemma encodePoly_testBit_top {b M : ℕ} (hb : 2 ≤ b) {h : ℕ → ℕ}
    (hh : ∀ i ≤ M, h i < 2 ^ b) {i : ℕ} (hi : i ≤ M) :
    (encodePoly (2 ^ b) M h).testBit (b * i + (b - 1)) = decide (2 ^ (b - 1) ≤ h i) := by
  have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hcoeff : (encodePoly (2 ^ b) M h / (2 ^ b) ^ i) % (2 ^ b) = h i := by
    rw [encodePoly_div_pow hb1 hi hh]
    have hmod := encodePoly_mod_pow (base := 2 ^ b) (N := M - i) (k := 0)
      (f := fun j => h (i + j)) hb1 (Nat.zero_le _) (fun m hm => hh (i + m) (by omega))
    simpa [encodePoly, pow_one] using hmod
  have hpow_mul : (2 ^ b) ^ i = 2 ^ (b * i) := (pow_mul 2 b i).symm
  rw [hpow_mul] at hcoeff
  have htb : (encodePoly (2 ^ b) M h).testBit (b * i + (b - 1)) = (h i).testBit (b - 1) := by
    rw [← hcoeff]
    simp only [Nat.testBit_mod_two_pow, show b - 1 < b by omega, decide_true, Bool.true_and,
      Nat.testBit_div_two_pow, add_comm]
  rw [htb, Nat.testBit_eq_decide_div_mod_eq]
  have hhi_lt : h i < 2 ^ (b - 1) * 2 := by
    have : 2 ^ (b - 1) * 2 = 2 ^ b := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [this]; exact hh i hi
  have hdiv_lt : h i / 2 ^ (b - 1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
  have hpos : 0 < 2 ^ (b - 1) := Nat.two_pow_pos _
  by_cases hle : 2 ^ (b - 1) ≤ h i
  · have hge1 : 1 ≤ h i / 2 ^ (b - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have heq1 : h i / 2 ^ (b - 1) = 1 := by omega
    simp [hle, heq1]
  · have heq0 : h i / 2 ^ (b - 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hle, heq0]

/-- Single-operation bitwise range checker soundness:
`((A + mask - C) &&& mask) == mask` implies `g i ≤ f i` for all `i ≤ M`. -/
private lemma bitwise_ge_of_and_eq {b M : ℕ} (hb : 2 ≤ b) {f g : ℕ → ℕ}
    (hf : ∀ i ≤ M, f i < 2 ^ (b - 1)) (hg : ∀ i ≤ M, g i < 2 ^ (b - 1))
    (hchk : (((encodePoly (2 ^ b) M f +
        2 ^ (b - 1) * (((2 ^ b) ^ (M + 1) - 1) / (2 ^ b - 1)) -
        encodePoly (2 ^ b) M g) &&&
        (2 ^ (b - 1) * (((2 ^ b) ^ (M + 1) - 1) / (2 ^ b - 1)))) ==
        (2 ^ (b - 1) * (((2 ^ b) ^ (M + 1) - 1) / (2 ^ b - 1)))) = true) :
    ∀ i ≤ M, g i ≤ f i := by
  set base := 2 ^ b
  set halfB := 2 ^ (b - 1)
  have hb1 : 1 ≤ base := Nat.one_le_two_pow
  have hbm1 : 0 < base - 1 := by
    have : 2 ^ 2 ≤ base := Nat.pow_le_pow_right (by omega) hb; omega
  have h2half : 2 * halfB = base := by
    dsimp only [base, halfB]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hmask_eq : halfB * ((base ^ (M + 1) - 1) / (base - 1)) =
      encodePoly base M (fun _ => halfB) := by
    have hgeom : (base ^ (M + 1) - 1) / (base - 1) = ∑ i ∈ Finset.range (M + 1), base ^ i := by
      rw [← geom_sum_mul_sub_one base M hb1, Nat.mul_div_cancel _ hbm1]
    rw [hgeom, Finset.mul_sum]; rfl
  rw [hmask_eq] at hchk
  let hdiff : ℕ → ℕ := fun i => halfB + f i - g i
  have hdiff_lt : ∀ i ≤ M, hdiff i < base := fun i hi => by
    have := hf i hi; have := hg i hi; dsimp only [hdiff]; omega
  have hsub_eq : encodePoly base M f + encodePoly base M (fun _ => halfB) - encodePoly base M g =
      encodePoly base M hdiff := by
    apply Nat.sub_eq_of_eq_add
    unfold encodePoly
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hgi := hg i hiM
    dsimp only [hdiff]
    have : (halfB + f i - g i) + g i = f i + halfB := by omega
    calc f i * base ^ i + halfB * base ^ i = (f i + halfB) * base ^ i := by ring
      _ = ((halfB + f i - g i) + g i) * base ^ i := by rw [← this]
      _ = (halfB + f i - g i) * base ^ i + g i * base ^ i := by ring
  rw [hsub_eq, beq_iff_eq] at hchk
  intro i hi
  have htb := congrArg (fun x => x.testBit (b * i + (b - 1))) hchk
  have hhalf_lt : ∀ j ≤ M, halfB < 2 ^ b := fun _ _ =>
    Nat.pow_lt_pow_right (by omega) (by omega)
  rw [Nat.testBit_and,
      encodePoly_testBit_top hb hdiff_lt hi,
      encodePoly_testBit_top hb hhalf_lt hi] at htb
  simp only [halfB, le_refl, decide_true, Bool.and_true, decide_eq_true_eq] at htb
  dsimp only [hdiff] at htb
  have := hg i hi
  omega

/-- Number of `k`-element subsets of `S` with sum `m`. -/
private def subsetCardCount (S : Finset ℕ) (k m : ℕ) : ℕ :=
  ((S.powersetCard k).filter fun A => A.sum id = m).card

/-- Power-sum coefficient: number of `x ∈ S` with `j * x = m`. -/
private def powerSumCount (S : Finset ℕ) (j m : ℕ) : ℕ :=
  (S.filter fun x => j * x = m).card

private lemma geomSum_pow_mod_eq_encodePoly {base N j lo hi : ℕ}
    (hb : 2 ≤ base) (hj : 1 ≤ j) (_hlo : 1 ≤ lo) (hle : lo ≤ hi) :
    geomSum (base ^ j) lo hi % base ^ (N + 1) =
      encodePoly base N (powerSumCount (Finset.Icc lo hi) j) := by
  have hbj : 2 ≤ base ^ j := le_trans hb (Nat.le_self_pow (by omega) base)
  have hbj1 : 1 ≤ base ^ j := by omega
  have hgeom : geomSum (base ^ j) lo hi = ∑ x ∈ Finset.Icc lo hi, base ^ (j * x) := by
    unfold geomSum
    rw [← geom_sum_Icc_mul_sub_one (base ^ j) lo hi hbj1 hle, Nat.mul_div_cancel _ (by omega)]
    refine Finset.sum_congr rfl fun x _ => (pow_mul base j x).symm
  rw [hgeom]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc lo hi)
    (fun x => j * x ≤ N) (fun x => base ^ (j * x))).symm
  rw [hsplit]
  have hdvd : base ^ (N + 1) ∣ ∑ x ∈ (Finset.Icc lo hi).filter (fun x => ¬ j * x ≤ N), base ^ (j * x) :=
    Finset.dvd_sum fun x hx => pow_dvd_pow base (by have := (Finset.mem_filter.mp hx).2; omega)
  rcases hdvd with ⟨Q, hQ⟩
  rw [hQ, Nat.add_mul_mod_self_left]
  have hlow_eq : ∑ x ∈ (Finset.Icc lo hi).filter (fun x => j * x ≤ N), base ^ (j * x) =
      encodePoly base N (powerSumCount (Finset.Icc lo hi) j) := by
    unfold encodePoly powerSumCount
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (N + 1)) (g := fun x => j * x)
      (fun x hx => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega))]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hfilt_eq : ((Finset.Icc lo hi).filter (fun x => j * x ≤ N)).filter (fun x => j * x = m) =
        (Finset.Icc lo hi).filter (fun x => j * x = m) := by
      ext x; simp only [Finset.mem_filter]; constructor
      · exact fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩
      · exact fun ⟨h1, h2⟩ => ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt_eq]
    calc ∑ x ∈ (Finset.Icc lo hi).filter (fun x => j * x = m), base ^ (j * x)
        = ∑ _x ∈ (Finset.Icc lo hi).filter (fun x => j * x = m), base ^ m :=
            Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      _ = ((Finset.Icc lo hi).filter (fun x => j * x = m)).card * base ^ m := by
            rw [Finset.sum_const, smul_eq_mul]
  rw [hlow_eq]
  refine Nat.mod_eq_of_lt (encodePoly_lt (by omega) fun m _ => ?_)
  have hcard_le1 : powerSumCount (Finset.Icc lo hi) j m ≤ 1 := by
    unfold powerSumCount
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < j) (ha'.trans hb'.symm)
  omega

/-- Combinatorial Newton's identity on a finite set `S` at sum `m`:
`k * e_k(m) + ∑_{j even} (e_{k-j} * P_j)(m) = ∑_{j odd} (e_{k-j} * P_j)(m)`. -/
private lemma newton_subsetCardCount (S : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    k * subsetCardCount S k m +
      ∑ j ∈ (Finset.Icc 1 k).filter Even,
        ∑ i ∈ Finset.range (m + 1), subsetCardCount S (k - j) i * powerSumCount S j (m - i) =
      ∑ j ∈ (Finset.Icc 1 k).filter Odd,
        ∑ i ∈ Finset.range (m + 1), subsetCardCount S (k - j) i * powerSumCount S j (m - i) := by
  -- Express each `j`-term as the cardinality of `PairSet j := {(A, x) | A ∈ S.powersetCard (k-j), x ∈ S, A.sum + j*x = m}`
  let PairSet (j : ℕ) : Finset (Finset ℕ × ℕ) :=
    (S.powersetCard (k - j) ×ˢ S).filter fun p => p.1.sum id + j * p.2 = m
  have hPair_card : ∀ j, (PairSet j).card =
      ∑ i ∈ Finset.range (m + 1), subsetCardCount S (k - j) i * powerSumCount S j (m - i) := by
    intro j
    let RHS := (Finset.range (m + 1)).sigma fun i =>
      ((S.powersetCard (k - j)).filter fun A => A.sum id = i) ×ˢ (S.filter fun x => j * x = m - i)
    have hRHS : RHS.card = ∑ i ∈ Finset.range (m + 1),
        subsetCardCount S (k - j) i * powerSumCount S j (m - i) := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun i _ => Finset.card_product _ _
    rw [← hRHS]
    refine Finset.card_bij (fun p _ => ⟨p.1.sum id, p⟩) ?_ ?_ ?_
    · intro ⟨A, x⟩ hp
      dsimp only [PairSet] at hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      dsimp only at hp
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_filter]
      dsimp only
      exact ⟨by omega, ⟨hp.1.1, rfl⟩, ⟨hp.1.2, by omega⟩⟩
    · intro p1 _ p2 _ heq
      exact eq_of_heq (Sigma.mk.inj heq).2
    · intro ⟨i, ⟨A, x⟩⟩ hp
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_filter] at hp
      dsimp only at hp
      refine ⟨(A, x), ?_, Sigma.ext hp.2.1.2 HEq.rfl⟩
      dsimp only [PairSet]
      rw [Finset.mem_filter, Finset.mem_product]
      dsimp only
      exact ⟨⟨hp.2.1.1, hp.2.2.1⟩, by omega⟩
  simp_rw [← hPair_card]
  let EvenSet := ((Finset.Icc 1 k).filter Even).sigma PairSet
  let OddSet := ((Finset.Icc 1 k).filter Odd).sigma PairSet
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  -- Split `OddSet` into `OddLead` (`j = 1 ∧ x ∉ A`) and `OddRest` (`¬(j = 1 ∧ x ∉ A)`)
  let OddLead := OddSet.filter fun t => t.1 = 1 ∧ t.2.2 ∉ t.2.1
  let OddRest := OddSet.filter fun t => ¬(t.1 = 1 ∧ t.2.2 ∉ t.2.1)
  have hOdd_split : OddSet.card = OddLead.card + OddRest.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [hOdd_split]
  -- 1. `OddLead.card = k * subsetCardCount S k m`
  have hLead_card : OddLead.card = k * subsetCardCount S k m := by
    let Target := ((S.powersetCard k).filter fun B => B.sum id = m).sigma fun B => B
    have hTarget : Target.card = k * subsetCardCount S k m := by
      rw [Finset.card_sigma]
      calc ∑ B ∈ (S.powersetCard k).filter (fun B => B.sum id = m), B.card
          = ∑ _B ∈ (S.powersetCard k).filter (fun B => B.sum id = m), k :=
              Finset.sum_congr rfl fun B hB => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
        _ = ((S.powersetCard k).filter (fun B => B.sum id = m)).card * k := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = k * subsetCardCount S k m := by unfold subsetCardCount; ring
    rw [← hTarget]
    refine Finset.card_bij (fun t _ => ⟨insert t.2.2 t.2.1, t.2.2⟩) ?_ ?_ ?_
    · intro ⟨j, ⟨A, x⟩⟩ ht
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
          Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at ht
      rcases ht with ⟨⟨⟨_, _⟩, ⟨⟨⟨hAS, hAc⟩, hxS⟩, hsum⟩⟩, hj1, hxA⟩
      dsimp only at hj1 hxA hsum hAc ⊢
      have hAc : A.card = k - 1 := by simpa [hj1] using hAc
      subst hj1
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨Finset.insert_subset hxS hAS, by rw [Finset.card_insert_of_notMem hxA, hAc]; omega⟩,
        by dsimp only; have hadd : (insert x A).sum id = x + A.sum id := Finset.sum_insert hxA; omega⟩, Finset.mem_insert_self x A⟩
    · intro ⟨j1, ⟨A1, x1⟩⟩ h1 ⟨j2, ⟨A2, x2⟩⟩ h2 heq
      have hj1 : j1 = 1 := (Finset.mem_filter.mp h1).2.1
      have hj2 : j2 = 1 := (Finset.mem_filter.mp h2).2.1
      have hx1 : x1 ∉ A1 := (Finset.mem_filter.mp h1).2.2
      have hx2 : x2 ∉ A2 := (Finset.mem_filter.mp h2).2.2
      have hB : insert x1 A1 = insert x2 A2 := (Sigma.mk.inj heq).1
      have hx : x1 = x2 := eq_of_heq (Sigma.mk.inj heq).2
      subst hj1 hj2 hx
      have hA : A1 = A2 := by
        have := congrArg (fun T => T.erase x1) hB
        simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
      subst hA; rfl
    · intro ⟨B, x⟩ hBx
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hBx
      rcases hBx with ⟨⟨⟨hBS, hBc⟩, hBsum⟩, hxB⟩
      dsimp only at hBS hBc hBsum hxB
      refine ⟨⟨1, (B.erase x, x)⟩, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
            Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
        dsimp only
        refine ⟨⟨⟨⟨le_rfl, hk⟩, odd_one⟩, ⟨⟨⟨Finset.Subset.trans (Finset.erase_subset x B) hBS,
          by rw [Finset.card_erase_of_mem hxB, hBc]⟩, hBS hxB⟩, ?_⟩⟩, rfl, Finset.notMem_erase x B⟩
        have hadd : x + (B.erase x).sum id = B.sum id := Finset.add_sum_erase B id hxB
        omega
      · simp [Finset.insert_erase hxB]
  -- 2. Involution `EvenSet ≃ OddRest`
  have hInv_card : EvenSet.card = OddRest.card := by
    let swap : (j : ℕ) × (Finset ℕ × ℕ) → (j : ℕ) × (Finset ℕ × ℕ) := fun t =>
      if t.2.2 ∈ t.2.1 then ⟨t.1 + 1, (t.2.1.erase t.2.2, t.2.2)⟩
      else ⟨t.1 - 1, (insert t.2.2 t.2.1, t.2.2)⟩
    have hswap_inv : ∀ t : (j : ℕ) × (Finset ℕ × ℕ), 1 ≤ t.1 → ¬(t.1 = 1 ∧ t.2.2 ∉ t.2.1) →
        swap (swap t) = t := by
      intro ⟨j, ⟨A, x⟩⟩ hj1 hnot
      dsimp only at hj1 hnot
      dsimp only [swap]
      by_cases hxA : x ∈ A
      · simp only [hxA, ↓reduceIte, Finset.notMem_erase, Nat.add_sub_cancel, Finset.insert_erase hxA]
      · have hj2 : 2 ≤ j := by
          by_contra h; exact hnot ⟨by omega, hxA⟩
        simp only [hxA, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert hxA]
        exact Sigma.ext (by dsimp only; omega) (by rw [heq_eq_eq])
    refine Finset.card_bij (fun t _ => swap t) ?_ ?_ ?_
    · intro ⟨j, ⟨A, x⟩⟩ ht
      dsimp only [EvenSet, PairSet] at ht
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
          Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at ht
      rcases ht with ⟨⟨⟨hj1, hjk⟩, hjeven⟩, ⟨⟨⟨hAS, hAc⟩, hxS⟩, hsum⟩⟩
      dsimp only [swap] at hj1 hjk hjeven hAS hAc hxS hsum ⊢
      by_cases hxA : x ∈ A
      · have hAc_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
        have hjk_lt : j < k := by omega
        simp only [hxA, ↓reduceIte]
        dsimp only [OddRest, OddSet, PairSet]
        rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
            Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
        dsimp only
        refine ⟨⟨⟨⟨by omega, by omega⟩, hjeven.add_one⟩,
          ⟨⟨⟨Finset.Subset.trans (Finset.erase_subset x A) hAS,
            by rw [Finset.card_erase_of_mem hxA, hAc]; omega⟩, hxS⟩, ?_⟩⟩, by omega⟩
        have hadd : x + (A.erase x).sum id = A.sum id := Finset.add_sum_erase A id hxA
        have hmul : (j + 1) * x = j * x + x := by ring
        omega
      · have hj2 : 2 ≤ j := by
          rcases hjeven with ⟨r, hr⟩; omega
        simp only [hxA, ↓reduceIte]
        dsimp only [OddRest, OddSet, PairSet]
        rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
            Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
        dsimp only
        refine ⟨⟨⟨⟨by omega, by omega⟩, ?_⟩,
          ⟨⟨⟨Finset.insert_subset hxS hAS,
            by rw [Finset.card_insert_of_notMem hxA, hAc]; omega⟩, hxS⟩, ?_⟩⟩,
          by simp⟩
        · rcases hjeven with ⟨r, hr⟩
          exact ⟨r - 1, by omega⟩
        · have hadd : (insert x A).sum id = x + A.sum id := Finset.sum_insert hxA
          have : (j - 1) * x + x = j * x := by
            calc (j - 1) * x + x = (j - 1 + 1) * x := by ring
              _ = j * x := by rw [Nat.sub_add_cancel (by omega)]
          omega
    · intro t1 h1 t2 h2 heq
      have h1j := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).1).1).1
      have h2j := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).1).1).1
      have h1e := (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).1).2
      have h2e := (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).1).2
      have h1ne : t1.1 ≠ 1 := by rcases h1e with ⟨r, hr⟩; omega
      have h2ne : t2.1 ≠ 1 := by rcases h2e with ⟨r, hr⟩; omega
      have := congrArg swap heq
      rwa [hswap_inv t1 h1j (fun h => h1ne h.1), hswap_inv t2 h2j (fun h => h2ne h.1)] at this
    · intro ⟨j, ⟨A, x⟩⟩ ht
      dsimp only [OddRest, OddSet, PairSet] at ht
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
          Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at ht
      rcases ht with ⟨⟨⟨⟨hj1, hjk⟩, hjodd⟩, ⟨⟨⟨hAS, hAc⟩, hxS⟩, hsum⟩⟩, hnot⟩
      dsimp only at hj1 hjk hjodd hAS hAc hxS hsum hnot
      refine ⟨swap ⟨j, (A, x)⟩, ?_, hswap_inv ⟨j, (A, x)⟩ hj1 hnot⟩
      dsimp only [swap, EvenSet, PairSet]
      by_cases hxA : x ∈ A
      · have hAc_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
        have hjk_lt : j < k := by omega
        simp only [hxA, ↓reduceIte]
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
            Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
        dsimp only
        refine ⟨⟨⟨by omega, by omega⟩, hjodd.add_one⟩,
          ⟨⟨⟨Finset.Subset.trans (Finset.erase_subset x A) hAS,
            by rw [Finset.card_erase_of_mem hxA, hAc]; omega⟩, hxS⟩, ?_⟩⟩
        have hadd : x + (A.erase x).sum id = A.sum id := Finset.add_sum_erase A id hxA
        have hmul : (j + 1) * x = j * x + x := by ring
        omega
      · have hj2 : 2 ≤ j := by
          by_contra h; exact hnot ⟨by omega, hxA⟩
        simp only [hxA, ↓reduceIte]
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
            Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
        dsimp only
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩,
          ⟨⟨⟨Finset.insert_subset hxS hAS,
            by rw [Finset.card_insert_of_notMem hxA, hAc]; omega⟩, hxS⟩, ?_⟩⟩
        · rcases hjodd with ⟨r, hr⟩
          exact ⟨r, by omega⟩
        · have hadd : (insert x A).sum id = x + A.sum id := Finset.sum_insert hxA
          have : (j - 1) * x + x = j * x := by
            calc (j - 1) * x + x = (j - 1 + 1) * x := by ring
              _ = j * x := by rw [Nat.sub_add_cancel (by omega)]
          omega
  rw [hLead_card, ← hInv_card]

/-- Soundness of `prodRangeNewton` on `Icc lo hi` when `N < (maxK + 1) * lo`. -/
private lemma prodRangeNewton_eq_encodePoly {base N lo hi maxK : ℕ}
    (hb : 2 ≤ base) (hlo : 1 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ N)
    (_hmaxK : 1 ≤ maxK) (hcut : N < (maxK + 1) * lo)
    (hbound : ∀ m ≤ N, (maxK + 1) * (N + 1) * D m < base) :
    prodRangeNewton base (base ^ (N + 1)) lo hi maxK =
      encodePoly base N (subsetCount (Finset.Icc lo hi)) := by
  set S := Finset.Icc lo hi
  set modMask := base ^ (N + 1)
  have hb1 : 1 ≤ base := by omega
  have hS_sub : S ⊆ Finset.Icc 1 N := fun x hx => by
    simp only [S, Finset.mem_Icc] at hx ⊢; omega
  have hsc_le : ∀ k m, m ≤ N → subsetCardCount S k m ≤ D m := fun k m hm => by
    have h1 : subsetCardCount S k m ≤ subsetCount S m :=
      Finset.card_le_card fun A hA => by
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA.1.1, hA.2⟩
    exact le_trans h1 (subsetCount_le_D hS_sub hm)
  have hps_le1 : ∀ j m, 1 ≤ j → powerSumCount S j m ≤ 1 := fun j m hj =>
    Finset.card_le_one.mpr fun a ha b hb =>
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < j)
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  -- 1. Characterize `powerSumsAux`
  have hps_aux : ∀ (r j0 : ℕ), 1 ≤ j0 →
      powerSumsAux base modMask lo hi r (base ^ j0) =
        (List.range r).map fun t => encodePoly base N (powerSumCount S (j0 + t)) := by
    intro r
    induction r with
    | zero => intro _ _; simp [powerSumsAux]
    | succ r ih =>
      intro j0 hj0
      rw [powerSumsAux, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simpa only [Nat.add_zero] using geomSum_pow_mod_eq_encodePoly (N := N) hb hj0 hlo hle
      · rw [← pow_succ, ih (j0 + 1) (by omega)]
        refine List.map_congr_left fun t _ => ?_
        congr 2; omega
  have hps_eq : powerSumsAux base modMask lo hi maxK base =
      (List.range maxK).map fun t => encodePoly base N (powerSumCount S (t + 1)) := by
    have h := hps_aux maxK 1 le_rfl
    rw [pow_one] at h
    rw [h]
    refine List.map_congr_left fun t _ => by congr 2; omega
  -- 2. Convolution bound for a single `e_a * P_b`
  let conv (a b : ℕ) (m : ℕ) : ℕ :=
    ∑ i ∈ Finset.range (m + 1), subsetCardCount S a i * powerSumCount S b (m - i)
  have hconv_le : ∀ a b m, 1 ≤ b → m ≤ N → conv a b m ≤ (N + 1) * D m := by
    intro a b m hb_pos hm
    dsimp only [conv]
    calc ∑ i ∈ Finset.range (m + 1), subsetCardCount S a i * powerSumCount S b (m - i)
        ≤ ∑ _i ∈ Finset.range (m + 1), D m * 1 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact Nat.mul_le_mul (le_trans (hsc_le a i (by omega)) (D_mono him)) (hps_le1 b (m - i) hb_pos)
      _ = (m + 1) * D m := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (N + 1) * D m := Nat.mul_le_mul_right _ (by omega)
  -- 3. Characterize `newtonSums` on `esRev = [e_{k-1}, ..., e_0]` and `ps = [P_1, ..., P_{maxK}]`
  have hnsums : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk_le : k ≤ maxK),
      ∀ (j0 len : ℕ) (isOdd : Bool) (hodd : isOdd = true ↔ Odd j0)
        (hj0 : 1 ≤ j0) (hlen : j0 + len = k + 1)
        (fOdd fEven : ℕ → ℕ),
        (∀ m ≤ N, fOdd m + ∑ j ∈ (Finset.Icc j0 k).filter Odd, conv (k - j) j m < base) →
        (∀ m ≤ N, fEven m + ∑ j ∈ (Finset.Icc j0 k).filter Even, conv (k - j) j m < base) →
        newtonSums modMask isOdd
          ((List.range len).map fun t => encodePoly base N (subsetCardCount S (k - (j0 + t))))
          ((List.range (maxK + 1 - j0)).map fun t => encodePoly base N (powerSumCount S (j0 + t)))
          (encodePoly base N fOdd) (encodePoly base N fEven) =
        (encodePoly base N (fun m => fOdd m + ∑ j ∈ (Finset.Icc j0 k).filter Odd, conv (k - j) j m),
         encodePoly base N (fun m => fEven m + ∑ j ∈ (Finset.Icc j0 k).filter Even, conv (k - j) j m)) := by
    intro k hk1 hk_le j0 len
    induction len generalizing j0 with
    | zero =>
      intro isOdd _ hj0 hlen fOdd fEven _ _
      have hempty : Finset.Icc j0 k = ∅ := Finset.Icc_eq_empty (by omega)
      simp [newtonSums, hempty]
    | succ len ih =>
      intro isOdd hodd hj0 hlen fOdd fEven hfO hfE
      have hj0_le_k : j0 ≤ k := by omega
      have hrem_pos : maxK + 1 - j0 = (maxK - j0) + 1 := by omega
      rw [hrem_pos, List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_cons,
          List.map_map, List.map_map, newtonSums]
      have hterm : (encodePoly base N (subsetCardCount S (k - (j0 + 0))) *
          encodePoly base N (powerSumCount S (j0 + 0))) % modMask =
          encodePoly base N (conv (k - j0) j0) := by
        simp only [Nat.add_zero]
        exact encodePoly_mul_mod hb1 fun m hm => by
          have h1 := hconv_le (k - j0) j0 m hj0 hm
          have h2 := hbound m hm
          have h3 : (N + 1) * D m ≤ (maxK + 1) * (N + 1) * D m := by
            nlinarith
          exact lt_of_le_of_lt h1 (lt_of_le_of_lt h3 h2)
      rw [hterm]
      have hIcc_split : Finset.Icc j0 k = insert j0 (Finset.Icc (j0 + 1) k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hj0_not : j0 ∉ Finset.Icc (j0 + 1) k := by simp [Finset.mem_Icc]
      have hmap_e : ((List.range len).map ((fun t => encodePoly base N (subsetCardCount S (k - (j0 + t)))) ∘ (· + 1))) =
          (List.range len).map fun t => encodePoly base N (subsetCardCount S (k - (j0 + 1 + t))) := by
        refine List.map_congr_left fun t _ => ?_
        dsimp only [Function.comp_def]
        rw [show k - (j0 + (t + 1)) = k - (j0 + 1 + t) by omega]
      have hmap_p : ((List.range (maxK - j0)).map ((fun t => encodePoly base N (powerSumCount S (j0 + t))) ∘ (· + 1))) =
          (List.range (maxK + 1 - (j0 + 1))).map fun t => encodePoly base N (powerSumCount S (j0 + 1 + t)) := by
        have : maxK - j0 = maxK + 1 - (j0 + 1) := by omega
        rw [this]
        refine List.map_congr_left fun t _ => ?_
        dsimp only [Function.comp_def]
        rw [show j0 + (t + 1) = j0 + 1 + t by omega]
      rw [hmap_e, hmap_p]
      by_cases hisO : isOdd = true
      · simp only [hisO, ↓reduceIte]
        have hj0_odd : Odd j0 := hodd.mp hisO
        have hj0_not_even : ¬ Even j0 := Nat.not_even_iff_odd.mpr hj0_odd
        have hfiltO : (Finset.Icc j0 k).filter Odd = insert j0 ((Finset.Icc (j0 + 1) k).filter Odd) := by
          rw [hIcc_split, Finset.filter_insert]; simp [hj0_odd]
        have hfiltE : (Finset.Icc j0 k).filter Even = (Finset.Icc (j0 + 1) k).filter Even := by
          rw [hIcc_split, Finset.filter_insert]; simp [hj0_not_even]
        have haddO : encodePoly base N fOdd + encodePoly base N (conv (k - j0) j0) =
            encodePoly base N (fun m => fOdd m + conv (k - j0) j0 m) := by
          unfold encodePoly; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [haddO]
        have hodd_next : (false = true) ↔ Odd (j0 + 1) := by
          simp [Nat.not_odd_iff_even, hj0_odd.add_one]
        have hfO' : ∀ m ≤ N, (fOdd m + conv (k - j0) j0 m) +
            ∑ j ∈ (Finset.Icc (j0 + 1) k).filter Odd, conv (k - j) j m < base := by
          intro m hm
          have h := hfO m hm
          rw [hfiltO, Finset.sum_insert (fun hmem => hj0_not (Finset.mem_filter.mp hmem).1)] at h
          omega
        have hfE' : ∀ m ≤ N, fEven m + ∑ j ∈ (Finset.Icc (j0 + 1) k).filter Even, conv (k - j) j m < base := by
          intro m hm; rw [← hfiltE]; exact hfE m hm
        rw [ih (j0 + 1) false hodd_next (by omega) (by omega) _ fEven hfO' hfE']
        exact congrArg₂ Prod.mk
          (Finset.sum_congr rfl fun m _ => by
            dsimp only; rw [hfiltO, Finset.sum_insert (fun hmem => hj0_not (Finset.mem_filter.mp hmem).1)]; ring)
          (Finset.sum_congr rfl fun m _ => by dsimp only; rw [hfiltE])
      · simp only [Bool.not_eq_true] at hisO
        simp only [hisO, Bool.false_eq_true, ↓reduceIte]
        have hj0_not_odd : ¬ Odd j0 := fun h => by have := hodd.mpr h; rw [hisO] at this; cases this
        have hj0_even : Even j0 := Nat.not_odd_iff_even.mp hj0_not_odd
        have hfiltO : (Finset.Icc j0 k).filter Odd = (Finset.Icc (j0 + 1) k).filter Odd := by
          rw [hIcc_split, Finset.filter_insert]; simp [hj0_not_odd]
        have hfiltE : (Finset.Icc j0 k).filter Even = insert j0 ((Finset.Icc (j0 + 1) k).filter Even) := by
          rw [hIcc_split, Finset.filter_insert]; simp [hj0_even]
        have haddE : encodePoly base N fEven + encodePoly base N (conv (k - j0) j0) =
            encodePoly base N (fun m => fEven m + conv (k - j0) j0 m) := by
          unfold encodePoly; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [haddE]
        have hodd_next : (true = true) ↔ Odd (j0 + 1) := by
          simp [hj0_even.add_one]
        have hfO' : ∀ m ≤ N, fOdd m + ∑ j ∈ (Finset.Icc (j0 + 1) k).filter Odd, conv (k - j) j m < base := by
          intro m hm; rw [← hfiltO]; exact hfO m hm
        have hfE' : ∀ m ≤ N, (fEven m + conv (k - j0) j0 m) +
            ∑ j ∈ (Finset.Icc (j0 + 1) k).filter Even, conv (k - j) j m < base := by
          intro m hm
          have h := hfE m hm
          rw [hfiltE, Finset.sum_insert (fun hmem => hj0_not (Finset.mem_filter.mp hmem).1)] at h
          omega
        rw [ih (j0 + 1) true hodd_next (by omega) (by omega) fOdd _ hfO' hfE']
        exact congrArg₂ Prod.mk
          (Finset.sum_congr rfl fun m _ => by dsimp only; rw [hfiltO])
          (Finset.sum_congr rfl fun m _ => by
            dsimp only; rw [hfiltE, Finset.sum_insert (fun hmem => hj0_not (Finset.mem_filter.mp hmem).1)]; ring)
  -- 4. Induction on `newtonLoop`
  let ps := (List.range maxK).map fun t => encodePoly base N (powerSumCount S (t + 1))
  have hloop : ∀ (rem k : ℕ), 1 ≤ k → k + rem = maxK + 1 →
      newtonLoop modMask ps rem k
        ((List.range k).map fun t => encodePoly base N (subsetCardCount S (k - 1 - t)))
        (encodePoly base N (fun m => ∑ r ∈ Finset.range k, subsetCardCount S r m)) =
      encodePoly base N (fun m => ∑ r ∈ Finset.range (maxK + 1), subsetCardCount S r m) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk1 hsum
      have hk_eq : k = maxK + 1 := by omega
      subst hk_eq
      rw [newtonLoop]
      refine Nat.mod_eq_of_lt (encodePoly_lt hb1 fun m hm => ?_)
      have hle : (∑ r ∈ Finset.range (maxK + 1), subsetCardCount S r m) ≤ (maxK + 1) * D m := by
        calc ∑ r ∈ Finset.range (maxK + 1), subsetCardCount S r m
            ≤ ∑ _r ∈ Finset.range (maxK + 1), D m := Finset.sum_le_sum fun r _ => hsc_le r m hm
          _ = (maxK + 1) * D m := by simp [Finset.sum_const, smul_eq_mul]
      have h2 := hbound m hm
      nlinarith
    | succ rem ih =>
      intro k hk1 hsum
      rw [newtonLoop]
      have hk_le : k ≤ maxK := by omega
      have h0 : (0 : ℕ) = encodePoly base N (fun _ => 0) := by unfold encodePoly; simp
      have hsum_O_lt : ∀ m ≤ N, 0 + ∑ j ∈ (Finset.Icc 1 k).filter Odd, conv (k - j) j m < base := by
        intro m hm
        have hle : ∑ j ∈ (Finset.Icc 1 k).filter Odd, conv (k - j) j m ≤ k * ((N + 1) * D m) := by
          calc ∑ j ∈ (Finset.Icc 1 k).filter Odd, conv (k - j) j m
              ≤ ∑ j ∈ Finset.Icc 1 k, conv (k - j) j m :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ ≤ ∑ _j ∈ Finset.Icc 1 k, (N + 1) * D m :=
                Finset.sum_le_sum fun j hj => hconv_le (k - j) j m (Finset.mem_Icc.mp hj).1 hm
            _ = k * ((N + 1) * D m) := by simp [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have h2 := hbound m hm
        nlinarith
      have hsum_E_lt : ∀ m ≤ N, 0 + ∑ j ∈ (Finset.Icc 1 k).filter Even, conv (k - j) j m < base := by
        intro m hm
        have hle : ∑ j ∈ (Finset.Icc 1 k).filter Even, conv (k - j) j m ≤ k * ((N + 1) * D m) := by
          calc ∑ j ∈ (Finset.Icc 1 k).filter Even, conv (k - j) j m
              ≤ ∑ j ∈ Finset.Icc 1 k, conv (k - j) j m :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ ≤ ∑ _j ∈ Finset.Icc 1 k, (N + 1) * D m :=
                Finset.sum_le_sum fun j hj => hconv_le (k - j) j m (Finset.mem_Icc.mp hj).1 hm
            _ = k * ((N + 1) * D m) := by simp [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have h2 := hbound m hm
        nlinarith
      have hns := hnsums k hk1 hk_le 1 k true (by simp [odd_one]) le_rfl (by omega)
        (fun _ => 0) (fun _ => 0) hsum_O_lt hsum_E_lt
      have hes_eq : ((List.range k).map fun t => encodePoly base N (subsetCardCount S (k - 1 - t))) =
          ((List.range k).map fun t => encodePoly base N (subsetCardCount S (k - (1 + t)))) := by
        refine List.map_congr_left fun t _ => by rw [show k - 1 - t = k - (1 + t) by omega]
      have hps_eq' : ps = ((List.range (maxK + 1 - 1)).map fun t => encodePoly base N (powerSumCount S (1 + t))) := by
        dsimp only [ps]; rw [Nat.add_sub_cancel]
        refine List.map_congr_left fun t _ => by rw [show t + 1 = 1 + t by omega]
      rw [hes_eq, hps_eq', h0, hns]
      dsimp only
      -- Subtract and divide by `k` using `newton_subsetCardCount`!
      have hsub_div :
          (encodePoly base N (fun m => 0 + ∑ j ∈ (Finset.Icc 1 k).filter Odd, conv (k - j) j m) -
           encodePoly base N (fun m => 0 + ∑ j ∈ (Finset.Icc 1 k).filter Even, conv (k - j) j m)) / k =
          encodePoly base N (subsetCardCount S k) := by
        have hmul_eq :
            encodePoly base N (fun m => 0 + ∑ j ∈ (Finset.Icc 1 k).filter Odd, conv (k - j) j m) =
            k * encodePoly base N (subsetCardCount S k) +
            encodePoly base N (fun m => 0 + ∑ j ∈ (Finset.Icc 1 k).filter Even, conv (k - j) j m) := by
          unfold encodePoly
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hnewt := newton_subsetCardCount S hk1 m
          have hnewt' : (∑ j ∈ (Finset.Icc 1 k).filter Odd, conv (k - j) j m) =
              k * subsetCardCount S k m + ∑ j ∈ (Finset.Icc 1 k).filter Even, conv (k - j) j m :=
            hnewt.symm
          simp only [zero_add, hnewt']; ring
        rw [hmul_eq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
      rw [hsub_div]
      have hcons_eq : encodePoly base N (subsetCardCount S k) ::
          ((List.range k).map fun t => encodePoly base N (subsetCardCount S (k - (1 + t)))) =
          ((List.range (k + 1)).map fun t => encodePoly base N (subsetCardCount S (k + 1 - 1 - t))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg (encodePoly base N (subsetCardCount S k) :: ·) ?_
        refine List.map_congr_left fun t _ => by
          dsimp only [Function.comp_def]
          rw [show k - (1 + t) = k + 1 - 1 - (t + 1) by omega]
      have hacc_eq : encodePoly base N (fun m => ∑ r ∈ Finset.range k, subsetCardCount S r m) +
          encodePoly base N (subsetCardCount S k) =
          encodePoly base N (fun m => ∑ r ∈ Finset.range (k + 1), subsetCardCount S r m) := by
        unfold encodePoly; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by dsimp only; rw [Finset.sum_range_succ]; ring
      rw [← hps_eq', hcons_eq, hacc_eq]
      exact ih (k + 1) (by omega) (by omega)
  -- 5. Assemble `prodRangeNewton`
  unfold prodRangeNewton
  rw [hps_eq]
  have h1_eq : (1 : ℕ) = encodePoly base N (subsetCardCount S 0) := by
    unfold encodePoly subsetCardCount
    have h0 : ∀ m, ((S.powersetCard 0).filter fun A => A.sum id = m).card = if m = 0 then 1 else 0 := by
      intro m
      rw [Finset.powersetCard_zero]
      by_cases hm : m = 0
      · subst hm
        have hf : ({∅} : Finset (Finset ℕ)).filter (fun A => A.sum id = 0) = {∅} := by
          ext A; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; simp
        rw [hf]; simp
      · have hf : ({∅} : Finset (Finset ℕ)).filter (fun A => A.sum id = m) = ∅ := by
          ext A; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro rfl; simp [Ne.symm hm]
        rw [hf]; simp [hm]
    simp_rw [h0]
    have hite : ∀ m, (if m = 0 then 1 else 0) * base ^ m = if m = 0 then base ^ m else 0 := fun m => by
      split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite_eq']
    simp
  have h1_sum : (1 : ℕ) = encodePoly base N (fun m => ∑ r ∈ Finset.range 1, subsetCardCount S r m) := by
    simpa [Finset.sum_range_one] using h1_eq
  have hlist1 : ([1] : List ℕ) = ((List.range 1).map fun t => encodePoly base N (subsetCardCount S (1 - 1 - t))) := by
    simp only [List.range_one, List.map_singleton, Nat.sub_self, ← h1_eq]
  change newtonLoop modMask ps maxK 1 [1] 1 = _
  have hinit_loop := hloop maxK 1 le_rfl (by omega)
  rw [← hlist1, ← h1_sum] at hinit_loop
  rw [hinit_loop]
  -- 6. Show `∑ r ∈ range (maxK + 1), subsetCardCount S r m = subsetCount S m` for `m ≤ N`!
  unfold encodePoly
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  congr 1
  dsimp only
  unfold subsetCardCount subsetCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.mem_powerset]
    constructor
    · rintro ⟨r, _, ⟨hAS, _⟩, hsum⟩; exact ⟨hAS, hsum⟩
    · rintro ⟨hAS, hsum⟩
      refine ⟨A.card, ?_, ⟨hAS, rfl⟩, hsum⟩
      have hcard_lo : A.card * lo ≤ A.sum id := by
        calc A.card * lo = ∑ _x ∈ A, lo := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ A, id x := Finset.sum_le_sum fun x hx => (Finset.mem_Icc.mp (hAS hx)).1
      have : A.card * lo < (maxK + 1) * lo := by omega
      exact lt_of_mul_lt_mul_right this (Nat.zero_le lo)
  · intro r1 _ r2 _ hne
    exact Finset.disjoint_left.mpr fun A h1 h2 => by
      have c1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
      have c2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
      omega

/-- Soundness of `prodNewtonBands` over the `R` disjoint bands `(N/(R+1), N]`. -/
private lemma prodNewtonBands_eq_encodePoly {base N : ℕ} (hb : 2 ≤ base)
    (R : ℕ) (hbound : ∀ m ≤ N, (R + 1) * (N + 1) * D m < base) :
    ∀ (r : ℕ) (hr : r ≤ R) (S : Finset ℕ),
      S ⊆ Finset.Icc 1 (N / (r + 1)) →
      prodNewtonBands base (base ^ (N + 1)) N r (encodePoly base N (subsetCount S)) =
        encodePoly base N (subsetCount (S ∪ Finset.Icc (N / (r + 1) + 1) N)) := by
  intro r
  induction r with
  | zero =>
    intro _ S _
    rw [prodNewtonBands]
    have hempty : Finset.Icc (N / 1 + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.union_empty]
  | succ r ih =>
    intro hr S hS_sub
    rw [prodNewtonBands]
    set lo := N / (r + 2) + 1
    set hi := N / (r + 1)
    have hS_sub' : S ⊆ Finset.Icc 1 (N / (r + 2)) := by
      simpa only [show r + 1 + 1 = r + 2 from rfl] using hS_sub
    have hdisj : Disjoint S (Finset.Icc lo hi) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have := (Finset.mem_Icc.mp (hS_sub' h1)).2
        have := (Finset.mem_Icc.mp h2).1
        dsimp only [lo] at *; omega
    have h1le : 1 ≤ (R + 1) * (N + 1) := Nat.mul_pos (by omega) (by omega)
    have hdiv0 : 0 ≤ N / (r + 2) := Nat.zero_le _
    have hdiv_le : N / (r + 2) ≤ N / (r + 1) := Nat.div_le_div_left (by omega) (by omega)
    have hlo1 : 1 ≤ lo := by dsimp only [lo]; omega
    have hstep : (encodePoly base N (subsetCount S) *
        (if lo ≤ hi then prodRangeNewton base (base ^ (N + 1)) lo hi (r + 1) else 1)) % base ^ (N + 1) =
        encodePoly base N (subsetCount (S ∪ Finset.Icc lo hi)) := by
      by_cases hle : lo ≤ hi
      · simp only [hle, ↓reduceIte]
        have hcut : N < (r + 1 + 1) * lo := by
          have := Nat.lt_div_mul_add (a := N) (b := r + 2) (by omega : 0 < r + 2)
          dsimp only [lo]; nlinarith
        have hhi_le : hi ≤ N := Nat.div_le_self N (r + 1)
        have hband := prodRangeNewton_eq_encodePoly (N := N) hb hlo1 hle hhi_le (by omega) hcut
          (fun m hm => lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) (hbound m hm))
        rw [hband]
        have hconv_eq : ∀ m, (∑ i ∈ Finset.range (m + 1), subsetCount S i * subsetCount (Finset.Icc lo hi) (m - i)) =
            subsetCount (S ∪ Finset.Icc lo hi) m := fun m => (subsetCount_union hdisj m).symm
        have hsub_all : S ∪ Finset.Icc lo hi ⊆ Finset.Icc 1 N := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · have := Finset.mem_Icc.mp (hS_sub' h1); exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 (Nat.div_le_self _ _)⟩
          · have := Finset.mem_Icc.mp h2; exact Finset.mem_Icc.mpr ⟨le_trans hlo1 this.1, le_trans this.2 hhi_le⟩
        have hmul := encodePoly_mul_mod (base := base) (N := N) (by omega) fun m hm => by
          rw [hconv_eq m]
          have h1 := subsetCount_le_D hsub_all hm
          have h2 := hbound m hm
          have h3 : D m ≤ (R + 1) * (N + 1) * D m := Nat.le_mul_of_pos_left _ h1le
          omega
        simpa only [hconv_eq] using hmul
      · simp only [hle, ↓reduceIte, mul_one]
        have hempty : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hempty, Finset.union_empty]
        have hS_IccN : S ⊆ Finset.Icc 1 N := fun x hx => by
          have := Finset.mem_Icc.mp (hS_sub' hx)
          exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 (Nat.div_le_self _ _)⟩
        exact Nat.mod_eq_of_lt (encodePoly_lt (by omega) fun m hm => by
          have h1 := subsetCount_le_D hS_IccN hm
          have h2 := hbound m hm
          have h3 : D m ≤ (R + 1) * (N + 1) * D m := Nat.le_mul_of_pos_left _ h1le
          omega)
    rw [hstep]
    have hS'_sub : S ∪ Finset.Icc lo hi ⊆ Finset.Icc 1 (N / (r + 1)) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · have := Finset.mem_Icc.mp (hS_sub' h1)
        exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 hdiv_le⟩
      · have := Finset.mem_Icc.mp h2; exact Finset.mem_Icc.mpr ⟨le_trans hlo1 this.1, this.2⟩
    rw [ih (by omega) (S ∪ Finset.Icc lo hi) hS'_sub]
    congr 2
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    dsimp only [lo, hi]
    constructor
    · rintro ((hxS | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl hxS
      · exact Or.inr ⟨h1, le_trans h2 (Nat.div_le_self _ _)⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (hxS | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl hxS)
      · by_cases hle : x ≤ N / (r + 1)
        · exact Or.inl (Or.inr ⟨h1, hle⟩)
        · exact Or.inr ⟨by omega, h2⟩

/-- General soundness bridge: if `runFiniteMidCheck b N = true` and the digit bound holds,
    then `distinctCount 3 n ≤ oddCount 3 n` for all `80 ≤ n ≤ N`. -/
lemma finiteMid_of_check {b N n : ℕ} (hb2 : 2 ≤ b) (hN : 143 ≤ N)
    (hD_ub : 12 * D N + (N * N + 12 * N) < 2 ^ (b - 1))
    (hNewton_ub : 11 * (N + 1) * D N < 2 ^ b)
    (hcheck : runFiniteMidCheck b N = true)
    (hn1 : 80 ≤ n) (hn2 : n ≤ N) :
    distinctCount 3 n ≤ oddCount 3 n := by
  set base := 2 ^ b
  set halfB := 2 ^ (b - 1)
  set modMask := base ^ (N + 1)
  set cut := N / 11
  have hb1 : 1 ≤ base := Nat.one_le_two_pow
  have hbase2 : 2 ≤ base := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [base] using this
  have h2half : 2 * halfB = base := by
    dsimp only [base, halfB]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hD_lt : ∀ m ≤ N, D m < base := fun m hm => by
    have := D_mono hm; omega
  have hsc_lt : ∀ S ⊆ Finset.Icc 1 N, ∀ m ≤ N, subsetCount S m < base := fun S hS m hm =>
    lt_of_le_of_lt (subsetCount_le_D hS hm) (hD_lt m hm)
  -- Helper: multiplying `encodePoly base N (subsetCount S)` by `1 + base^k`
  have hmul_single : ∀ (S : Finset ℕ) (k : ℕ), S ⊆ Finset.Icc 1 N → 1 ≤ k → k ≤ N → k ∉ S →
      (encodePoly base N (subsetCount S) * (1 + base ^ k)) % modMask =
        encodePoly base N (subsetCount (insert k S)) := by
    intro S k hS hk1 hkN hk_not
    rw [← encodePoly_singleton (N := N) hk1 hkN]
    have hdisj : Disjoint S {k} := Finset.disjoint_singleton_right.mpr hk_not
    have hunion : S ∪ {k} = insert k S := Finset.union_singleton k S
    have hconv_eq : ∀ m, (∑ i ∈ Finset.range (m + 1), subsetCount S i * subsetCount {k} (m - i)) =
        subsetCount (insert k S) m := by
      intro m; rw [← hunion, subsetCount_union hdisj]
    have hsub : insert k S ⊆ Finset.Icc 1 N := Finset.insert_subset (Finset.mem_Icc.mpr ⟨hk1, hkN⟩) hS
    have h := encodePoly_mul_mod (base := base) (N := N) hb1 (fun m hm => by
      rw [hconv_eq m]; exact hsc_lt _ hsub m hm)
    simpa only [hconv_eq] using h
  -- Step 1: `G = encodePoly base N G_S`
  have hG_eq :
      let pLow := prodTreeFast base modMask N 13 cut
      let p7 := (pLow * (1 + base ^ 7)) % modMask
      let p711 := (p7 * (1 + base ^ 11)) % modMask
      prodNewtonBands base modMask N 10 p711 = encodePoly base N G_S := by
    dsimp only
    have hcut13 : 13 ≤ cut := by omega
    have hcutN : cut ≤ N := Nat.div_le_self N 11
    rw [prodTreeFast_eq_encodePoly hb1 (by omega) hcut13 hcutN hsc_lt]
    rw [hmul_single (Finset.Icc 13 cut) 7 (by intro x hx; simp [Finset.mem_Icc] at hx ⊢; omega)
        (by omega) (by omega) (by simp [Finset.mem_Icc])]
    rw [hmul_single (insert 7 (Finset.Icc 13 cut)) 11
        (by intro x hx; simp [Finset.mem_Icc] at hx ⊢; omega)
        (by omega) (by omega) (by simp [Finset.mem_Icc])]
    have hS0_sub : insert 11 (insert 7 (Finset.Icc 13 cut)) ⊆ Finset.Icc 1 (N / (10 + 1)) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_Icc] at hx ⊢; omega
    rw [prodNewtonBands_eq_encodePoly (N := N) hbase2 10
        (fun m hm => lt_of_le_of_lt (Nat.mul_le_mul_left _ (D_mono hm)) hNewton_ub)
        10 le_rfl _ hS0_sub]
    have hunion : insert 11 (insert 7 (Finset.Icc 13 cut)) ∪ Finset.Icc (N / 11 + 1) N =
        Finset.Icc 1 N \ S10 := by
      ext x
      simp only [S10, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_sdiff, Finset.mem_Icc]
      dsimp only [cut]; omega
    rw [hunion]
    unfold encodePoly
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [subsetCount_avoidS10_eq_GS (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  -- Step 2: `pAllS10 = encodePoly base N (subsetCount S10)`
  have hpAllS10_eq :
      ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12] : List ℕ).foldl
        (fun acc s => (acc * (1 + base ^ s)) % modMask) 1 =
      encodePoly base N (subsetCount S10) := by
    have h1_eq : (1 : ℕ) = encodePoly base N (subsetCount ∅) := by
      unfold encodePoly subsetCount
      have : ∀ m, (({∅} : Finset (Finset ℕ)).filter fun A => A.sum id = m).card = if m = 0 then 1 else 0 := by
        intro m; by_cases h0 : m = 0
        · subst h0
          have hf : (({∅} : Finset (Finset ℕ)).filter fun A => A.sum id = 0) = {∅} := by
            ext A; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; simp
          rw [hf]; simp
        · have : (({∅} : Finset (Finset ℕ)).filter fun A => A.sum id = m) = ∅ := by
            ext A; simp [Finset.mem_filter]; rintro rfl h; exact h0 h.symm
          rw [this]; simp [h0]
      simp only [Finset.powerset_empty]
      simp_rw [this]
      have hite : ∀ m, (if m = 0 then 1 else 0) * base ^ m = if m = 0 then base ^ m else 0 := by
        intro m; split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq']
      simp
    have hfold : ∀ (l : List ℕ) (S : Finset ℕ),
        S ⊆ Finset.Icc 1 N → (∀ k ∈ l, 1 ≤ k ∧ k ≤ N ∧ k ∉ S) → l.Nodup →
        l.foldl (fun acc s => (acc * (1 + base ^ s)) % modMask) (encodePoly base N (subsetCount S)) =
          encodePoly base N (subsetCount (l.toFinset ∪ S)) := by
      intro l
      induction l with
      | nil => intro S _ _ _; simp
      | cons a t ih =>
        intro S hS hall hnod
        simp only [List.foldl_cons, List.toFinset_cons]
        have ha := hall a (by simp)
        rw [hmul_single S a hS ha.1 ha.2.1 ha.2.2]
        have hnod_t := (List.nodup_cons.mp hnod)
        have hS' : insert a S ⊆ Finset.Icc 1 N := Finset.insert_subset (Finset.mem_Icc.mpr ⟨ha.1, ha.2.1⟩) hS
        have hall' : ∀ k ∈ t, 1 ≤ k ∧ k ≤ N ∧ k ∉ insert a S := fun k hk => by
          have hk' := hall k (List.mem_cons_of_mem a hk)
          exact ⟨hk'.1, hk'.2.1, fun h => by
            rcases Finset.mem_insert.mp h with rfl | hS_k
            · exact hnod_t.1 hk
            · exact hk'.2.2 hS_k⟩
        rw [ih (insert a S) hS' hall' hnod_t.2]
        congr 2; ext x; simp [Finset.mem_union, Finset.mem_insert]
    calc ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12] : List ℕ).foldl
            (fun acc s => (acc * (1 + base ^ s)) % modMask) 1
        = ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12] : List ℕ).foldl
            (fun acc s => (acc * (1 + base ^ s)) % modMask) (encodePoly base N (subsetCount ∅)) := by
            rw [← h1_eq]
      _ = encodePoly base N (subsetCount (([1, 2, 3, 4, 5, 6, 8, 9, 10, 12] : List ℕ).toFinset ∪ ∅)) :=
            hfold _ ∅ (Finset.empty_subset _) (fun k hk => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact ⟨by omega, by omega, by simp⟩) (by decide)
      _ = encodePoly base N (subsetCount S10) := by
            congr 2
  -- Step 3: `D_poly = encodePoly base N D`
  have hD_poly_eq : (encodePoly base N G_S * encodePoly base N (subsetCount S10)) % modMask =
      encodePoly base N D := by
    have hGS_eq : encodePoly base N G_S = encodePoly base N (subsetCount (Finset.Icc 1 N \ S10)) := by
      unfold encodePoly
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [subsetCount_avoidS10_eq_GS (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    rw [hGS_eq]
    have hdisj : Disjoint (Finset.Icc 1 N \ S10) S10 := Finset.sdiff_disjoint
    have hunion : (Finset.Icc 1 N \ S10) ∪ S10 = Finset.Icc 1 N := by
      rw [Finset.sdiff_union_of_subset]
      intro x hx; simp only [S10, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Icc]; omega
    have hconv_eq : ∀ m, (∑ i ∈ Finset.range (m + 1),
          subsetCount (Finset.Icc 1 N \ S10) i * subsetCount S10 (m - i)) =
          subsetCount (Finset.Icc 1 N) m := by
      intro m
      have h := subsetCount_union hdisj m
      rw [hunion] at h
      exact h.symm
    have h := encodePoly_mul_mod (base := base) (N := N) hb1 (fun m hm => by
      rw [hconv_eq m]; exact hsc_lt _ Subset.rfl m hm)
    simp_rw [hconv_eq] at h
    rw [h]
    unfold encodePoly
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp only
    rw [subsetCount_Icc_eq_D (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  -- Step 4: `RS_poly = encodePoly base N RS_conv`
  let RS_conv (m : ℕ) : ℕ := ∑ i ∈ Finset.range (m + 1), G_S i * s10GoodCnt (m - i)
  have hRS_conv_le : ∀ m ≤ N, RS_conv m ≤ D m := by
    intro m hm
    have hgood_le : ∀ d, s10GoodCnt d ≤ subsetCount S10 d := fun d =>
      Finset.card_le_card fun B hB => by
        rw [Finset.mem_filter] at hB ⊢; exact ⟨hB.1, hB.2.2⟩
    have hdisj : Disjoint (Finset.Icc 1 N \ S10) S10 := Finset.sdiff_disjoint
    have hunion : (Finset.Icc 1 N \ S10) ∪ S10 = Finset.Icc 1 N := by
      rw [Finset.sdiff_union_of_subset]
      intro x hx; simp only [S10, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Icc]; omega
    calc RS_conv m
        ≤ ∑ i ∈ Finset.range (m + 1), subsetCount (Finset.Icc 1 N \ S10) i * subsetCount S10 (m - i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [subsetCount_avoidS10_eq_GS (by have := Finset.mem_range.mp hi; omega)]
          exact Nat.mul_le_mul_left _ (hgood_le _)
      _ = subsetCount (Finset.Icc 1 N) m := by
          have h := subsetCount_union hdisj m; rw [hunion] at h; exact h.symm
      _ = D m := subsetCount_Icc_eq_D hm
  have hRS_le_conv : ∀ m, 60 ≤ m → R_S m ≤ RS_conv m := by
    intro m hm
    have h1 := R_S_le_sum_s10GoodCnt hm
    have h2 : ∑ k ∈ Finset.range 61, s10GoodCnt k * G_S (m - k) ≤
        ∑ k ∈ Finset.range (m + 1), s10GoodCnt k * G_S (m - k) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have h3 : ∑ k ∈ Finset.range (m + 1), s10GoodCnt k * G_S (m - k) = RS_conv m := by
      unfold RS_conv
      refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; rw [Finset.mem_range] at hk1 hk2; omega
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨m - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_range] at hk; rw [Nat.sub_sub_self (by omega)]; ring
    omega
  have hRS_poly_eq : (encodePoly base N G_S * polyGoodS10 base) % modMask =
      encodePoly base N RS_conv := by
    rw [polyGoodS10_eq_encodePoly (N := N) (by omega)]
    exact encodePoly_mul_mod hb1 fun m hm => by
      change RS_conv m < base
      exact lt_of_le_of_lt (hRS_conv_le m hm) (hD_lt m hm)
  -- Step 5: `A12 = encodePoly base N fA12` and `C12 = encodePoly base N fC12`
  let fA12 (m : ℕ) : ℕ := if 2 ≤ m then 12 * D (m - 2) else 0
  let fC12 (m : ℕ) : ℕ := 12 * RS_conv m + (m * m + 12 * m)
  have hfA12_half : ∀ m ≤ N, fA12 m < halfB := fun m hm => by
    dsimp only [fA12]; split_ifs
    · have := D_mono (by omega : m - 2 ≤ N); omega
    · exact Nat.two_pow_pos _
  have hfC12_half : ∀ m ≤ N, fC12 m < halfB := fun m hm => by
    dsimp only [fC12]
    have h1 := hRS_conv_le m hm
    have h2 := D_mono hm
    have hsq : m * m ≤ N * N := Nat.mul_le_mul hm hm
    omega
  have hA12_eq : (12 * encodePoly base N D * (base * base)) % modMask = encodePoly base N fA12 := by
    have h12D : 12 * encodePoly base N D = encodePoly base N (fun m => 12 * D m) := by
      unfold encodePoly; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [h12D]
    have hsq : base * base = encodePoly base N (fun m => if m = 2 then 1 else 0) := by
      unfold encodePoly
      have hite : ∀ m, (if m = 2 then 1 else 0) * base ^ m = if m = 2 then base ^ m else 0 := by
        intro m; split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq']
      simp [show 2 < N + 1 by omega, pow_two]
    rw [hsq]
    have hconv_eq : ∀ m, (∑ i ∈ Finset.range (m + 1), (12 * D i) * (if m - i = 2 then 1 else 0)) = fA12 m := by
      intro m
      dsimp only [fA12]
      by_cases h2 : 2 ≤ m
      · simp only [h2, ↓reduceIte]
        rw [Finset.sum_eq_single (m - 2)]
        · simp [show m - (m - 2) = 2 by omega]
        · intro i hi hne
          rw [Finset.mem_range] at hi
          simp [show m - i ≠ 2 by omega]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · simp only [h2, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi; simp [show m - i ≠ 2 by omega]
    have h := encodePoly_mul_mod (base := base) (N := N) (f := fun m => 12 * D m)
      (g := fun m => if m = 2 then 1 else 0)
      hb1 fun m hm => by rw [hconv_eq m]; have := hfA12_half m hm; omega
    simpa only [hconv_eq] using h
  have hC12_eq : 12 * encodePoly base N RS_conv + polyQuadClosed base N = encodePoly base N fC12 := by
    rw [polyQuadClosed_eq_encodePoly hbase2]
    unfold encodePoly
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by dsimp only [fC12]; ring
  -- Step 6: Extract `fC12 n ≤ fA12 n` via `bitwise_ge_of_and_eq`!
  have hchk := hcheck
  unfold runFiniteMidCheck at hchk
  dsimp only at hchk
  rw [hG_eq, hpAllS10_eq, hD_poly_eq, hRS_poly_eq, hA12_eq, hC12_eq] at hchk
  rw [encodePoly_div_pow hb1 (by omega) (fun m hm => by have := hfA12_half m hm; omega),
      encodePoly_div_pow hb1 (by omega) (fun m hm => by have := hfC12_half m hm; omega)] at hchk
  have hsub80 : N + 1 - 80 = (N - 80) + 1 := by omega
  rw [hsub80] at hchk
  have hineq := bitwise_ge_of_and_eq hb2
    (f := fun j => fA12 (80 + j)) (g := fun j => fC12 (80 + j))
    (fun j hj => hfA12_half (80 + j) (by omega))
    (fun j hj => hfC12_half (80 + j) (by omega))
    hchk (n - 80) (by omega)
  have hadd80 : 80 + (n - 80) = n := by omega
  rw [hadd80] at hineq
  dsimp only [fA12, fC12] at hineq
  simp only [show 2 ≤ n by omega, ↓reduceIte] at hineq
  have hRS_le := hRS_le_conv n (by omega)
  have h1 := oddCount_ge_one_add_D (by omega : 3 ≤ n)
  have h2 := distinctCount_le_one_add_p3_add_RS (by omega : 40 ≤ n)
  have hp3 := p3_le_div12_add n
  have hp3_12 : 12 * p3 n ≤ n * n + 12 * n := by omega
  omega

/-- **Main Mid-Range Theorem:** For every `80 ≤ n < 12600`, `distinctCount 3 n ≤ oddCount 3 n`. -/
theorem oddCount_three_ge_distinctCount_three_of_80_lt_12600 {n : ℕ}
    (hn1 : 80 ≤ n) (hn2 : n < 12600) :
    distinctCount 3 n ≤ oddCount 3 n := by
  have hD_ub : 12 * D 12600 + (12600 * 12600 + 12 * 12600) < 2 ^ (370 - 1) := by
    have h1 := D_12600_lt_pow_350
    have h2 : 12600 * 12600 + 12 * 12600 < 2 ^ 350 := by decide +kernel
    have h3 : 13 * 2 ^ 350 < 2 ^ 369 := by
      have hpow : 2 ^ 369 = 2 ^ 19 * 2 ^ 350 := by rw [← pow_add]
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_right (by decide +kernel) (Nat.two_pow_pos 350)
    calc 12 * D 12600 + (12600 * 12600 + 12 * 12600)
        < 12 * 2 ^ 350 + 2 ^ 350 := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left h1 (by omega)) h2
      _ = 13 * 2 ^ 350 := by ring
      _ < 2 ^ 369 := h3
  have hNewton_ub : 11 * (12600 + 1) * D 12600 < 2 ^ 370 := by
    have h1 := D_12600_lt_pow_350
    have hpow : 2 ^ 370 = 2 ^ 20 * 2 ^ 350 := by rw [← pow_add]
    rw [hpow]
    have h11 : 11 * (12600 + 1) < 2 ^ 20 := by decide +kernel
    exact lt_trans (Nat.mul_lt_mul_of_pos_left h1 (by omega))
      (Nat.mul_lt_mul_of_pos_right h11 (Nat.two_pow_pos 350))
  exact finiteMid_of_check (by omega) (by omega) hD_ub hNewton_ub finiteMid_kernel_check hn1 (by omega)

end Arxiv2408_13346

