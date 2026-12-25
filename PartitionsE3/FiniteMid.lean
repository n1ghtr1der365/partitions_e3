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

lemma polyP3ubAux_eq (base lo hi : ℕ) (hle : lo ≤ hi) :
    polyP3ubAux base lo hi = ∑ j ∈ Finset.range (hi - lo + 1),
      ((lo + j) * (lo + j) / 12 + (lo + j)) * base ^ j := by
  induction hdiff : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h d ih =>
    rw [polyP3ubAux]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      set mid := (lo + hi) / 2
      have hih1 := ih (mid - lo) (by omega) lo mid (by omega) rfl
      have hih2 := ih (hi - (mid + 1)) (by omega) (mid + 1) hi (by omega) rfl
      rw [hih1, hih2, Finset.sum_mul]
      have hsplit : d + 1 = (mid - lo + 1) + (hi - (mid + 1) + 1) := by omega
      rw [hsplit, Finset.sum_range_add (fun j => ((lo + j) * (lo + j) / 12 + (lo + j)) * base ^ j)
          (mid - lo + 1) (hi - (mid + 1) + 1)]
      have htail : ∑ j ∈ Finset.range (hi - (mid + 1) + 1),
          ((mid + 1 + j) * (mid + 1 + j) / 12 + (mid + 1 + j)) * base ^ j * base ^ (mid + 1 - lo) =
          ∑ j ∈ Finset.range (hi - (mid + 1) + 1),
          ((lo + (mid - lo + 1 + j)) * (lo + (mid - lo + 1 + j)) / 12 + (lo + (mid - lo + 1 + j))) *
            base ^ (mid - lo + 1 + j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : mid + 1 + j = lo + (mid - lo + 1 + j) := by omega
        have h2 : j + (mid + 1 - lo) = mid - lo + 1 + j := by omega
        rw [h1, mul_assoc, ← pow_add, h2]
      rw [htail]
    · simp only [hlt, ↓reduceDIte]
      have h1 : d + 1 = 1 := by omega
      rw [h1, Finset.sum_range_one, Nat.add_zero, pow_zero, mul_one]

lemma polyP3ub_eq_encodePoly (base N : ℕ) :
    polyP3ub base N = encodePoly base N (fun n => n * n / 12 + n) := by
  unfold polyP3ub encodePoly
  simpa using polyP3ubAux_eq base 0 N (Nat.zero_le N)

lemma checkRange_sound {base : ℕ} (hb : 1 ≤ base) :
    ∀ len (f g : ℕ → ℕ),
      (∀ i < len, f i < base ∧ g i < base) →
      checkRange base len (encodePoly base (len - 1) f) (encodePoly base (len - 1) g) = true →
      ∀ i < len, g i ≤ f i := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro f g hfg hchk i hi
    rw [checkRange] at hchk
    by_cases hle1 : len ≤ 1
    · simp only [hle1, ↓reduceDIte] at hchk
      have hlen1 : len = 1 := by omega
      subst hlen1
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [beq_iff_eq, one_ne_zero, ↓reduceIte, decide_eq_true_eq,
        Nat.sub_self, encodePoly, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hchk
      rw [Nat.mod_eq_of_lt (hfg 0 (by omega)).1, Nat.mod_eq_of_lt (hfg 0 (by omega)).2] at hchk
      exact hchk
    · simp only [hle1, ↓reduceDIte, Bool.and_eq_true] at hchk
      set mid := len / 2
      have hmid_pos : 1 ≤ mid := by omega
      have hmid_lt : mid < len := by omega
      have hrem_lt : len - mid < len := by omega
      have hA_mod : encodePoly base (len - 1) f % base ^ mid = encodePoly base (mid - 1) f := by
        have h := encodePoly_mod_pow (N := len - 1) (k := mid - 1) hb (by omega)
          (fun m hm => (hfg m (by omega)).1)
        rwa [Nat.sub_add_cancel hmid_pos] at h
      have hC_mod : encodePoly base (len - 1) g % base ^ mid = encodePoly base (mid - 1) g := by
        have h := encodePoly_mod_pow (N := len - 1) (k := mid - 1) hb (by omega)
          (fun m hm => (hfg m (by omega)).2)
        rwa [Nat.sub_add_cancel hmid_pos] at h
      have hA_div : encodePoly base (len - 1) f / base ^ mid =
          encodePoly base (len - mid - 1) (fun j => f (mid + j)) := by
        have h := encodePoly_div_pow (N := len - 1) (k := mid) hb (by omega)
          (fun m hm => (hfg m (by omega)).1)
        have hsub : len - 1 - mid = len - mid - 1 := by omega
        rwa [hsub] at h
      have hC_div : encodePoly base (len - 1) g / base ^ mid =
          encodePoly base (len - mid - 1) (fun j => g (mid + j)) := by
        have h := encodePoly_div_pow (N := len - 1) (k := mid) hb (by omega)
          (fun m hm => (hfg m (by omega)).2)
        have hsub : len - 1 - mid = len - mid - 1 := by omega
        rwa [hsub] at h
      by_cases hilt : i < mid
      · rw [hA_mod, hC_mod] at hchk
        exact ih mid hmid_lt f g (fun j hj => hfg j (by omega)) hchk.1 i hilt
      · rw [hA_div, hC_div] at hchk
        have hres := ih (len - mid) hrem_lt (fun j => f (mid + j)) (fun j => g (mid + j))
          (fun j hj => hfg (mid + j) (by omega)) hchk.2 (i - mid) (by omega)
        have hadd : mid + (i - mid) = i := by omega
        rwa [hadd] at hres

/-- General soundness bridge: if `runFiniteMidCheck b N = true` and `D N + (N*N/12 + N) < 2^b`,
    then `distinctCount 3 n ≤ oddCount 3 n` for all `80 ≤ n ≤ N`. -/
lemma finiteMid_of_check {b N n : ℕ} (hb_pos : 1 ≤ b) (hN : 80 ≤ N)
    (hD_ub : D N + (N * N / 12 + N) < 2 ^ b)
    (hcheck : runFiniteMidCheck b N = true)
    (hn1 : 80 ≤ n) (hn2 : n ≤ N) :
    distinctCount 3 n ≤ oddCount 3 n := by
  set base := 2 ^ b
  set modMask := base ^ (N + 1)
  set half := N / 2
  have hb1 : 1 ≤ base := Nat.one_le_pow b 2 (by norm_num)
  have hb2 : 2 ≤ base := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb_pos
    simpa [base] using this
  have hD_lt : ∀ m ≤ N, D m < base := fun m hm =>
    lt_of_le_of_lt (D_mono hm) (by omega)
  have hsc_lt : ∀ S ⊆ Finset.Icc 1 N, ∀ m ≤ N, subsetCount S m < base := fun S hS m hm =>
    lt_of_le_of_lt (subsetCount_le_D hS hm) (hD_lt m hm)
  -- Helper: multiplying `encodePoly base N (subsetCount S)` by `1 + base^k` (for `k ∉ S`, `1 ≤ k ≤ N`)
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
      let pMid := prodTreeFast base modMask N 13 half
      let p7 := (pMid * (1 + base ^ 7)) % modMask
      let p711 := (p7 * (1 + base ^ 11)) % modMask
      let pHigh := 1 + (modMask - base ^ (half + 1)) / (base - 1)
      (p711 * pHigh) % modMask = encodePoly base N G_S := by
    dsimp only
    rw [prodTreeFast_eq_encodePoly hb1 (by omega) (by omega) (by omega) hsc_lt]
    rw [hmul_single (Finset.Icc 13 half) 7 (by intro x hx; simp [Finset.mem_Icc] at hx ⊢; omega)
        (by omega) (by omega) (by simp [Finset.mem_Icc])]
    rw [hmul_single (insert 7 (Finset.Icc 13 half)) 11
        (by intro x hx; simp [Finset.mem_Icc] at hx ⊢; omega)
        (by omega) (by omega) (by simp [Finset.mem_Icc])]
    rw [pHigh_eq_encodePoly hb2 (by omega)]
    let S_low : Finset ℕ := insert 11 (insert 7 (Finset.Icc 13 half))
    let S_high : Finset ℕ := Finset.Icc (half + 1) N
    have hdisj : Disjoint S_low S_high := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [S_low, S_high, Finset.mem_insert, Finset.mem_Icc] at h1 h2; omega
    have hunion : S_low ∪ S_high = Finset.Icc 1 N \ S10 := by
      ext x
      simp only [S_low, S_high, S10, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_sdiff, Finset.mem_Icc]
      omega
    have hconv_eq : ∀ m, (∑ i ∈ Finset.range (m + 1), subsetCount S_low i * subsetCount S_high (m - i)) =
        subsetCount (Finset.Icc 1 N \ S10) m := by
      intro m; rw [← hunion, subsetCount_union hdisj]
    have h := encodePoly_mul_mod (base := base) (N := N) hb1 (fun m hm => by
      rw [hconv_eq m]; exact hsc_lt _ Finset.sdiff_subset m hm)
    simp_rw [hconv_eq] at h
    rw [h]
    unfold encodePoly
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp only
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
  -- Step 4: `RS_poly = encodePoly base N (fun m => ∑ i ∈ range (m + 1), G_S i * s10GoodCnt (m - i))`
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
  -- Step 5: `A = encodePoly base N (fun m => if 2 ≤ m then D (m - 2) else 0)` and
  --         `C = encodePoly base N (fun m => RS_conv m + (m * m / 12 + m))`
  let fA (m : ℕ) : ℕ := if 2 ≤ m then D (m - 2) else 0
  let fC (m : ℕ) : ℕ := RS_conv m + (m * m / 12 + m)
  have hfA_lt : ∀ m ≤ N, fA m < base := fun m hm => by
    dsimp only [fA]; split_ifs
    · exact hD_lt (m - 2) (by omega)
    · positivity
  have hfC_lt : ∀ m ≤ N, fC m < base := fun m hm => by
    dsimp only [fC]
    have h1 := hRS_conv_le m hm
    have h2 : D m ≤ D N := D_mono hm
    have h3 : m * m / 12 + m ≤ N * N / 12 + N := by
      have hsq : m * m ≤ N * N := Nat.mul_le_mul hm hm
      have hdiv : m * m / 12 ≤ N * N / 12 := Nat.div_le_div_right hsq
      omega
    omega
  have hA_eq : (encodePoly base N D * (base * base)) % modMask = encodePoly base N fA := by
    have hsq : base * base = encodePoly base N (fun m => if m = 2 then 1 else 0) := by
      unfold encodePoly
      have hite : ∀ m, (if m = 2 then 1 else 0) * base ^ m = if m = 2 then base ^ m else 0 := by
        intro m; split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq']
      simp [show 2 < N + 1 by omega, pow_two]
    rw [hsq]
    have hconv_eq : ∀ m, (∑ i ∈ Finset.range (m + 1), D i * (if m - i = 2 then 1 else 0)) = fA m := by
      intro m
      dsimp only [fA]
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
    have h := encodePoly_mul_mod (base := base) (N := N) (f := D) (g := fun m => if m = 2 then 1 else 0)
      hb1 fun m hm => by rw [hconv_eq m]; exact hfA_lt m hm
    simpa only [hconv_eq] using h
  have hC_eq : encodePoly base N RS_conv + polyP3ub base N = encodePoly base N fC := by
    rw [polyP3ub_eq_encodePoly]
    unfold encodePoly
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by dsimp only [fC]; ring
  -- Step 6: Extract `fC n ≤ fA n` from `hcheck`!
  have hchk : checkRange base (N + 1 - 80)
      (encodePoly base N fA / base ^ 80) (encodePoly base N fC / base ^ 80) = true := by
    have h := hcheck
    unfold runFiniteMidCheck at h
    dsimp only at h
    rw [hG_eq, hpAllS10_eq, hD_poly_eq, hRS_poly_eq, hA_eq, hC_eq] at h
    exact h
  rw [encodePoly_div_pow hb1 (by omega) hfA_lt, encodePoly_div_pow hb1 (by omega) hfC_lt] at hchk
  have hsub_eq : N - 80 = N + 1 - 80 - 1 := by omega
  rw [hsub_eq] at hchk
  have hineq := checkRange_sound hb1 (N + 1 - 80) (fun j => fA (80 + j)) (fun j => fC (80 + j))
    (fun j hj => ⟨hfA_lt (80 + j) (by omega), hfC_lt (80 + j) (by omega)⟩)
    hchk (n - 80) (by omega)
  have hadd80 : 80 + (n - 80) = n := by omega
  rw [hadd80] at hineq
  dsimp only [fA, fC] at hineq
  simp only [show 2 ≤ n by omega, ↓reduceIte] at hineq
  have hRS_le := hRS_le_conv n (by omega)
  have h1 := oddCount_ge_one_add_D (by omega : 3 ≤ n)
  have h2 := distinctCount_le_one_add_p3_add_RS (by omega : 40 ≤ n)
  have hp3 := p3_le_div12_add n
  omega

/-- **Main Mid-Range Theorem:** For every `80 ≤ n < 12600`, `distinctCount 3 n ≤ oddCount 3 n`. -/
theorem oddCount_three_ge_distinctCount_three_of_80_lt_12600 {n : ℕ}
    (hn1 : 80 ≤ n) (hn2 : n < 12600) :
    distinctCount 3 n ≤ oddCount 3 n := by
  have hD_ub : D 12600 + (12600 * 12600 / 12 + 12600) < 2 ^ 351 := by
    have h1 := D_12600_lt_pow_350
    have h2 : 12600 * 12600 / 12 + 12600 < 2 ^ 350 := by decide +kernel
    have h3 : 2 ^ 350 + 2 ^ 350 = 2 ^ 351 :=
      (mul_two (2 ^ 350)).symm.trans (pow_succ 2 350).symm
    exact (Nat.add_lt_add h1 h2).trans_eq h3
  exact finiteMid_of_check (by omega) (by omega) hD_ub finiteMid_kernel_check hn1 (by omega)

end Arxiv2408_13346
