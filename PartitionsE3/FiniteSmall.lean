module

public import PartitionsE3.Lemma1
public import PartitionsE3.Lemma2
public import PartitionsE3.FiniteMid
public import PartitionsE3.FiniteSmallCheck

@[expose] public section

namespace Arxiv2408_13346

open Finset Multiset

/-!
# Finite Range $21 \le n < 80$ via Factored Kronecker Bound and Odd Witnesses

We prove `distinctCount 3 n ≤ oddCount 3 n` for all `21 ≤ n < 80` by bridging the pure-core
kernel-checked certificates in `FiniteSmallCheck.lean` (`small_witnesses_valid` and
`small_inequalities_hold`) to the mathematical definitions `distinctCount 3 n` and `oddCount 3 n`.
-/

/-! ### Part 1: Elementary Upper Bound `D 80 < 2 ^ 26` -/

private lemma prod_one_add_pow_eq_sum_powerset_small (S : Finset ℕ) (x : ℚ) :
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

private lemma D_mul_pow_le_prod_small (N : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    (D N : ℚ) * x ^ N ≤ ∏ k ∈ Finset.Icc 1 N, (1 + x ^ k) := by
  rw [prod_one_add_pow_eq_sum_powerset_small, ← subsetCount_Icc_eq_D (le_rfl : N ≤ N)]
  unfold subsetCount
  calc (((Finset.Icc 1 N).powerset.filter fun A => A.sum id = N).card : ℚ) * x ^ N
      = ∑ _A ∈ (Finset.Icc 1 N).powerset.filter (fun A => A.sum id = N), x ^ N := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ A ∈ (Finset.Icc 1 N).powerset.filter (fun A => A.sum id = N), x ^ (A.sum id) :=
        Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
    _ ≤ ∑ A ∈ (Finset.Icc 1 N).powerset, x ^ (A.sum id) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => pow_nonneg hx _)

private def smallBlockUList : List ℕ :=
  [900, 532, 314, 186, 110, 65, 39, 23, 14, 8, 5, 3, 2, 1, 1, 1]

private def smallBlockU (j : Fin 16) : ℕ := smallBlockUList.getD j.val 0

private lemma smallBlockU_spec :
    ∀ j : Fin 16, 9 ^ (5 * j.val + 1) * 1000 ≤ smallBlockU j * 10 ^ (5 * j.val + 1) := by
  decide +kernel

private lemma final_D80_bound_nat :
    (∏ j : Fin 16, (1000 + smallBlockU j) ^ 5) * 10 ^ 80 <
      2 ^ 26 * 1000 ^ 80 * 9 ^ 80 := by
  have hprod : ∏ j : Fin 16, (1000 + smallBlockU j) ^ 5 =
      smallBlockUList.foldl (fun acc u => acc * (1000 + u) ^ 5) 1 := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
    decide +kernel
  rw [hprod]
  decide +kernel

private lemma prod_nonneg_rat_small {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_rat_small {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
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
      (prod_nonneg_rat_small s f fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Elementary upper bound: `D 80 < 2 ^ 26`. -/
lemma D_80_lt_pow_26 : D 80 < 2 ^ 26 := by
  let x : ℚ := 9 / 10
  have hx0 : 0 ≤ x := by norm_num [x]
  have hx1 : x ≤ 1 := by norm_num [x]
  have hmarkov := D_mul_pow_le_prod_small 80 hx0
  have hblocks : Finset.Icc 1 80 =
      (Finset.univ : Finset (Fin 16)).biUnion fun j => Finset.Icc (5 * j.val + 1) (5 * j.val + 5) := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨⟨(k - 1) / 5, by omega⟩, by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨j, h1, h2⟩
      have := j.isLt; omega
  have hblocks_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 16)))
      (fun j : Fin 16 => Finset.Icc (5 * j.val + 1) (5 * j.val + 5)) := by
    intro j1 _ j2 _ hne
    exact Finset.disjoint_left.mpr fun k h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2
      exact hne (Fin.ext (by omega))
  have hprod_le : ∏ k ∈ Finset.Icc 1 80, (1 + x ^ k) ≤
      ∏ j : Fin 16, ((1000 + (smallBlockU j : ℚ)) / 1000) ^ 5 := by
    rw [hblocks, Finset.prod_biUnion hblocks_disj]
    refine prod_le_prod_rat_small _ _ _
      (fun j _ => prod_nonneg_rat_small _ _ fun k _ => by positivity) fun j _ => ?_
    have hcard_j : (Finset.Icc (5 * j.val + 1) (5 * j.val + 5)).card = 5 := by
      simp [Nat.card_Icc]
    calc ∏ k ∈ Finset.Icc (5 * j.val + 1) (5 * j.val + 5), (1 + x ^ k)
        ≤ ∏ _k ∈ Finset.Icc (5 * j.val + 1) (5 * j.val + 5), ((1000 + (smallBlockU j : ℚ)) / 1000) := by
          refine prod_le_prod_rat_small _ _ _ (fun k _ => by positivity) fun k hk => ?_
          have hk1 : 5 * j.val + 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hpow_le : x ^ k ≤ x ^ (5 * j.val + 1) := pow_le_pow_of_le_one hx0 hx1 hk1
          have hu : x ^ (5 * j.val + 1) ≤ (smallBlockU j : ℚ) / 1000 := by
            have hnat : (9 ^ (5 * j.val + 1) * 1000 : ℚ) ≤ (smallBlockU j : ℚ) * 10 ^ (5 * j.val + 1) := by
              exact_mod_cast smallBlockU_spec j
            have h10 : (0 : ℚ) < 10 ^ (5 * j.val + 1) := by positivity
            dsimp only [x]
            rw [div_pow, div_le_div_iff₀ h10 (by norm_num : (0 : ℚ) < 1000)]
            linarith
          linarith
      _ = ((1000 + (smallBlockU j : ℚ)) / 1000) ^ 5 := by rw [Finset.prod_const, hcard_j]
  have hcomb : (D 80 : ℚ) * ((9 : ℚ) / 10) ^ 80 ≤
      ∏ j : Fin 16, ((1000 + (smallBlockU j : ℚ)) / 1000) ^ 5 :=
    le_trans hmarkov hprod_le
  have hprod_eq : ∏ j : Fin 16, ((1000 + (smallBlockU j : ℚ)) / 1000) ^ 5 =
      ((∏ j : Fin 16, (1000 + smallBlockU j) ^ 5 : ℕ) : ℚ) / (1000 : ℚ) ^ 80 := by
    have h1 : ∏ j : Fin 16, ((1000 + (smallBlockU j : ℚ)) / 1000) ^ 5 =
        (∏ j : Fin 16, (1000 + (smallBlockU j : ℚ)) ^ 5) / (∏ _j : Fin 16, (1000 : ℚ) ^ 5) := by
      simp_rw [div_pow, Finset.prod_div_distrib]
    rw [h1]
    congr 1
    · push_cast; rfl
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [hprod_eq, div_pow] at hcomb
  have hfinal_q : (((∏ j : Fin 16, (1000 + smallBlockU j) ^ 5 : ℕ) : ℚ) * (10 : ℚ) ^ 80) <
      ((2 ^ 26 : ℕ) : ℚ) * (1000 : ℚ) ^ 80 * (9 : ℚ) ^ 80 := by
    have h := final_D80_bound_nat
    exact_mod_cast h
  have hD_lt_q : (D 80 : ℚ) < ((2 ^ 26 : ℕ) : ℚ) := by
    have hden : (0 : ℚ) < 1000 ^ 80 * 10 ^ 80 := by positivity
    have h' := mul_le_mul_of_nonneg_right hcomb (le_of_lt hden)
    have h10 : (10 : ℚ) ^ 80 ≠ 0 := by positivity
    have h1000 : (1000 : ℚ) ^ 80 ≠ 0 := by positivity
    have hL : (D 80 : ℚ) * (9 ^ 80 / 10 ^ 80) * (1000 ^ 80 * 10 ^ 80) =
        (D 80 : ℚ) * (1000 ^ 80 * 9 ^ 80) := by
      calc (D 80 : ℚ) * (9 ^ 80 / 10 ^ 80) * (1000 ^ 80 * 10 ^ 80)
          = (D 80 : ℚ) * 1000 ^ 80 * (9 ^ 80 / 10 ^ 80 * 10 ^ 80) := by ring
        _ = (D 80 : ℚ) * 1000 ^ 80 * 9 ^ 80 := by rw [div_mul_cancel₀ _ h10]
        _ = (D 80 : ℚ) * (1000 ^ 80 * 9 ^ 80) := by ring
    have hR : (((∏ j : Fin 16, (1000 + smallBlockU j) ^ 5 : ℕ) : ℚ) / 1000 ^ 80) *
        (1000 ^ 80 * 10 ^ 80) =
        ((∏ j : Fin 16, (1000 + smallBlockU j) ^ 5 : ℕ) : ℚ) * 10 ^ 80 := by
      calc (((∏ j : Fin 16, (1000 + smallBlockU j) ^ 5 : ℕ) : ℚ) / 1000 ^ 80) *
            (1000 ^ 80 * 10 ^ 80)
          = (((∏ j : Fin 16, (1000 + smallBlockU j) ^ 5 : ℕ) : ℚ) / 1000 ^ 80 * 1000 ^ 80) *
            10 ^ 80 := by ring
        _ = ((∏ j : Fin 16, (1000 + smallBlockU j) ^ 5 : ℕ) : ℚ) * 10 ^ 80 := by
            rw [div_mul_cancel₀ _ h1000]
    rw [hL, hR] at h'
    have hlt : (D 80 : ℚ) * (1000 ^ 80 * 9 ^ 80) <
        ((2 ^ 26 : ℕ) : ℚ) * (1000 ^ 80 * 9 ^ 80) := by linarith
    exact lt_of_mul_lt_mul_right hlt (by positivity)
  exact_mod_cast hD_lt_q

lemma D_lt_pow_26 {m : ℕ} (hm : m ≤ 80) : D m < 2 ^ 26 :=
  lt_of_le_of_lt (D_mono hm) D_80_lt_pow_26

/-! ### Part 2: Exact Counts `exactP3Small` and `exactDLe3Small` -/

private lemma foldl_add_eq_sum_range (k : ℕ) (f : ℕ → ℕ) (init : ℕ) :
    (List.range k).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range k, f i := by
  induction k generalizing init with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ]
    omega

/-- `p3 n ≤ exactP3Small n` for every `n`. -/
lemma p3_le_exactP3Small (n : ℕ) : p3 n ≤ exactP3Small n := by
  unfold p3 exactP3Small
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
  have hTcard : T.card = (List.range (n / 3)).foldl (fun acc i =>
      let a := i + 1; let hi := (n - a) / 2
      acc + (if a ≤ hi then hi + 1 - a else 0)) 0 := by
    rw [foldl_add_eq_sum_range, zero_add]
    dsimp only [T]
    rw [Finset.card_sigma]
    have hIcc : Finset.Icc 1 (n / 3) = (Finset.range (n / 3)).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨x - 1, by omega, by omega⟩, fun ⟨i, hi, heq⟩ => by omega⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.card_Icc]
    split_ifs <;> omega
  exact le_trans hinj (le_of_eq hTcard)

/-- `exactDLe3Small n` is at most the number of distinct-part partitions of `n` with `≤ 3` parts. -/
lemma exactDLe3Small_le_card_distincts_le_three {n : ℕ} (hn : 1 ≤ n) :
    exactDLe3Small n ≤ ((Nat.Partition.distincts n).filter fun p => p.parts.card ≤ 3).card := by
  let D1 := (Nat.Partition.distincts n).filter fun p => p.parts.card = 1
  let D2 := (Nat.Partition.distincts n).filter fun p => p.parts.card = 2
  let D3 := (Nat.Partition.distincts n).filter fun p => p.parts.card = 3
  have hsub : D1 ∪ D2 ∪ D3 ⊆ (Nat.Partition.distincts n).filter fun p => p.parts.card ≤ 3 := by
    intro p hp
    simp only [D1, D2, D3, Finset.mem_union, Finset.mem_filter] at hp ⊢
    rcases hp with (⟨h, hc⟩ | ⟨h, hc⟩) | ⟨h, hc⟩ <;> exact ⟨h, by omega⟩
  have hd12 : Disjoint D1 D2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd123 : Disjoint (D1 ∪ D2) D3 := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [D1, D2, D3, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega
  have hcard_union : D1.card + D2.card + D3.card ≤
      ((Nat.Partition.distincts n).filter fun p => p.parts.card ≤ 3).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12] at this
    exact this
  -- 1 ≤ D1.card
  have hD1 : 1 ≤ D1.card := by
    let p1 : Nat.Partition n :=
      { parts := {n}
        parts_pos := fun {x} hx => by simp at hx; omega
        parts_sum := by simp }
    have hp1 : p1 ∈ D1 := by
      simp [D1, Nat.Partition.distincts, p1]
    exact Finset.card_pos.mpr ⟨p1, hp1⟩
  -- (n - 1) / 2 ≤ D2.card
  have hD2 : (n - 1) / 2 ≤ D2.card := by
    have hcard_I : (Finset.Icc 1 ((n - 1) / 2)).card = (n - 1) / 2 := by simp [Nat.card_Icc]
    rw [← hcard_I]
    refine Finset.card_le_card_of_injOn
      (fun a =>
        if h : 1 ≤ a ∧ a < n - a then
          ({ parts := a ::ₘ (n - a) ::ₘ 0
             parts_pos := fun {x} hx => by
               simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
               rcases hx with rfl | rfl <;> omega
             parts_sum := by simp; omega } : Nat.Partition n)
        else Nat.Partition.indiscrete n) ?_ ?_
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_Icc] at ha
      have hcond : 1 ≤ a ∧ a < n - a := by omega
      rw [Finset.mem_coe]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      simp only [D2, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simp⟩
      simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false,
        Multiset.nodup_zero, and_true]
      exact ⟨ne_of_lt hcond.2, not_false⟩
    · intro a1 ha1 a2 ha2 heq
      rw [Finset.mem_coe, Finset.mem_Icc] at ha1 ha2
      have hc1 : 1 ≤ a1 ∧ a1 < n - a1 := by omega
      have hc2 : 1 ≤ a2 ∧ a2 < n - a2 := by omega
      dsimp only at heq
      rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc2)] at heq
      have hparts : (a1 ::ₘ (n - a1) ::ₘ 0 : Multiset ℕ) = a2 ::ₘ (n - a2) ::ₘ 0 :=
        congrArg Nat.Partition.parts heq
      have hmem : a1 ∈ (a2 ::ₘ (n - a2) ::ₘ 0 : Multiset ℕ) := by
        rw [← hparts]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rcases hmem with h | h
      · exact h
      · have hmem2 : a2 ∈ (a1 ::ₘ (n - a1) ::ₘ 0 : Multiset ℕ) := by
          rw [hparts]; simp
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem2
        omega
  -- c3 ≤ D3.card
  let T3 := (Finset.Icc 1 (n / 3)).sigma fun a => Finset.Icc (a + 1) ((n - a - 1) / 2)
  have hD3 : T3.card ≤ D3.card := by
    refine Finset.card_le_card_of_injOn
      (fun ab =>
        let a := ab.1; let b := ab.2
        if h : 1 ≤ a ∧ a < b ∧ b < n - a - b then
          ({ parts := a ::ₘ b ::ₘ (n - a - b) ::ₘ 0
             parts_pos := fun {x} hx => by
               simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
               rcases hx with rfl | rfl | rfl <;> omega
             parts_sum := by simp; omega } : Nat.Partition n)
        else Nat.Partition.indiscrete n) ?_ ?_
    · intro ⟨a, b⟩ hab
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hab
      dsimp only at hab ⊢
      have hcond : 1 ≤ a ∧ a < b ∧ b < n - a - b := by omega
      rw [Finset.mem_coe, dite_eq_left_of_eq_true (eq_true hcond)]
      simp only [D3, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simp⟩
      simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false,
        Multiset.nodup_zero, and_true]
      exact ⟨by omega, by omega, not_false⟩
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at h1 h2
      dsimp only at h1 h2 heq
      have hc1 : 1 ≤ a1 ∧ a1 < b1 ∧ b1 < n - a1 - b1 := by omega
      have hc2 : 1 ≤ a2 ∧ a2 < b2 ∧ b2 < n - a2 - b2 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc2)] at heq
      have hparts : (a1 ::ₘ b1 ::ₘ (n - a1 - b1) ::ₘ 0 : Multiset ℕ) =
          a2 ::ₘ b2 ::ₘ (n - a2 - b2) ::ₘ 0 := congrArg Nat.Partition.parts heq
      have h1_in : a1 ∈ (a2 ::ₘ b2 ::ₘ (n - a2 - b2) ::ₘ 0 : Multiset ℕ) := by rw [← hparts]; simp
      have h2_in : a2 ∈ (a1 ::ₘ b1 ::ₘ (n - a1 - b1) ::ₘ 0 : Multiset ℕ) := by rw [hparts]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1_in h2_in
      have ha : a1 = a2 := by
        rcases h1_in with h1' | h1' | h1' <;> rcases h2_in with h2' | h2' | h2' <;> omega
      subst ha
      have hparts' : (b1 ::ₘ (n - a1 - b1) ::ₘ 0 : Multiset ℕ) = b2 ::ₘ (n - a1 - b2) ::ₘ 0 :=
        Multiset.cons_inj_right a1 |>.mp hparts
      have hb1_in : b1 ∈ (b2 ::ₘ (n - a1 - b2) ::ₘ 0 : Multiset ℕ) := by rw [← hparts']; simp
      have hb2_in : b2 ∈ (b1 ::ₘ (n - a1 - b1) ::ₘ 0 : Multiset ℕ) := by rw [hparts']; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hb1_in hb2_in
      have hb : b1 = b2 := by
        rcases hb1_in with h1' | h1' <;> rcases hb2_in with h2' | h2' <;> omega
      subst hb; rfl
  have hT3card : T3.card = (List.range (n / 3)).foldl (fun acc i =>
      let a := i + 1; let hi := (n - a - 1) / 2
      acc + (if a + 1 ≤ hi then hi - a else 0)) 0 := by
    rw [foldl_add_eq_sum_range, zero_add]
    dsimp only [T3]
    rw [Finset.card_sigma]
    have hIcc : Finset.Icc 1 (n / 3) = (Finset.range (n / 3)).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨x - 1, by omega, by omega⟩, fun ⟨i, hi, heq⟩ => by omega⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.card_Icc]
    split_ifs <;> omega
  unfold exactDLe3Small
  dsimp only
  rw [← hT3card]
  omega

/-! ### Part 3: Kronecker DP Foldl Soundness (`dpD80`, `gBase`, `pT`) -/

private lemma encodePoly_add_mul_pow_mod {base N x : ℕ} {f : ℕ → ℕ}
    (hb : 1 ≤ base) (hx : 1 ≤ x)
    (hbound : ∀ m ≤ N, f m + (if x ≤ m then f (m - x) else 0) < base) :
    (encodePoly base N f + encodePoly base N f * base ^ x) % base ^ (N + 1) =
      encodePoly base N (fun m => f m + (if x ≤ m then f (m - x) else 0)) := by
  let g : ℕ → ℕ := fun m => if m = 0 then 1 else if m = x then 1 else 0
  have hmul : encodePoly base N f + encodePoly base N f * base ^ x =
      encodePoly base N f * (1 + base ^ x) := by ring
  rw [hmul]
  by_cases hxN : x ≤ N
  · have hg : encodePoly base N g = 1 + base ^ x := by
      unfold encodePoly
      have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hx_mem : x ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hsum : ∑ m ∈ Finset.range (N + 1), g m * base ^ m =
          ∑ m ∈ ({0, x} : Finset ℕ), g m * base ^ m := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> assumption
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [g, hm.1, hm.2]
      rw [hsum, Finset.sum_pair (by omega : (0 : ℕ) ≠ x)]
      simp [g, show x ≠ 0 by omega]
    rw [← hg]
    have hconv_eq : ∀ m ≤ N, (∑ i ∈ Finset.range (m + 1), f i * g (m - i)) =
        f m + (if x ≤ m then f (m - x) else 0) := by
      intro m _
      have hfilt : ∀ i ∈ Finset.range (m + 1),
          f i * g (m - i) = (if i = m then f m else 0) + (if x ≤ m ∧ i = m - x then f (m - x) else 0) := by
        intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases h1 : i = m
        · rw [h1]; simp [g, show ¬(x ≤ m ∧ m = m - x) by omega]
        · by_cases h2 : x ≤ m ∧ i = m - x
          · rw [h2.2]
            simp only [g, h2.1, true_and, ↓reduceIte, show m - (m - x) = x by omega,
              show x ≠ 0 by omega, show m - x ≠ m by omega, mul_one, zero_add]
          · have hne0 : m - i ≠ 0 := by omega
            have hnex : m - i ≠ x := by omega
            simp [g, h1, h2, hne0, hnex]
      rw [Finset.sum_congr rfl hfilt, Finset.sum_add_distrib]
      have hs1 : ∑ i ∈ Finset.range (m + 1), (if i = m then f m else 0) = f m := by
        rw [Finset.sum_ite_eq' (Finset.range (m + 1)) m (fun _ => f m)]
        simp
      have hs2 : ∑ i ∈ Finset.range (m + 1), (if x ≤ m ∧ i = m - x then f (m - x) else 0) =
          if x ≤ m then f (m - x) else 0 := by
        by_cases hxm : x ≤ m
        · simp only [hxm, true_and, ↓reduceIte]
          rw [Finset.sum_ite_eq' (Finset.range (m + 1)) (m - x) (fun _ => f (m - x))]
          simp [Finset.mem_range]
        · simp [hxm]
      rw [hs1, hs2]
    rw [encodePoly_mul_mod hb (fun m hm => by rw [hconv_eq m hm]; exact hbound m hm)]
    unfold encodePoly
    exact Finset.sum_congr rfl fun m hm => by
      dsimp only; rw [hconv_eq m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  · -- x > N: base ^ (N + 1) ∣ base ^ x, so `acc * base ^ x ≡ 0`
    have hdvd : base ^ (N + 1) ∣ base ^ x := pow_dvd_pow base (by omega)
    rcases hdvd with ⟨q, hq⟩
    have hmul' : encodePoly base N f * (1 + base ^ x) =
        encodePoly base N f + base ^ (N + 1) * (encodePoly base N f * q) := by
      rw [hq]; ring
    rw [hmul', Nat.add_mul_mod_self_left]
    have hlt : ∀ m ≤ N, f m < base := fun m hm => lt_of_le_of_lt (Nat.le_add_right _ _) (hbound m hm)
    rw [Nat.mod_eq_of_lt (encodePoly_lt hb hlt)]
    unfold encodePoly
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp [show ¬(x ≤ m) by omega]

private lemma subsetCount_insert_eq {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) (hxpos : 1 ≤ x) (m : ℕ) :
    subsetCount (insert x S) m = subsetCount S m + if x ≤ m then subsetCount S (m - x) else 0 := by
  unfold subsetCount
  rw [Finset.powerset_insert, Finset.filter_union]
  have hdisj : Disjoint (S.powerset.filter fun A => A.sum id = m)
      ((S.powerset.image (insert x)).filter fun A => A.sum id = m) :=
    Finset.disjoint_left.mpr fun A h1 h2 => by
      have hA1 : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨B, _, rfl⟩
      exact hx (hA1 (Finset.mem_insert_self x B))
  rw [Finset.card_union_of_disjoint hdisj]
  congr 1
  by_cases hxm : x ≤ m
  · simp only [hxm, ↓reduceIte]
    refine Finset.card_bij (fun A _ => A.erase x) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_image] at hA
      rcases hA with ⟨⟨B, hB, rfl⟩, hsum⟩
      have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
      rw [Finset.erase_insert hxB, Finset.mem_filter]
      refine ⟨hB, ?_⟩
      rw [Finset.sum_insert hxB] at hsum
      simp only [id_eq] at hsum ⊢
      omega
    · intro A1 hA1 A2 hA2 heq
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hA1).1 with ⟨B1, hB1, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hA2).1 with ⟨B2, hB2, rfl⟩
      have hx1 : x ∉ B1 := fun h => hx (Finset.mem_powerset.mp hB1 h)
      have hx2 : x ∉ B2 := fun h => hx (Finset.mem_powerset.mp hB2 h)
      rw [Finset.erase_insert hx1, Finset.erase_insert hx2] at heq
      rw [heq]
    · intro B hB
      rw [Finset.mem_filter] at hB
      have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB.1 h)
      refine ⟨insert x B, ?_, Finset.erase_insert hxB⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨B, hB.1, rfl⟩, ?_⟩
      rw [Finset.sum_insert hxB, id_eq, hB.2]
      omega
  · simp only [hxm, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hsum
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
    rw [Finset.sum_insert hxB] at hsum
    simp only [id_eq] at hsum
    have := Nat.zero_le (B.sum id)
    omega

private def shiftSubsetCount (s0 : ℕ) (S : Finset ℕ) (m : ℕ) : ℕ :=
  if s0 ≤ m then subsetCount S (m - s0) else 0

private lemma shiftSubsetCount_insert {s0 : ℕ} {S : Finset ℕ} {x : ℕ}
    (hx : x ∉ S) (hxpos : 1 ≤ x) (m : ℕ) :
    shiftSubsetCount s0 (insert x S) m =
      shiftSubsetCount s0 S m + if x ≤ m then shiftSubsetCount s0 S (m - x) else 0 := by
  unfold shiftSubsetCount
  by_cases hs : s0 ≤ m
  · simp only [hs, ↓reduceIte]
    rw [subsetCount_insert_eq hx hxpos (m - s0)]
    congr 1
    by_cases hxm : x ≤ m
    · simp only [hxm, ↓reduceIte]
      by_cases h1 : x ≤ m - s0
      · simp only [h1, ↓reduceIte, show s0 ≤ m - x by omega]
        congr 1; omega
      · simp only [h1, ↓reduceIte, show ¬(s0 ≤ m - x) by omega]
    · simp only [hxm, ↓reduceIte, show ¬(x ≤ m - s0) by omega]
  · simp only [hs, ↓reduceIte, zero_add]
    by_cases hxm : x ≤ m
    · simp only [hxm, ↓reduceIte, show ¬(s0 ≤ m - x) by omega]
    · simp only [hxm, ↓reduceIte]

private lemma encodePoly_shiftSubsetCount_empty {base N s0 : ℕ} (hs0 : s0 ≤ N) :
    encodePoly base N (shiftSubsetCount s0 ∅) = base ^ s0 := by
  unfold encodePoly
  have hmem : s0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hsingle : ∀ m ∈ Finset.range (N + 1),
      shiftSubsetCount s0 ∅ m * base ^ m = if m = s0 then base ^ s0 else 0 := by
    intro m _
    unfold shiftSubsetCount subsetCount
    by_cases heq : m = s0
    · subst heq
      have h1 : (∅ : Finset ℕ).powerset.filter (fun A => A.sum id = 0) = {∅} := by
        ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; simp⟩⟩
      simp only [le_refl, ↓reduceIte, Nat.sub_self]
      rw [h1]; simp
    · simp only [heq, ↓reduceIte]
      split_ifs with hle
      · have hne : m - s0 ≠ 0 := by omega
        have hempty : (∅ : Finset ℕ).powerset.filter (fun A => A.sum id = m - s0) = ∅ := by
          ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
            Finset.notMem_empty, iff_false, not_and]
          intro hA; rw [hA]; simp [hne.symm]
        rw [hempty]; simp
      · simp
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' (Finset.range (N + 1)) s0 (fun _ => base ^ s0)]
  simp [hmem]

private lemma foldl_kron_shift {base N s0 : ℕ} (hb : 1 ≤ base) (L : List ℕ) (S : Finset ℕ)
    (hL_nodup : L.Nodup) (hL_pos : ∀ x ∈ L, 1 ≤ x) (hdisj : Disjoint S L.toFinset)
    (hbound : ∀ m ≤ N, shiftSubsetCount s0 (S ∪ L.toFinset) m < base) :
    L.foldl (fun acc x => (acc + acc * base ^ x) % base ^ (N + 1))
      (encodePoly base N (shiftSubsetCount s0 S)) =
      encodePoly base N (shiftSubsetCount s0 (S ∪ L.toFinset)) := by
  induction L generalizing S with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldl_cons]
    have hx_not_rest : x ∉ rest := (List.nodup_cons.mp hL_nodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hL_nodup).2
    have hx_pos : 1 ≤ x := hL_pos x (List.mem_cons_self ..)
    have hrest_pos : ∀ y ∈ rest, 1 ≤ y := fun y hy => hL_pos y (List.mem_cons_of_mem x hy)
    have hx_not_S : x ∉ S := fun hxS =>
      Finset.disjoint_left.mp hdisj hxS (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hdisj' : Disjoint (insert x S) rest.toFinset :=
      Finset.disjoint_left.mpr fun y hy1 hy2 => by
        rcases Finset.mem_insert.mp hy1 with rfl | hyS
        · exact hx_not_rest (List.mem_toFinset.mp hy2)
        · exact Finset.disjoint_left.mp hdisj hyS
            (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hy2)))
    have hunion_eq : insert x S ∪ rest.toFinset = S ∪ (x :: rest).toFinset := by
      ext y; simp [List.toFinset_cons]
    have hbound_step : ∀ m ≤ N,
        shiftSubsetCount s0 S m + (if x ≤ m then shiftSubsetCount s0 S (m - x) else 0) < base := by
      intro m hm
      rw [← shiftSubsetCount_insert hx_not_S hx_pos m]
      have hsub : insert x S ⊆ S ∪ (x :: rest).toFinset := by
        rw [← hunion_eq]; exact Finset.subset_union_left
      have hle : shiftSubsetCount s0 (insert x S) m ≤ shiftSubsetCount s0 (S ∪ (x :: rest).toFinset) m := by
        unfold shiftSubsetCount subsetCount
        split_ifs
        · refine Finset.card_le_card fun A hA => ?_
          rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
          exact ⟨Finset.Subset.trans hA.1 hsub, hA.2⟩
        · exact le_rfl
      exact lt_of_le_of_lt hle (hbound m hm)
    rw [encodePoly_add_mul_pow_mod hb hx_pos hbound_step]
    have hfn_eq : (fun m => shiftSubsetCount s0 S m + if x ≤ m then shiftSubsetCount s0 S (m - x) else 0) =
        shiftSubsetCount s0 (insert x S) := by
      funext m; exact (shiftSubsetCount_insert hx_not_S hx_pos m).symm
    rw [hfn_eq, ih (insert x S) hrest_nodup hrest_pos hdisj' (by rw [hunion_eq]; exact hbound), hunion_eq]

/-- `dpD80` encodes `D 0 .. D 80` in base `2 ^ 26`. -/
lemma dpD80_eq_encodePoly :
    dpD80 = encodePoly (2 ^ 26) 80 D := by
  have hgen : ∀ base : ℕ, 1 ≤ base → (∀ m ≤ 80, D m < base) →
      (List.range 80).foldl (fun acc i => (acc + acc * base ^ (i + 1)) % base ^ 81) 1 =
        encodePoly base 80 D := by
    intro base hb hD
    let L := (List.range 80).map (· + 1)
    have hfold_map : (List.range 80).foldl (fun acc i => (acc + acc * base ^ (i + 1)) % base ^ 81) 1 =
        L.foldl (fun acc x => (acc + acc * base ^ x) % base ^ (80 + 1)) 1 := by
      simp [L, List.foldl_map]
    rw [hfold_map]
    have hinit : (1 : ℕ) = encodePoly base 80 (shiftSubsetCount 0 ∅) := by
      rw [encodePoly_shiftSubsetCount_empty (by omega), pow_zero]
    have hL_nodup : L.Nodup :=
      List.Nodup.map (fun _ _ h => by omega) List.nodup_range
    have hL_pos : ∀ x ∈ L, 1 ≤ x := by
      intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; omega
    have hL_finset : L.toFinset = Finset.Icc 1 80 := by
      ext x; simp only [L, List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨i, hi, heq⟩ => by omega, fun ⟨h1, h2⟩ => ⟨x - 1, by omega, by omega⟩⟩
    have hbound : ∀ m ≤ 80, shiftSubsetCount 0 (∅ ∪ L.toFinset) m < base := by
      intro m hm
      rw [Finset.empty_union, hL_finset]
      unfold shiftSubsetCount
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, subsetCount_Icc_eq_D hm]
      exact hD m hm
    have hstep := foldl_kron_shift (N := 80) hb L ∅ hL_nodup hL_pos (Finset.disjoint_empty_left _) hbound
    rw [← hinit] at hstep
    rw [hstep]
    unfold encodePoly
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm80 : m ≤ 80 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Finset.empty_union, hL_finset]
    unfold shiftSubsetCount
    simp [subsetCount_Icc_eq_D hm80]
  unfold dpD80
  exact hgen (2 ^ 26) Nat.one_le_two_pow (fun m hm => D_lt_pow_26 hm)

lemma dpD80_coeff {n : ℕ} (hn : n ≤ 80) :
    (dpD80 / (2 ^ 26) ^ n) % (2 ^ 26) = D n := by
  have hgen : ∀ base : ℕ, 1 ≤ base → (∀ m ≤ 80, D m < base) →
      (encodePoly base 80 D / base ^ n) % base = D n := by
    intro base hb hD
    rw [encodePoly_div_pow hb hn hD]
    have hmod := encodePoly_mod_pow (base := base) (N := 80 - n) (k := 0)
      (f := fun j => D (n + j)) hb (Nat.zero_le _) (fun m hm => hD (n + m) (by omega))
    simpa [encodePoly, pow_one] using hmod
  rw [dpD80_eq_encodePoly]
  exact hgen (2 ^ 26) Nat.one_le_two_pow (fun m hm => D_lt_pow_26 hm)

/-! ### Part 4: Pair-Product Collision & `computeUBS11Fast` Soundness -/

def S11Finset : Finset ℕ := S11List.toFinset
def T10Finset : Finset ℕ := T10List.toFinset

/-- Convert an 11-bit mask `mask` to the corresponding subset of `S11Finset`. -/
def maskToFinset (mask : ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin 11)).filter fun i => (mask &&& (1 <<< i.val)) != 0).image
    fun i => S11List.getD i.val 0

/-- Convert a subset `B ⊆ S11Finset` to its 11-bit mask `< 2048`. -/
def finsetToMask (B : Finset ℕ) : ℕ :=
  ∑ i ∈ (Finset.univ : Finset (Fin 11)).filter (fun i => S11List.getD i.val 0 ∈ B), (1 <<< i.val)

private lemma S11List_getD_inj : ∀ i j : Fin 11, S11List.getD i.val 0 = S11List.getD j.val 0 → i = j := by
  decide +kernel

private lemma S11Finset_eq_image :
    S11Finset = (Finset.univ : Finset (Fin 11)).image (fun i => S11List.getD i.val 0) := by
  decide +kernel

private lemma maskToFinset_subset_S11 (mask : ℕ) : maskToFinset mask ⊆ S11Finset := by
  rw [S11Finset_eq_image]
  exact Finset.image_subset_image (Finset.filter_subset _ _)

private lemma maskSumLen11Aux_eq (mask : ℕ) : ∀ (L : List ℕ) (i s l : ℕ),
    maskSumLen11Aux mask i L s l =
      (s + ∑ j ∈ (Finset.range L.length).filter (fun j => (mask &&& (1 <<< (i + j))) != 0), L.getD j 0,
       l + ((Finset.range L.length).filter (fun j => (mask &&& (1 <<< (i + j))) != 0)).card) := by
  intro L
  induction L with
  | nil => intro i s l; simp [maskSumLen11Aux]
  | cons x rest ih =>
    intro i s l
    unfold maskSumLen11Aux
    have hbij : ((Finset.range (rest.length + 1)).filter (fun j => (mask &&& (1 <<< (i + j))) != 0)) =
        (if (mask &&& (1 <<< i)) != 0 then {0} else ∅) ∪
        (((Finset.range rest.length).filter (fun j => (mask &&& (1 <<< (i + 1 + j))) != 0)).image (· + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases j with
      | zero =>
        simp only [Nat.add_zero, Nat.zero_lt_succ, true_and, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, exists_false, or_false]
        split_ifs with h <;> simp [h]
      | succ j =>
        have hnot0 : (j + 1) ∉ (if (mask &&& (1 <<< i)) != 0 then ({0} : Finset ℕ) else ∅) := by
          split_ifs <;> simp
        simp only [hnot0, false_or, Nat.add_right_cancel_iff, exists_eq_right]
        have hidx : i + (j + 1) = i + 1 + j := by omega
        rw [hidx]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
    have hdisj : Disjoint (if (mask &&& (1 <<< i)) != 0 then ({0} : Finset ℕ) else ∅)
        (((Finset.range rest.length).filter (fun j => (mask &&& (1 <<< (i + 1 + j))) != 0)).image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      split_ifs at ha <;> simp at ha
    have hinj : Function.Injective (fun j : ℕ => j + 1) := fun _ _ h => Nat.succ.inj h
    by_cases hbit : ((mask &&& (1 <<< i)) != 0) = true
    · simp only [hbit, ↓reduceIte]
      rw [ih (i + 1) (s + x) (l + 1)]
      rw [List.length_cons, hbij, if_pos hbit,
          Finset.sum_union (by simpa [hbit] using hdisj),
          Finset.card_union_of_disjoint (by simpa [hbit] using hdisj),
          Finset.sum_singleton, Finset.card_singleton,
          Finset.sum_image (fun a _ b _ h => hinj h), Finset.card_image_of_injective _ hinj]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact Prod.ext (by omega) (by omega)
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) s l]
      rw [List.length_cons, hbij, if_neg hbit, Finset.empty_union,
          Finset.sum_image (fun a _ b _ h => hinj h), Finset.card_image_of_injective _ hinj]
      simp only [List.getD_cons_succ]

private lemma maskSumLen11_eq :
    ∀ m : Fin 2048,
      (maskSumLen11 m.val).1 = (maskToFinset m.val).sum id ∧
      (maskSumLen11 m.val).2 = (maskToFinset m.val).card := by
  intro ⟨m, _⟩
  unfold maskSumLen11 maskToFinset
  rw [maskSumLen11Aux_eq m S11List 0 0 0]
  have hlen : S11List.length = 11 := rfl
  rw [hlen, Finset.sum_image (fun a _ b _ h => S11List_getD_inj a b h),
      Finset.card_image_of_injective _ (fun a b h => S11List_getD_inj a b h)]
  have hsum : ∑ j ∈ (Finset.range 11).filter (fun j => (m &&& (1 <<< (0 + j))) != 0), S11List.getD j 0 =
      ∑ i ∈ (Finset.univ : Finset (Fin 11)).filter (fun i => (m &&& (1 <<< i.val)) != 0),
        id (S11List.getD i.val 0) := by
    symm
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, Nat.zero_add] at hi ⊢
      exact ⟨i.isLt, hi⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add] at hj
      exact ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
    · intro i _; rfl
  have hcard : ((Finset.range 11).filter (fun j => (m &&& (1 <<< (0 + j))) != 0)).card =
      ((Finset.univ : Finset (Fin 11)).filter (fun i => (m &&& (1 <<< i.val)) != 0)).card := by
    symm
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, Nat.zero_add] at hi ⊢
      exact ⟨i.isLt, hi⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add] at hj
      exact ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
  dsimp only
  rw [Nat.zero_add, Nat.zero_add, hsum, hcard]
  exact ⟨rfl, rfl⟩

private lemma finsetToMask_lt (B : Finset ℕ) : finsetToMask B < 2048 := by
  unfold finsetToMask
  have hle : ∑ i ∈ (Finset.univ : Finset (Fin 11)).filter (fun i => S11List.getD i.val 0 ∈ B),
      (1 <<< i.val) ≤ ∑ i : Fin 11, (1 <<< i.val) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have htot : ∑ i : Fin 11, (1 <<< i.val) = 2047 := by decide +kernel
  omega

private lemma sum_filter_bit_eq_mod (m : ℕ) : ∀ k,
    ∑ i ∈ (Finset.range k).filter (fun i => (m &&& (1 <<< i)) != 0), (1 <<< i) = m % 2 ^ k := by
  intro k
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : k ∉ (Finset.range k).filter (fun i => (m &&& (1 <<< i)) != 0) := by simp
    have h1sh : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    have hand_eq : m &&& (2 ^ k) = if m.testBit k then 2 ^ k else 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hkj : k = j
      · subst hkj
        cases hm : m.testBit k
        · simp
        · simp [Nat.testBit_two_pow]
      · cases hm : m.testBit k
        · simp [Nat.testBit_two_pow, hkj]
        · simp [Nat.testBit_two_pow, hkj]
    have hbit_iff : ((m &&& (1 <<< k)) != 0) = true ↔ (m / 2 ^ k) % 2 = 1 := by
      rw [h1sh, hand_eq, bne_iff_ne, ne_eq]
      have hpos : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h1 : (m / 2 ^ k) % 2 = 1
      · simp [h1, hpos]
      · simp [h1]
    have hmod_split : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2) := by
      have h1 : 2 ^ k * (m / 2 ^ k) + m % 2 ^ k = m := Nat.div_add_mod m (2 ^ k)
      have h2 : 2 * ((m / 2 ^ k) / 2) + (m / 2 ^ k) % 2 = m / 2 ^ k := Nat.div_add_mod (m / 2 ^ k) 2
      have h3 : m = 2 ^ (k + 1) * ((m / 2 ^ k) / 2) + (m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2)) := by
        calc m = 2 ^ k * (m / 2 ^ k) + m % 2 ^ k := h1.symm
          _ = 2 ^ k * (2 * ((m / 2 ^ k) / 2) + (m / 2 ^ k) % 2) + m % 2 ^ k := by rw [h2]
          _ = 2 ^ (k + 1) * ((m / 2 ^ k) / 2) + (m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2)) := by
                rw [pow_succ]; ring
      have hlt : m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2) < 2 ^ (k + 1) := by
        have ha : m % 2 ^ k < 2 ^ k := Nat.mod_lt m (Nat.two_pow_pos k)
        have hb : (m / 2 ^ k) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt (m / 2 ^ k) (by omega : 0 < 2))
        have hmul : 2 ^ k * ((m / 2 ^ k) % 2) ≤ 2 ^ k := by
          calc 2 ^ k * ((m / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ hb
            _ = 2 ^ k := mul_one _
        rw [pow_succ]; omega
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    by_cases hbit : ((m &&& (1 <<< k)) != 0) = true
    · simp only [hbit, ↓reduceIte]
      rw [Finset.sum_insert hnot, ih, h1sh, hmod_split, hbit_iff.mp hbit, mul_one]
      omega
    · have h0 : (m / 2 ^ k) % 2 = 0 := by
        have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hne1 : (m / 2 ^ k) % 2 ≠ 1 := fun h1 => hbit (hbit_iff.mpr h1)
        omega
      rw [if_neg hbit, ih, hmod_split, h0, mul_zero, add_zero]

private lemma finsetToMask_maskToFinset {m : ℕ} (hm : m < 2048) :
    finsetToMask (maskToFinset m) = m := by
  unfold finsetToMask maskToFinset
  have hfilt : (Finset.univ : Finset (Fin 11)).filter
      (fun i => S11List.getD i.val 0 ∈
        ((Finset.univ : Finset (Fin 11)).filter (fun j => (m &&& (1 <<< j.val)) != 0)).image
          (fun j => S11List.getD j.val 0)) =
      (Finset.univ : Finset (Fin 11)).filter (fun i => (m &&& (1 <<< i.val)) != 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, heq⟩
      have := S11List_getD_inj j i heq
      subst this; exact hj
    · intro hi; exact ⟨i, hi, rfl⟩
  rw [hfilt]
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 11)).filter (fun i => (m &&& (1 <<< i.val)) != 0),
      (1 <<< i.val) =
      ∑ i ∈ (Finset.range 11).filter (fun i => (m &&& (1 <<< i)) != 0), (1 <<< i) := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      exact ⟨i.isLt, hi⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
    · intro i _; rfl
  rw [hsum, sum_filter_bit_eq_mod m 11, Nat.mod_eq_of_lt (show m < 2 ^ 11 by omega)]

private lemma maskToFinset_finsetToMask {B : Finset ℕ} (hB : B ⊆ S11Finset) :
    maskToFinset (finsetToMask B) = B := by
  have himg_sub : (Finset.univ : Finset (Fin 2048)).image (fun m => maskToFinset m.val) ⊆
      S11Finset.powerset := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨m, _, rfl⟩
    exact Finset.mem_powerset.mpr (maskToFinset_subset_S11 m.val)
  have hcard_img : ((Finset.univ : Finset (Fin 2048)).image (fun m => maskToFinset m.val)).card = 2048 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
      have := congrArg finsetToMask hab
      rwa [finsetToMask_maskToFinset a.isLt, finsetToMask_maskToFinset b.isLt] at this))]
    simp
  have hcard_pow : S11Finset.powerset.card = 2048 := by
    rw [Finset.card_powerset]
    have h11 : S11Finset.card = 11 := by decide +kernel
    rw [h11]; norm_num
  have himg_eq : (Finset.univ : Finset (Fin 2048)).image (fun m => maskToFinset m.val) =
      S11Finset.powerset :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hB_mem : B ∈ (Finset.univ : Finset (Fin 2048)).image (fun m => maskToFinset m.val) := by
    rw [himg_eq]; exact Finset.mem_powerset.mpr hB
  rcases Finset.mem_image.mp hB_mem with ⟨m, _, rfl⟩
  rw [finsetToMask_maskToFinset m.isLt]

private lemma mask_sub_imp {m1 m2 : ℕ}
    (h : ((m2 &&& m1) == m1) = true) : maskToFinset m1 ⊆ maskToFinset m2 := by
  intro x hx
  simp only [maskToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨i, hi, rfl⟩
  refine ⟨i, ?_, rfl⟩
  have heq : m2 &&& m1 = m1 := beq_iff_eq.mp h
  have hne : m1 &&& (1 <<< i.val) ≠ 0 := by simpa using hi
  have h2 : (m2 &&& (1 <<< i.val)) &&& (m1 &&& (1 <<< i.val)) = m1 &&& (1 <<< i.val) := by
    rw [← Nat.and_assoc, Nat.and_comm (m2 &&& (1 <<< i.val)) m1, ← Nat.and_assoc,
        Nat.and_comm m1 m2, heq, Nat.and_assoc, Nat.and_self]
  have hbne : m2 &&& (1 <<< i.val) ≠ 0 := by
    intro h0; rw [h0, Nat.zero_and] at h2; exact hne h2.symm
  simpa using hbne

/-- Core pair-product collision lemma: if `p ∈ distincts n`, `(pre 3 p).Nodup`, and `p.parts.toFinset`
contains 4 distinct elements `a, b, c, d` with `a * b = c * d`, then `p.parts.toFinset = {a, b, c, d}`. -/
private lemma parts_eq_four_of_pair_collision {n : ℕ} {p : Nat.Partition n}
    (hdist : p ∈ Nat.Partition.distincts n) (hnodup : (pre 3 p).Nodup)
    {a b c d : ℕ} (ha : a ∈ p.parts.toFinset) (hb : b ∈ p.parts.toFinset)
    (hc : c ∈ p.parts.toFinset) (hd : d ∈ p.parts.toFinset)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : a * b = c * d) :
    p.parts.toFinset = {a, b, c, d} := by
  have hnod : p.parts.Nodup := (Finset.mem_filter.mp hdist).2
  let Q : Finset ℕ := {a, b, c, d}
  have hQsub : Q ⊆ p.parts.toFinset := by
    intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  by_contra hne
  obtain ⟨y, hy_in, hy_not⟩ :=
    Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hQsub, Ne.symm hne⟩)
  rw [Multiset.mem_toFinset] at ha hb hc hd hy_in
  have hya : y ≠ a := fun h => hy_not (by simp [Q, h])
  have hyb : y ≠ b := fun h => hy_not (by simp [Q, h])
  have hyc : y ≠ c := fun h => hy_not (by simp [Q, h])
  have hyd : y ≠ d := fun h => hy_not (by simp [Q, h])
  let s1 : Multiset ℕ := a ::ₘ b ::ₘ y ::ₘ 0
  let s2 : Multiset ℕ := c ::ₘ d ::ₘ y ::ₘ 0
  have hs1_ne_s2 : s1 ≠ s2 := by
    intro h
    have ha_in : a ∈ s2 := h ▸ Multiset.mem_cons_self a _
    simp only [s2, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha_in
    rcases ha_in with rfl | rfl | rfl
    · exact hac rfl
    · exact had rfl
    · exact hya rfl
  have hs1_sub : s1 ≤ p.parts := by
    rw [Multiset.le_iff_subset (by simp [s1, hab, Ne.symm hya, Ne.symm hyb])]
    intro z hz
    simp only [s1, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hs2_sub : s2 ≤ p.parts := by
    rw [Multiset.le_iff_subset (by simp [s2, hcd, Ne.symm hyc, Ne.symm hyd])]
    intro z hz
    simp only [s2, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hs1_mem : s1 ∈ p.parts.powersetCard 3 :=
    Multiset.mem_powersetCard.mpr ⟨hs1_sub, by simp [s1]⟩
  have hs2_mem : s2 ∈ p.parts.powersetCard 3 :=
    Multiset.mem_powersetCard.mpr ⟨hs2_sub, by simp [s2]⟩
  have hprod_eq : s1.prod = s2.prod := by
    simp only [s1, s2, Multiset.prod_cons, Multiset.prod_zero, mul_one]
    calc a * (b * y) = (a * b) * y := by ring
      _ = (c * d) * y := by rw [heq]
      _ = c * (d * y) := by ring
  have hpair_le : (s1 ::ₘ s2 ::ₘ 0) ≤ p.parts.powersetCard 3 := by
    have hpow_nodup : (p.parts.powersetCard 3).Nodup := Multiset.Nodup.powersetCard hnod
    rw [Multiset.le_iff_subset (by simp [hs1_ne_s2])]
    intro t ht
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ht
    rcases ht with rfl | rfl <;> assumption
  have hmap_le : ((s1 ::ₘ s2 ::ₘ 0).map Multiset.prod) ≤ pre 3 p :=
    Multiset.map_le_map hpair_le
  have hcnt2 : 2 ≤ (pre 3 p).count s1.prod := by
    have hle := Multiset.count_le_of_le s1.prod hmap_le
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, Multiset.count_cons_self,
        ← hprod_eq, Multiset.count_cons_self, Multiset.count_zero] at hle
    omega
  have hcnt1 : (pre 3 p).count s1.prod ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup s1.prod
  omega

/-- Every mask in `bad4Masks11` has `< 2048`, 4 elements, sum `≤ 79`, and a pair-product collision. -/
private lemma bad4Masks11_props :
    bad4Masks11.Nodup ∧
    ∀ bm ∈ bad4Masks11, bm < 2048 ∧ (maskToFinset bm).card = 4 ∧ (maskToFinset bm).sum id ≤ 79 ∧
      ∃ a ∈ maskToFinset bm, ∃ b ∈ maskToFinset bm, ∃ c ∈ maskToFinset bm, ∃ d ∈ maskToFinset bm,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a * b = c * d := by
  decide +kernel

/-- Every `(x, ms)` in `forbMasksT10` has `x ∈ T10Finset`, `x ∉ S11Finset`, and every `bm ∈ ms` has
`< 2048`, 3 elements, and a pair-product collision with `x`. -/
private lemma forbMasksT10_props :
    (forbMasksT10.map Prod.fst).Nodup ∧
    (forbMasksT10.map Prod.fst) = T10List ∧
    Disjoint S11Finset T10Finset ∧
    (∀ x ∈ T10Finset, 1 ≤ x ∧ x ≤ 79) ∧
    ∀ p ∈ forbMasksT10, ∀ bm ∈ p.2,
      bm < 2048 ∧ (maskToFinset bm).card = 3 ∧
      ∃ a ∈ maskToFinset bm, ∃ b ∈ maskToFinset bm, ∃ c ∈ maskToFinset bm,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a * p.1 = b * c := by
  decide +kernel

/-- Predicate: `x ∈ T10` is forbidden for mask `m`. -/
private def isForbT10 (m x : ℕ) : Bool :=
  match forbMasksT10.find? (fun p => p.1 == x) with
  | none => false
  | some (_, ms) => ms.any fun bm => (m &&& bm) == bm

private lemma isForbT10_eq_any {m x : ℕ} {ms : List ℕ} (hmem : (x, ms) ∈ forbMasksT10) :
    isForbT10 m x = ms.any (fun bm => (m &&& bm) == bm) := by
  have hnod : (forbMasksT10.map Prod.fst).Nodup := forbMasksT10_props.1
  unfold isForbT10
  have hfind : forbMasksT10.find? (fun p => p.1 == x) = some (x, ms) := by
    have huniq : ∀ p ∈ forbMasksT10, (p.1 == x) = true → p = (x, ms) := by
      intro ⟨y, ms'⟩ hp hxy
      have hy : y = x := beq_iff_eq.mp hxy
      subst y
      -- Uniqueness from `(forbMasksT10.map Prod.fst).Nodup`
      have hgen : ∀ (L : List (ℕ × List ℕ)), (L.map Prod.fst).Nodup →
          ∀ a b, (x, a) ∈ L → (x, b) ∈ L → a = b := by
        intro L
        induction L with
        | nil => intro _ _ _ h; cases h
        | cons hd tl ih =>
          intro hnd a b ha hb
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with h | hb'
            · exact (Prod.mk.inj h).2.symm
            · exact absurd (List.mem_map.mpr ⟨(x, b), hb', rfl⟩) hnd.1
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd (List.mem_map.mpr ⟨(x, a), ha', rfl⟩) hnd.1
            · exact ih hnd.2 a b ha' hb'
      exact Prod.ext rfl (hgen forbMasksT10 hnod ms' ms hp hmem)
    cases hf : forbMasksT10.find? (fun p => p.1 == x) with
    | none =>
      have := List.find?_eq_none.mp hf (x, ms) hmem
      simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_sat := List.find?_some hf
      rw [huniq p hp_mem hp_sat]
  rw [hfind]

/-- Base available elements in `1..79` outside `S11 ∪ T10`. -/
private def baseAvailList : List ℕ :=
  (List.range 79).filterMap fun i =>
    let x := i + 1
    if !inS11orT10 x then some x else none

private def baseAvailFinset : Finset ℕ := baseAvailList.toFinset

private lemma baseAvail_props :
    baseAvailList.Nodup ∧
    (∀ x ∈ baseAvailList, 1 ≤ x ∧ x ≤ 79) ∧
    Disjoint baseAvailFinset S11Finset ∧
    Disjoint baseAvailFinset T10Finset ∧
    baseAvailFinset ∪ S11Finset ∪ T10Finset = Finset.Icc 1 79 := by
  decide +kernel

/-- The three pairwise disjoint families of subsets of `Icc 1 79` counted by `computeUBS11Fast`. -/
private def P1Set (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 79).powerset.filter fun A => A.sum id = n).filter fun A =>
    ∃ bm ∈ bad4Masks11, A = maskToFinset bm

private def P2Set (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 79).powerset.filter fun A => A.sum id = n).filter fun A =>
    let m := finsetToMask (A ∩ S11Finset)
    isGoodMask11 m = true ∧ (A ∩ S11Finset).card = 3 ∧
      ∃ x ∈ T10Finset, isForbT10 m x = true ∧ A = (A ∩ S11Finset) ∪ {x}

private def P3Set (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 79).powerset.filter fun A => A.sum id = n).filter fun A =>
    let m := finsetToMask (A ∩ S11Finset)
    isGoodMask11 m = true ∧ ∀ x ∈ A ∩ T10Finset, isForbT10 m x = false

private lemma P1_P2_disjoint (n : ℕ) : Disjoint (P1Set n) (P2Set n) := by
  rw [Finset.disjoint_left]
  intro A h1 h2
  rcases (Finset.mem_filter.mp h1).2 with ⟨bm, hbm, rfl⟩
  have hgood := (Finset.mem_filter.mp h2).2.1
  have hsub : maskToFinset bm ∩ S11Finset = maskToFinset bm :=
    Finset.inter_eq_left.mpr (maskToFinset_subset_S11 bm)
  have hbm_lt : bm < 2048 := (bad4Masks11_props.2 bm hbm).1
  rw [hsub, finsetToMask_maskToFinset hbm_lt] at hgood
  unfold isGoodMask11 at hgood
  have hbad := List.all_eq_true.mp hgood bm hbm
  simp [Nat.and_self] at hbad

private lemma P1_P3_disjoint (n : ℕ) : Disjoint (P1Set n) (P3Set n) := by
  rw [Finset.disjoint_left]
  intro A h1 h3
  rcases (Finset.mem_filter.mp h1).2 with ⟨bm, hbm, rfl⟩
  have hgood := (Finset.mem_filter.mp h3).2.1
  have hsub : maskToFinset bm ∩ S11Finset = maskToFinset bm :=
    Finset.inter_eq_left.mpr (maskToFinset_subset_S11 bm)
  have hbm_lt : bm < 2048 := (bad4Masks11_props.2 bm hbm).1
  rw [hsub, finsetToMask_maskToFinset hbm_lt] at hgood
  unfold isGoodMask11 at hgood
  have hbad := List.all_eq_true.mp hgood bm hbm
  simp [Nat.and_self] at hbad

private lemma P2_P3_disjoint (n : ℕ) : Disjoint (P2Set n) (P3Set n) := by
  rw [Finset.disjoint_left]
  intro A h2 h3
  rcases (Finset.mem_filter.mp h2).2 with ⟨_, _, x, hxT, hforb, hAeq⟩
  have hnoforb := (Finset.mem_filter.mp h3).2.2
  have hxA : x ∈ A := by rw [hAeq]; simp
  have := hnoforb x (Finset.mem_inter.mpr ⟨hxA, hxT⟩)
  rw [hforb] at this; cases this

private lemma card_P1_add_P2_add_P3_le_D {n : ℕ} (hn : n ≤ 79) :
    (P1Set n).card + (P2Set n).card + (P3Set n).card ≤ D n := by
  have hsub : P1Set n ∪ P2Set n ∪ P3Set n ⊆ (Finset.Icc 1 79).powerset.filter fun A => A.sum id = n := by
    intro A hA
    simp only [Finset.mem_union] at hA
    rcases hA with (h | h) | h <;> exact (Finset.mem_filter.mp h).1
  have hd12 := P1_P2_disjoint n
  have hd123 : Disjoint (P1Set n ∪ P2Set n) (P3Set n) :=
    Finset.disjoint_union_left.mpr ⟨P1_P3_disjoint n, P2_P3_disjoint n⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12] at hle
  have hD : ((Finset.Icc 1 79).powerset.filter fun A => A.sum id = n).card = D n :=
    subsetCount_Icc_eq_D hn
  omega

/-- Every `p ∈ distincts n` (`n ≤ 79`) that has either `≤ 3` parts or `(pre 3 p).Nodup` maps into
`P1Set n ∪ P2Set n ∪ P3Set n`. -/
private lemma card_goodOrLe3_le_P1_P2_P3 {n : ℕ} (hn : n ≤ 79) :
    ((Nat.Partition.distincts n).filter fun p => p.parts.card ≤ 3 ∨ (4 ≤ p.parts.card ∧ (pre 3 p).Nodup)).card ≤
      (P1Set n).card + (P2Set n).card + (P3Set n).card := by
  have hd12 := P1_P2_disjoint n
  have hd123 : Disjoint (P1Set n ∪ P2Set n) (P3Set n) :=
    Finset.disjoint_union_left.mpr ⟨P1_P3_disjoint n, P2_P3_disjoint n⟩
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
  refine Finset.card_le_card_of_injOn (fun p => p.parts.toFinset) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    rcases hp with ⟨hdist, hcond⟩
    have hnod : p.parts.Nodup := (Finset.mem_filter.mp hdist).2
    let A := p.parts.toFinset
    have hA_sub : A ⊆ Finset.Icc 1 79 := by
      intro x hx
      rw [Multiset.mem_toFinset] at hx
      have hpos := p.parts_pos hx
      have hle := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hle
      exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
    have hA_sum : A.sum id = n := by
      change (A.val.map id).sum = n
      rw [Multiset.map_id, Multiset.toFinset_val, hnod.dedup, p.parts_sum]
    have hA_card : A.card = p.parts.card := by
      rw [← Multiset.toFinset_card_of_nodup hnod]
    have hA_mem : A ∈ (Finset.Icc 1 79).powerset.filter fun A => A.sum id = n :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_sum⟩
    let m := finsetToMask (A ∩ S11Finset)
    have hm_lt : m < 2048 := finsetToMask_lt _
    have hm_eq : maskToFinset m = A ∩ S11Finset := maskToFinset_finsetToMask Finset.inter_subset_right
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union]
    by_cases hgood : isGoodMask11 m = true
    · by_cases hforb : ∃ x ∈ A ∩ T10Finset, isForbT10 m x = true
      · -- Case 2: P2Set n
        rcases hforb with ⟨x, hxAT, hxforb⟩
        have hxA : x ∈ A := (Finset.mem_inter.mp hxAT).1
        have hxT : x ∈ T10Finset := (Finset.mem_inter.mp hxAT).2
        have hfind : ∃ ms, (x, ms) ∈ forbMasksT10 := by
          have hmem_fst : x ∈ forbMasksT10.map Prod.fst := by
            rw [forbMasksT10_props.2.1]; exact List.mem_toFinset.mp hxT
          rcases List.mem_map.mp hmem_fst with ⟨⟨y, ms⟩, hmem, hy⟩
          dsimp only at hy; subst hy; exact ⟨ms, hmem⟩
        rcases hfind with ⟨ms, hms_mem⟩
        rw [isForbT10_eq_any hms_mem, List.any_eq_true] at hxforb
        rcases hxforb with ⟨bm, hbm_mem, hbm_sub⟩
        have hbm_props := forbMasksT10_props.2.2.2.2 (x, ms) hms_mem bm hbm_mem
        rcases hbm_props with ⟨hbm_lt, hbm_card, a, ha, b, hb, c, hc, hab, hac, hbc, hprod⟩
        have hbm_sub_AS : maskToFinset bm ⊆ A ∩ S11Finset := by
          rw [← hm_eq]; exact mask_sub_imp hbm_sub
        have haA : a ∈ A := (Finset.mem_inter.mp (hbm_sub_AS ha)).1
        have hbA : b ∈ A := (Finset.mem_inter.mp (hbm_sub_AS hb)).1
        have hcA : c ∈ A := (Finset.mem_inter.mp (hbm_sub_AS hc)).1
        have hdisjST : Disjoint S11Finset T10Finset := forbMasksT10_props.2.2.1
        have hax : a ≠ x := fun h => Finset.disjoint_left.mp hdisjST (maskToFinset_subset_S11 bm ha) (h ▸ hxT)
        have hbx : b ≠ x := fun h => Finset.disjoint_left.mp hdisjST (maskToFinset_subset_S11 bm hb) (h ▸ hxT)
        have hcx : c ≠ x := fun h => Finset.disjoint_left.mp hdisjST (maskToFinset_subset_S11 bm hc) (h ▸ hxT)
        have h4le : 4 ≤ A.card := by
          have hsub4 : ({a, b, c, x} : Finset ℕ) ⊆ A := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl <;> assumption
          have hcard4 : ({a, b, c, x} : Finset ℕ).card = 4 := by
            simp [hab, hac, hax, hbc, hbx, hcx]
          exact hcard4 ▸ Finset.card_le_card hsub4
        have hnodup3 : (pre 3 p).Nodup := by
          rcases hcond with hle3 | ⟨_, hn3⟩
          · omega
          · exact hn3
        have hAeq4 : A = {a, x, b, c} :=
          parts_eq_four_of_pair_collision hdist hnodup3 haA hxA hbA hcA
            hax hab hac (Ne.symm hbx) (Ne.symm hcx) hbc hprod
        have hAS_eq : A ∩ S11Finset = {a, b, c} := by
          ext y
          rw [hAeq4, Finset.mem_inter]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hyS⟩
            · exact Or.inl rfl
            · exact absurd hxT (Finset.disjoint_left.mp hdisjST hyS)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl rfl, maskToFinset_subset_S11 bm ha⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), maskToFinset_subset_S11 bm hb⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), maskToFinset_subset_S11 bm hc⟩
        refine Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hA_mem, hgood, ?_, x, hxT, ?_, ?_⟩))
        · rw [hAS_eq]; simp [hab, hac, hbc]
        · rw [isForbT10_eq_any hms_mem, List.any_eq_true]; exact ⟨bm, hbm_mem, hbm_sub⟩
        · dsimp only
          have h1 : p.parts.toFinset = {a, x, b, c} := hAeq4
          have h2 : p.parts.toFinset ∩ S11Finset = {a, b, c} := hAS_eq
          rw [h2, h1]; ext y
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro ((rfl | rfl | rfl) | rfl) <;> simp
      · -- Case 3: P3Set n
        push_neg at hforb
        refine Or.inr (Finset.mem_filter.mpr ⟨hA_mem, hgood, fun x hx => ?_⟩)
        cases h : isForbT10 m x
        · rfl
        · exact absurd h (hforb x hx)
    · -- Case 1: P1Set n
      unfold isGoodMask11 at hgood
      simp only [List.all_eq_true, bne_iff_ne, ne_eq, not_forall, Classical.not_not] at hgood
      rcases hgood with ⟨bm, hbm_mem, hbm_sub⟩
      have hbm_props := bad4Masks11_props.2 bm hbm_mem
      rcases hbm_props with ⟨hbm_lt, hbm_card, _, a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, hprod⟩
      have hbm_sub_AS : maskToFinset bm ⊆ A ∩ S11Finset := by
        rw [← hm_eq]; exact mask_sub_imp (beq_iff_eq.mpr hbm_sub)
      have haA : a ∈ A := (Finset.mem_inter.mp (hbm_sub_AS ha)).1
      have hbA : b ∈ A := (Finset.mem_inter.mp (hbm_sub_AS hb)).1
      have hcA : c ∈ A := (Finset.mem_inter.mp (hbm_sub_AS hc)).1
      have hdA : d ∈ A := (Finset.mem_inter.mp (hbm_sub_AS hd)).1
      have h4le : 4 ≤ A.card := by
        have hsub4 : ({a, b, c, d} : Finset ℕ) ⊆ A := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({a, b, c, d} : Finset ℕ).card = 4 := by simp [hab, hac, had, hbc, hbd, hcd]
        exact hcard4 ▸ Finset.card_le_card hsub4
      have hnodup3 : (pre 3 p).Nodup := by
        rcases hcond with hle3 | ⟨_, hn3⟩
        · omega
        · exact hn3
      have hAeq4 : A = {a, b, c, d} :=
        parts_eq_four_of_pair_collision hdist hnodup3 haA hbA hcA hdA
          hab hac had hbc hbd hcd hprod
      have hbm_eq4 : maskToFinset bm = {a, b, c, d} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> assumption
        · rw [hbm_card]; simp [hab, hac, had, hbc, hbd, hcd]
      refine Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hA_mem, bm, hbm_mem, hAeq4.trans hbm_eq4.symm⟩))
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
    have hnod1 : p1.parts.Nodup := (Finset.mem_filter.mp hp1.1).2
    have hnod2 : p2.parts.Nodup := (Finset.mem_filter.mp hp2.1).2
    apply Nat.Partition.ext
    have h1 : p1.parts = p1.parts.toFinset.val := ((Multiset.toFinset_val _).trans hnod1.dedup).symm
    have h2 : p2.parts = p2.parts.toFinset.val := ((Multiset.toFinset_val _).trans hnod2.dedup).symm
    dsimp only at heq
    rw [h1, h2, heq]

private lemma S11Finset_subset_Icc79 : S11Finset ⊆ Finset.Icc 1 79 := by decide +kernel
private lemma T10Finset_subset_Icc79 : T10Finset ⊆ Finset.Icc 1 79 := by decide +kernel

/-- Helper: `d4BadS11Poly base = encodePoly base 79 (fun n => (P1Set n).card)`. -/
private lemma d4BadS11Poly_eq_encodePoly (base : ℕ) :
    d4BadS11Poly base = encodePoly base 79 (fun n => (P1Set n).card) := by
  unfold d4BadS11Poly encodePoly
  have hfold : ∀ (L : List ℕ) (init : ℕ),
      L.foldl (fun acc bm => acc + base ^ (maskSumLen11 bm).1) init =
        init + (L.map (fun bm => base ^ (maskSumLen11 bm).1)).sum := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a t ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
  rw [hfold, zero_add]
  have hnod : bad4Masks11.Nodup := bad4Masks11_props.1
  have hfin : (bad4Masks11.map (fun bm => base ^ (maskSumLen11 bm).1)).sum =
      ∑ bm ∈ bad4Masks11.toFinset, base ^ (maskSumLen11 bm).1 := by
    rw [List.sum_toFinset _ hnod]
  rw [hfin]
  -- Group `bad4Masks11.toFinset` by `(maskToFinset bm).sum id`
  have hsum_eq : ∑ bm ∈ bad4Masks11.toFinset, base ^ (maskSumLen11 bm).1 =
      ∑ bm ∈ bad4Masks11.toFinset, base ^ (maskToFinset bm).sum id := by
    refine Finset.sum_congr rfl fun bm hbm => ?_
    have hbm_lt : bm < 2048 := (bad4Masks11_props.2 bm (List.mem_toFinset.mp hbm)).1
    rw [(maskSumLen11_eq ⟨bm, hbm_lt⟩).1]
  rw [hsum_eq, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range 80)
    (g := fun bm => (maskToFinset bm).sum id)
    (fun bm hbm => Finset.mem_range.mpr (by
      have := (bad4Masks11_props.2 bm (List.mem_toFinset.mp hbm)).2.2.1; omega))]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hconst : ∑ bm ∈ bad4Masks11.toFinset.filter (fun bm => (maskToFinset bm).sum id = n),
      base ^ (maskToFinset bm).sum id =
      (bad4Masks11.toFinset.filter (fun bm => (maskToFinset bm).sum id = n)).card * base ^ n := by
    calc ∑ bm ∈ bad4Masks11.toFinset.filter (fun bm => (maskToFinset bm).sum id = n),
            base ^ (maskToFinset bm).sum id
        = ∑ _bm ∈ bad4Masks11.toFinset.filter (fun bm => (maskToFinset bm).sum id = n), base ^ n :=
            Finset.sum_congr rfl fun bm hbm => by rw [(Finset.mem_filter.mp hbm).2]
      _ = (bad4Masks11.toFinset.filter (fun bm => (maskToFinset bm).sum id = n)).card * base ^ n := by
            rw [Finset.sum_const, smul_eq_mul]
  rw [hconst]
  refine congrArg (· * base ^ n) ?_
  refine Finset.card_bij (fun bm _ => maskToFinset bm) ?_ ?_ ?_
  · intro bm hbm
    rw [Finset.mem_filter] at hbm
    have hbm_mem : bm ∈ bad4Masks11 := List.mem_toFinset.mp hbm.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hbm.2⟩,
      bm, hbm_mem, rfl⟩
    exact Finset.Subset.trans (maskToFinset_subset_S11 bm) S11Finset_subset_Icc79
  · intro bm1 h1 bm2 h2 heq
    have h1_lt := (bad4Masks11_props.2 bm1 (List.mem_toFinset.mp (Finset.mem_filter.mp h1).1)).1
    have h2_lt := (bad4Masks11_props.2 bm2 (List.mem_toFinset.mp (Finset.mem_filter.mp h2).1)).1
    have := congrArg finsetToMask heq
    rwa [finsetToMask_maskToFinset h1_lt, finsetToMask_maskToFinset h2_lt] at this
  · intro A hA
    rw [P1Set, Finset.mem_filter] at hA
    rcases hA with ⟨hA0, bm, hbm_mem, rfl⟩
    exact ⟨bm, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbm_mem, (Finset.mem_filter.mp hA0).2⟩, rfl⟩

/-- Subsets of `S11 ∪ T10` with mask `< k`, good mask, and no forbidden `T10` element. -/
private def S11T10GoodLt (k n : ℕ) : Finset (Finset ℕ) :=
  ((S11Finset ∪ T10Finset).powerset.filter fun A => A.sum id = n).filter fun A =>
    let m := finsetToMask (A ∩ S11Finset)
    m < k ∧ isGoodMask11 m = true ∧ ∀ x ∈ A ∩ T10Finset, isForbT10 m x = false

/-- Subsets in `P2Set n` with mask `< k`. -/
private def P2SetLt (k n : ℕ) : Finset (Finset ℕ) :=
  (P2Set n).filter fun A => finsetToMask (A ∩ S11Finset) < k

private lemma S11T10GoodLt_le_D {k n : ℕ} (hn : n ≤ 79) :
    (S11T10GoodLt k n).card ≤ D n := by
  have hsub : S11Finset ∪ T10Finset ⊆ Finset.Icc 1 79 := by decide +kernel
  have hle : (S11T10GoodLt k n).card ≤ subsetCount (S11Finset ∪ T10Finset) n :=
    Finset.card_le_card (Finset.filter_subset _ _)
  exact le_trans hle (subsetCount_le_D hsub hn)

private lemma P2SetLt_le_D {k n : ℕ} (hn : n ≤ 79) :
    (P2SetLt k n).card ≤ D n := by
  have hle : (P2SetLt k n).card ≤ (P2Set n).card := Finset.card_le_card (Finset.filter_subset _ _)
  have hD := card_P1_add_P2_add_P3_le_D hn
  omega

private lemma encodePoly_congr {base N : ℕ} {f g : ℕ → ℕ}
    (h : ∀ n ≤ N, f n = g n) : encodePoly base N f = encodePoly base N g :=
  Finset.sum_congr rfl fun n hn => by rw [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]

/-- Single-mask inner fold over `forbMasksT10` computes the shifted `T10`-allowed polynomial and
the mask's `P2` extra terms. -/
private lemma inner_fold_forbMasksT10 {base m : ℕ} (hb : 1 ≤ base) (hD : ∀ n ≤ 79, D n < base)
    (hm : m < 2048) (hgood : isGoodMask11 m = true) (hsB : (maskSumLen11 m).1 ≤ 79) :
    let sB := (maskSumLen11 m).1
    let lenB := (maskSumLen11 m).2
    let pT_fn : ℕ → ℕ := fun n =>
      shiftSubsetCount sB (T10Finset.filter fun x => isForbT10 m x = false) n
    let ex_fn : ℕ → ℕ := fun n =>
      if lenB = 3 then
        (T10Finset.filter fun x => isForbT10 m x = true ∧ sB + x = n).card
      else 0
    ∀ (accExtra_fn : ℕ → ℕ),
      (∀ n ≤ 79, accExtra_fn n + ex_fn n < base) →
      forbMasksT10.foldl (fun (p, e) (x, ms) =>
        let isForb := ms.any fun bm => (m &&& bm) == bm
        if isForb then
          let e' := if lenB == 3 && sB + x <= 79 then e + base ^ (sB + x) else e
          (p, e')
        else
          ((p + p * base ^ x) % base ^ 80, e))
        (base ^ sB, encodePoly base 79 accExtra_fn) =
      (encodePoly base 79 pT_fn, encodePoly base 79 (fun n => accExtra_fn n + ex_fn n)) := by
  intro sB lenB pT_fn ex_fn accExtra_fn hacc_bound
  have hgen : ∀ (L : List (ℕ × List ℕ))
      (hL_sub : ∀ p ∈ L, p ∈ forbMasksT10)
      (hL_nodup : (L.map Prod.fst).Nodup)
      (S : Finset ℕ) (hS_sub : S ⊆ T10Finset)
      (hS_disj : Disjoint S (L.map Prod.fst).toFinset)
      (fE : ℕ → ℕ)
      (hfE_bound : ∀ n ≤ 79, fE n + (if lenB = 3 then
        ((L.map Prod.fst).toFinset.filter fun x => isForbT10 m x = true ∧ sB + x = n).card else 0) < base),
      L.foldl (fun (p, e) (x, ms) =>
        let isForb := ms.any fun bm => (m &&& bm) == bm
        if isForb then
          let e' := if lenB == 3 && sB + x <= 79 then e + base ^ (sB + x) else e
          (p, e')
        else
          ((p + p * base ^ x) % base ^ 80, e))
        (encodePoly base 79 (shiftSubsetCount sB S), encodePoly base 79 fE) =
      (encodePoly base 79 (shiftSubsetCount sB (S ∪ (L.map Prod.fst).toFinset.filter fun x => isForbT10 m x = false)),
       encodePoly base 79 (fun n => fE n + if lenB = 3 then
        ((L.map Prod.fst).toFinset.filter fun x => isForbT10 m x = true ∧ sB + x = n).card else 0)) := by
    intro L
    induction L with
    | nil =>
      intro _ _ S _ _ fE _
      simp
    | cons hd tl ih =>
      rcases hd with ⟨x, ms⟩
      intro hL_sub hL_nodup S hS_sub hS_disj fE hfE_bound
      rw [List.foldl_cons]
      have hx_mem : (x, ms) ∈ forbMasksT10 := hL_sub (x, ms) (List.mem_cons_self ..)
      have htl_sub : ∀ p ∈ tl, p ∈ forbMasksT10 := fun p hp => hL_sub p (List.mem_cons_of_mem _ hp)
      have hx_not_tl : x ∉ tl.map Prod.fst := (List.nodup_cons.mp hL_nodup).1
      have htl_nodup : (tl.map Prod.fst).Nodup := (List.nodup_cons.mp hL_nodup).2
      have hxT : x ∈ T10Finset := by
        unfold T10Finset; rw [← forbMasksT10_props.2.1]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x, ms), hx_mem, rfl⟩)
      have hx_pos : 1 ≤ x := (forbMasksT10_props.2.2.2.1 x hxT).1
      have hx_not_S : x ∉ S := fun hxS =>
        Finset.disjoint_left.mp hS_disj hxS (List.mem_toFinset.mpr (List.mem_cons_self ..))
      have hforb_eq : ms.any (fun bm => (m &&& bm) == bm) = isForbT10 m x :=
        (isForbT10_eq_any hx_mem).symm
      have htoFinset_cons : (((x, ms) :: tl).map Prod.fst).toFinset = insert x (tl.map Prod.fst).toFinset := by
        simp [List.toFinset_cons]
      have hx_not_tl_fin : x ∉ (tl.map Prod.fst).toFinset := by simpa using hx_not_tl
      by_cases hxf : isForbT10 m x = true
      · -- Forbidden case: `p` unchanged, `e` incremented if `lenB == 3 && sB + x ≤ 79`
        have hcond_if : (ms.any fun bm => (m &&& bm) == bm) = true := hforb_eq.trans hxf
        simp only [hcond_if, ↓reduceIte]
        let fE' : ℕ → ℕ := fun n => fE n + if lenB = 3 ∧ sB + x = n then 1 else 0
        have he'_eq : (if (lenB == 3 && sB + x <= 79) = true then
            encodePoly base 79 fE + base ^ (sB + x) else encodePoly base 79 fE) =
            encodePoly base 79 fE' := by
          by_cases h3 : lenB = 3 ∧ sB + x ≤ 79
          · have hbool : (lenB == 3 && sB + x <= 79) = true := by simp [h3.1, h3.2]
            rw [if_pos hbool]
            unfold encodePoly
            have hmem79 : sB + x ∈ Finset.range 80 := Finset.mem_range.mpr (by omega)
            have hadd : ∑ n ∈ Finset.range 80, fE' n * base ^ n =
                ∑ n ∈ Finset.range 80, (fE n * base ^ n + if n = sB + x then base ^ (sB + x) else 0) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              dsimp only [fE']
              by_cases hnx : sB + x = n
              · subst hnx; simp [h3.1]; ring
              · simp [h3.1, hnx, Ne.symm hnx]
            rw [hadd, Finset.sum_add_distrib,
                Finset.sum_ite_eq' (Finset.range 80) (sB + x) (fun _ => base ^ (sB + x)),
                if_pos hmem79]
          · have hbool : (lenB == 3 && sB + x <= 79) = false := by
              cases h1 : (lenB == 3)
              · simp
              · have hl3 : lenB = 3 := beq_iff_eq.mp h1
                have hgt : ¬(sB + x ≤ 79) := fun h => h3 ⟨hl3, h⟩
                simp [hgt]
            rw [if_neg (by simp [hbool])]
            unfold encodePoly
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn79 : n ≤ 79 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            dsimp only [fE']
            have : ¬(lenB = 3 ∧ sB + x = n) := fun ⟨h1, h2⟩ => h3 ⟨h1, by omega⟩
            simp [this]
        rw [he'_eq]
        have hS_disj_tl : Disjoint S (tl.map Prod.fst).toFinset :=
          Disjoint.mono_right (by rw [htoFinset_cons]; exact Finset.subset_insert x _) hS_disj
        have hfilt_eq : ∀ n,
            (if lenB = 3 then
              ((((x, ms) :: tl).map Prod.fst).toFinset.filter fun y => isForbT10 m y = true ∧ sB + y = n).card
             else 0) =
            (if lenB = 3 ∧ sB + x = n then 1 else 0) +
            (if lenB = 3 then
              ((tl.map Prod.fst).toFinset.filter fun y => isForbT10 m y = true ∧ sB + y = n).card
             else 0) := by
          intro n
          rw [htoFinset_cons, Finset.filter_insert]
          by_cases hl3 : lenB = 3
          · simp only [hl3, true_and, ↓reduceIte]
            by_cases hnx : sB + x = n
            · simp only [hxf, hnx, and_self, ↓reduceIte]
              rw [Finset.card_insert_of_notMem (fun h => hx_not_tl_fin (Finset.mem_filter.mp h).1)]
              omega
            · simp [hxf, hnx]
          · simp [hl3]
        have hfE'_bound : ∀ n ≤ 79, fE' n + (if lenB = 3 then
            ((tl.map Prod.fst).toFinset.filter fun y => isForbT10 m y = true ∧ sB + y = n).card else 0) < base := by
          intro n hn
          have := hfE_bound n hn
          rw [hfilt_eq n] at this
          dsimp only [fE']; omega
        rw [ih htl_sub htl_nodup S hS_sub hS_disj_tl fE' hfE'_bound]
        exact congrArg₂ Prod.mk
          (encodePoly_congr (base := base) (N := 79) fun n _ => by
            rw [htoFinset_cons, Finset.filter_insert, ite_eq_right_iff.mpr (by simp [hxf])])
          (encodePoly_congr (base := base) (N := 79) fun n _ => by
            rw [hfilt_eq n]; dsimp only [fE']; omega)
      · -- Allowed case: `p` multiplied by `(1 + base ^ x)`, `e` unchanged
        simp only [Bool.not_eq_true] at hxf
        have hcond_if : (ms.any fun bm => (m &&& bm) == bm) = false := hforb_eq.trans hxf
        simp only [hcond_if, Bool.false_eq_true, ↓reduceIte]
        have hstep_bound : ∀ n ≤ 79,
            shiftSubsetCount sB S n + (if x ≤ n then shiftSubsetCount sB S (n - x) else 0) < base := by
          intro n hn
          rw [← shiftSubsetCount_insert hx_not_S hx_pos n]
          have hsub_T : insert x S ⊆ T10Finset := Finset.insert_subset hxT hS_sub
          unfold shiftSubsetCount
          split_ifs with hs
          · exact lt_of_le_of_lt (subsetCount_le_D (Finset.Subset.trans hsub_T T10Finset_subset_Icc79) (by omega))
              (hD (n - sB) (by omega))
          · exact lt_of_le_of_lt (Nat.zero_le _) (hD 0 (by omega))
        rw [encodePoly_add_mul_pow_mod hb hx_pos hstep_bound]
        have hfn_eq : (fun n => shiftSubsetCount sB S n + if x ≤ n then shiftSubsetCount sB S (n - x) else 0) =
            shiftSubsetCount sB (insert x S) := by
          funext n; exact (shiftSubsetCount_insert hx_not_S hx_pos n).symm
        rw [hfn_eq]
        have hS'_disj : Disjoint (insert x S) (tl.map Prod.fst).toFinset :=
          Finset.disjoint_insert_left.mpr ⟨hx_not_tl_fin,
            Disjoint.mono_right (by rw [htoFinset_cons]; exact Finset.subset_insert x _) hS_disj⟩
        have hfilt_eq : ∀ n,
            (if lenB = 3 then
              ((((x, ms) :: tl).map Prod.fst).toFinset.filter fun y => isForbT10 m y = true ∧ sB + y = n).card
             else 0) =
            (if lenB = 3 then
              ((tl.map Prod.fst).toFinset.filter fun y => isForbT10 m y = true ∧ sB + y = n).card
             else 0) := by
          intro n
          by_cases hl3 : lenB = 3 <;> simp [hl3, htoFinset_cons, Finset.filter_insert, hxf]
        have hfE_tl : ∀ n ≤ 79, fE n + (if lenB = 3 then
            ((tl.map Prod.fst).toFinset.filter fun y => isForbT10 m y = true ∧ sB + y = n).card else 0) < base := by
          intro n hn; rw [← hfilt_eq n]; exact hfE_bound n hn
        rw [ih htl_sub htl_nodup (insert x S) (Finset.insert_subset hxT hS_sub) hS'_disj fE hfE_tl]
        have hset : insert x S ∪ (tl.map Prod.fst).toFinset.filter (fun y => isForbT10 m y = false) =
            S ∪ (((x, ms) :: tl).map Prod.fst).toFinset.filter (fun y => isForbT10 m y = false) := by
          rw [htoFinset_cons, Finset.filter_insert, ite_eq_left_iff.mpr (fun h => absurd hxf h)]
          ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        exact congrArg₂ Prod.mk
          (encodePoly_congr (base := base) (N := 79) fun n _ => by rw [hset])
          (encodePoly_congr (base := base) (N := 79) fun n _ => by rw [hfilt_eq n])
  have hinit : base ^ sB = encodePoly base 79 (shiftSubsetCount sB ∅) :=
    (encodePoly_shiftSubsetCount_empty hsB).symm
  rw [hinit]
  have hT10_eq : (forbMasksT10.map Prod.fst).toFinset = T10Finset := by
    rw [forbMasksT10_props.2.1]; rfl
  have hres := hgen forbMasksT10 (fun _ h => h) forbMasksT10_props.1 ∅
    (Finset.empty_subset _) (Finset.disjoint_empty_left _) accExtra_fn
    (by rw [hT10_eq]; exact hacc_bound)
  simpa only [Finset.empty_union, hT10_eq] using hres

/-- Induction on `k ≤ 2048` for `goMaskUBS11`. -/
private lemma goMaskUBS11_eq_encodePoly {base : ℕ} (hb : 1 ≤ base) (hD : ∀ n ≤ 79, D n < base) :
    ∀ k ≤ 2048, ∀ (fP fE : ℕ → ℕ),
      (∀ n ≤ 79, fP n + (S11T10GoodLt k n).card < base) →
      (∀ n ≤ 79, fE n + (P2SetLt k n).card < base) →
      goMaskUBS11 base (base ^ 80) k (encodePoly base 79 fP) (encodePoly base 79 fE) =
        (encodePoly base 79 (fun n => fP n + (S11T10GoodLt k n).card),
         encodePoly base 79 (fun n => fE n + (P2SetLt k n).card)) := by
  intro k
  induction k with
  | zero =>
    intro _ fP fE _ _
    simp only [goMaskUBS11, S11T10GoodLt, P2SetLt, Nat.not_lt_zero, false_and, Finset.filter_false,
      Finset.card_empty, add_zero]
  | succ m ih =>
    intro hm_le fP fE hfP hfE
    have hm_lt : m < 2048 := by omega
    -- Split `S11T10GoodLt (m+1) n` and `P2SetLt (m+1) n` into `< m` and `= m`
    have hsplit_S : ∀ n, (S11T10GoodLt (m + 1) n).card =
        (S11T10GoodLt m n).card +
        ((S11T10GoodLt (m + 1) n).filter fun A => finsetToMask (A ∩ S11Finset) = m).card := by
      intro n
      have heq : S11T10GoodLt (m + 1) n =
          S11T10GoodLt m n ∪ (S11T10GoodLt (m + 1) n).filter (fun A => finsetToMask (A ∩ S11Finset) = m) := by
        ext A; simp only [S11T10GoodLt, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h; by_cases hmA : finsetToMask (A ∩ S11Finset) = m
          · exact Or.inr ⟨h, hmA⟩
          · exact Or.inl ⟨h.1, by omega, h.2.2⟩
        · rintro (⟨h1, hlt, h2⟩ | ⟨h, _⟩)
          · exact ⟨h1, by omega, h2⟩
          · exact h
      have hd : Disjoint (S11T10GoodLt m n)
          ((S11T10GoodLt (m + 1) n).filter fun A => finsetToMask (A ∩ S11Finset) = m) :=
        Finset.disjoint_left.mpr fun A h1 h2 => by
          have := (Finset.mem_filter.mp h1).2.1
          have := (Finset.mem_filter.mp h2).2; omega
      conv_lhs => rw [heq, Finset.card_union_of_disjoint hd]
    have hsplit_P2 : ∀ n, (P2SetLt (m + 1) n).card =
        (P2SetLt m n).card +
        ((P2SetLt (m + 1) n).filter fun A => finsetToMask (A ∩ S11Finset) = m).card := by
      intro n
      have heq : P2SetLt (m + 1) n =
          P2SetLt m n ∪ (P2SetLt (m + 1) n).filter (fun A => finsetToMask (A ∩ S11Finset) = m) := by
        ext A; simp only [P2SetLt, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h; by_cases hmA : finsetToMask (A ∩ S11Finset) = m
          · exact Or.inr ⟨h, hmA⟩
          · exact Or.inl ⟨h.1, by omega⟩
        · rintro (⟨h1, hlt⟩ | ⟨h, _⟩)
          · exact ⟨h1, by omega⟩
          · exact h
      have hd : Disjoint (P2SetLt m n)
          ((P2SetLt (m + 1) n).filter fun A => finsetToMask (A ∩ S11Finset) = m) :=
        Finset.disjoint_left.mpr fun A h1 h2 => by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2; omega
      conv_lhs => rw [heq, Finset.card_union_of_disjoint hd]
    unfold goMaskUBS11
    by_cases hgood : isGoodMask11 m = true
    · simp only [hgood, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmsl := maskSumLen11_eq ⟨m, hm_lt⟩
      by_cases hsB : (maskSumLen11 m).1 ≤ 79
      · simp only [show ¬((maskSumLen11 m).1 > 79) by omega, ↓reduceIte]
        -- Identify the `= m` slices with `pT_fn` and `ex_fn`!
        let sB := (maskSumLen11 m).1
        let lenB := (maskSumLen11 m).2
        let pT_fn : ℕ → ℕ := fun n =>
          shiftSubsetCount sB (T10Finset.filter fun x => isForbT10 m x = false) n
        let ex_fn : ℕ → ℕ := fun n =>
          if lenB = 3 then
            (T10Finset.filter fun x => isForbT10 m x = true ∧ sB + x = n).card
          else 0
        have hpT_slice : ∀ n ≤ 79,
            ((S11T10GoodLt (m + 1) n).filter fun A => finsetToMask (A ∩ S11Finset) = m).card = pT_fn n := by
          intro n _
          dsimp only [pT_fn, shiftSubsetCount]
          have hdisjST : Disjoint S11Finset T10Finset := forbMasksT10_props.2.2.1
          by_cases hle : sB ≤ n
          · rw [if_pos hle]
            unfold subsetCount
            refine Finset.card_bij (fun A _ => A ∩ T10Finset) ?_ ?_ ?_
            · intro A hA
              rw [Finset.mem_filter] at hA
              rcases hA with ⟨hA_S, hAm⟩
              rw [S11T10GoodLt, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hA_S
              rcases hA_S with ⟨⟨hA_sub, hA_sum⟩, _, _, hnoforb⟩
              have hAS : A ∩ S11Finset = maskToFinset m := by
                rw [← hAm, maskToFinset_finsetToMask Finset.inter_subset_right]
              have hA_split : A = (A ∩ S11Finset) ∪ (A ∩ T10Finset) := by
                ext x; simp only [Finset.mem_union, Finset.mem_inter]
                exact ⟨fun hx => (Finset.mem_union.mp (hA_sub hx)).elim
                  (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩),
                  fun h => h.elim And.left And.left⟩
              have hdA : Disjoint (A ∩ S11Finset) (A ∩ T10Finset) :=
                Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjST
              have hsum_split : (A ∩ S11Finset).sum id + (A ∩ T10Finset).sum id = n := by
                rw [← Finset.sum_union hdA, ← hA_split, hA_sum]
              have hmsl1 : (maskSumLen11 m).1 = (maskToFinset m).sum id := hmsl.1
              rw [hAS, ← hmsl1] at hsum_split
              have hsB_eq : sB = (maskSumLen11 m).1 := rfl
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by omega⟩
              intro x hx
              exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).2, hAm ▸ hnoforb x hx⟩
            · intro A1 h1 A2 h2 heq
              have hA1_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
              have hA2_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1
              have h1m := (Finset.mem_filter.mp h1).2
              have h2m := (Finset.mem_filter.mp h2).2
              have hAS1 : A1 ∩ S11Finset = maskToFinset m := by
                rw [← h1m, maskToFinset_finsetToMask Finset.inter_subset_right]
              have hAS2 : A2 ∩ S11Finset = maskToFinset m := by
                rw [← h2m, maskToFinset_finsetToMask Finset.inter_subset_right]
              ext x
              constructor
              · intro hx
                rcases Finset.mem_union.mp (hA1_sub hx) with hxS | hxT
                · have : x ∈ A2 ∩ S11Finset := hAS2.symm ▸ hAS1 ▸ Finset.mem_inter.mpr ⟨hx, hxS⟩
                  exact (Finset.mem_inter.mp this).1
                · have : x ∈ A2 ∩ T10Finset := heq ▸ Finset.mem_inter.mpr ⟨hx, hxT⟩
                  exact (Finset.mem_inter.mp this).1
              · intro hx
                rcases Finset.mem_union.mp (hA2_sub hx) with hxS | hxT
                · have : x ∈ A1 ∩ S11Finset := hAS1.symm ▸ hAS2 ▸ Finset.mem_inter.mpr ⟨hx, hxS⟩
                  exact (Finset.mem_inter.mp this).1
                · have : x ∈ A1 ∩ T10Finset := heq.symm ▸ Finset.mem_inter.mpr ⟨hx, hxT⟩
                  exact (Finset.mem_inter.mp this).1
            · intro T hT
              rw [Finset.mem_filter, Finset.mem_powerset] at hT
              rcases hT with ⟨hT_sub, hT_sum⟩
              have hT_T10 : T ⊆ T10Finset := fun x hx => (Finset.mem_filter.mp (hT_sub hx)).1
              have hdBT : Disjoint (maskToFinset m) T :=
                Disjoint.mono (maskToFinset_subset_S11 m) hT_T10 hdisjST
              have hAS : (maskToFinset m ∪ T) ∩ S11Finset = maskToFinset m := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union]
                exact ⟨fun ⟨h, hxS⟩ => h.elim id fun hxT =>
                  absurd hxS (Finset.disjoint_right.mp hdisjST (hT_T10 hxT)),
                  fun hx => ⟨Or.inl hx, maskToFinset_subset_S11 m hx⟩⟩
              have hAT : (maskToFinset m ∪ T) ∩ T10Finset = T := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union]
                exact ⟨fun ⟨h, hxT⟩ => h.elim (fun hxB =>
                  absurd hxT (Finset.disjoint_left.mp hdisjST (maskToFinset_subset_S11 m hxB))) id,
                  fun hx => ⟨Or.inr hx, hT_T10 hx⟩⟩
              refine ⟨maskToFinset m ∪ T, ?_, hAT⟩
              rw [Finset.mem_filter, S11T10GoodLt, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset,
                  hAS, finsetToMask_maskToFinset hm_lt, hAT]
              refine ⟨⟨⟨Finset.union_subset_union (maskToFinset_subset_S11 m) hT_T10, ?_⟩,
                by omega, hgood, fun x hx => (Finset.mem_filter.mp (hT_sub hx)).2⟩, rfl⟩
              rw [Finset.sum_union hdBT, ← hmsl.1, hT_sum]
              dsimp only [sB]; omega
          · rw [if_neg hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro A hA hAm
            have hA_sum := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
            have hAS : A ∩ S11Finset = maskToFinset m := by
              rw [← hAm, maskToFinset_finsetToMask Finset.inter_subset_right]
            have hle_sum : (A ∩ S11Finset).sum id ≤ A.sum id :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => Nat.zero_le _)
            have hmsl1 : (maskSumLen11 m).1 = (maskToFinset m).sum id := hmsl.1
            rw [hAS, ← hmsl1, hA_sum] at hle_sum
            have hsB_eq : sB = (maskSumLen11 m).1 := rfl
            omega
        have hex_slice : ∀ n ≤ 79,
            ((P2SetLt (m + 1) n).filter fun A => finsetToMask (A ∩ S11Finset) = m).card = ex_fn n := by
          intro n hn79
          dsimp only [ex_fn]
          have hdisjST : Disjoint S11Finset T10Finset := forbMasksT10_props.2.2.1
          by_cases hl3 : lenB = 3
          · rw [if_pos hl3]
            refine Finset.card_bij
              (fun A _ => (A ∩ T10Finset).sum id) ?_ ?_ ?_
            · intro A hA
              rw [Finset.mem_filter, P2SetLt, Finset.mem_filter, P2Set, Finset.mem_filter, Finset.mem_filter] at hA
              rcases hA with ⟨⟨⟨⟨_, hA_sum⟩, _, _, x, hxT, hxforb, hAeq⟩, _⟩, hAm⟩
              have hAS : A ∩ S11Finset = maskToFinset m := by
                rw [← hAm, maskToFinset_finsetToMask Finset.inter_subset_right]
              have hAT : A ∩ T10Finset = {x} := by
                ext y; rw [hAeq, Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
                exact ⟨fun ⟨h, hyT⟩ => h.elim (fun hyS =>
                  absurd hyT (Finset.disjoint_left.mp hdisjST (Finset.mem_inter.mp hyS).2)) id,
                  fun hy => by subst hy; exact ⟨Or.inr rfl, hxT⟩⟩
              rw [hAT, Finset.sum_singleton, id_eq]
              have hdBx : Disjoint (A ∩ S11Finset) {x} :=
                Finset.disjoint_singleton_right.mpr fun h =>
                  Finset.disjoint_left.mp hdisjST (Finset.mem_inter.mp h).2 hxT
              have hsum : (A ∩ S11Finset).sum id + x = n := by
                have := congrArg (fun S : Finset ℕ => S.sum id) hAeq
                rw [hA_sum, Finset.sum_union hdBx, Finset.sum_singleton, id_eq] at this
                exact this.symm
              rw [hAS, ← hmsl.1] at hsum
              exact Finset.mem_filter.mpr ⟨hxT, hAm ▸ hxforb, hsum⟩
            · intro A1 h1 A2 h2 heq
              have h1m := (Finset.mem_filter.mp h1).2
              have h2m := (Finset.mem_filter.mp h2).2
              rcases (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2 with
                ⟨_, _, x1, hx1T, _, hA1eq⟩
              rcases (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2 with
                ⟨_, _, x2, hx2T, _, hA2eq⟩
              have hAT1 : A1 ∩ T10Finset = {x1} := by
                ext y; rw [hA1eq, Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
                exact ⟨fun ⟨h, hyT⟩ => h.elim (fun hyS =>
                  absurd hyT (Finset.disjoint_left.mp hdisjST (Finset.mem_inter.mp hyS).2)) id,
                  fun hy => by subst hy; exact ⟨Or.inr rfl, hx1T⟩⟩
              have hAT2 : A2 ∩ T10Finset = {x2} := by
                ext y; rw [hA2eq, Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
                exact ⟨fun ⟨h, hyT⟩ => h.elim (fun hyS =>
                  absurd hyT (Finset.disjoint_left.mp hdisjST (Finset.mem_inter.mp hyS).2)) id,
                  fun hy => by subst hy; exact ⟨Or.inr rfl, hx2T⟩⟩
              rw [hAT1, hAT2, Finset.sum_singleton, Finset.sum_singleton, id_eq, id_eq] at heq
              subst heq
              have hAS1 : A1 ∩ S11Finset = maskToFinset m := by
                rw [← h1m, maskToFinset_finsetToMask Finset.inter_subset_right]
              have hAS2 : A2 ∩ S11Finset = maskToFinset m := by
                rw [← h2m, maskToFinset_finsetToMask Finset.inter_subset_right]
              rw [hA1eq, hA2eq, hAS1, hAS2]
            · intro x hx
              rw [Finset.mem_filter] at hx
              rcases hx with ⟨hxT, hxforb, hsum⟩
              have hdBx : Disjoint (maskToFinset m) {x} :=
                Finset.disjoint_singleton_right.mpr fun h =>
                  Finset.disjoint_left.mp hdisjST (maskToFinset_subset_S11 m h) hxT
              have hAS : (maskToFinset m ∪ {x}) ∩ S11Finset = maskToFinset m := by
                ext y; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
                exact ⟨fun ⟨h, hyS⟩ => h.elim id fun hyx =>
                  absurd hxT (Finset.disjoint_left.mp hdisjST (hyx ▸ hyS)),
                  fun hy => ⟨Or.inl hy, maskToFinset_subset_S11 m hy⟩⟩
              have hAT : (maskToFinset m ∪ {x}) ∩ T10Finset = {x} := by
                ext y; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
                exact ⟨fun ⟨h, hyT⟩ => h.elim (fun hyB =>
                  absurd hyT (Finset.disjoint_left.mp hdisjST (maskToFinset_subset_S11 m hyB))) id,
                  fun hy => by subst hy; exact ⟨Or.inr rfl, hxT⟩⟩
              refine ⟨maskToFinset m ∪ {x}, ?_, by rw [hAT, Finset.sum_singleton, id_eq]⟩
              rw [Finset.mem_filter, P2SetLt, Finset.mem_filter, P2Set, Finset.mem_filter, Finset.mem_filter,
                  Finset.mem_powerset, hAS, finsetToMask_maskToFinset hm_lt]
              have hx79 : x ∈ Finset.Icc 1 79 :=
                Finset.mem_Icc.mpr (forbMasksT10_props.2.2.2.1 x hxT)
              refine ⟨⟨⟨⟨Finset.union_subset (Finset.Subset.trans (maskToFinset_subset_S11 m) S11Finset_subset_Icc79)
                (Finset.singleton_subset_iff.mpr hx79), ?_⟩,
                hgood, by rw [← hmsl.2]; exact hl3, x, hxT, hxforb, rfl⟩, by omega⟩, rfl⟩
              rw [Finset.sum_union hdBx, ← hmsl.1, Finset.sum_singleton, id_eq]
              exact hsum
          · rw [if_neg hl3, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro A hA hAm
            have hcard3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.2.1
            have hAS : A ∩ S11Finset = maskToFinset m := by
              rw [← hAm, maskToFinset_finsetToMask Finset.inter_subset_right]
            rw [hAS, ← hmsl.2] at hcard3
            exact hl3 hcard3
        have hacc_ex_bound : ∀ n ≤ 79, fE n + ex_fn n < base := by
          intro n hn
          rw [← hex_slice n hn]
          have := hfE n hn; rw [hsplit_P2 n] at this; omega
        have hinner := inner_fold_forbMasksT10 hb hD hm_lt hgood hsB fE hacc_ex_bound
        dsimp only at hinner
        rw [hinner]
        have hadd_poly : (encodePoly base 79 fP + encodePoly base 79 pT_fn) % base ^ 80 =
            encodePoly base 79 (fun n => fP n + pT_fn n) := by
          have hsum_poly : encodePoly base 79 fP + encodePoly base 79 pT_fn =
              encodePoly base 79 (fun n => fP n + pT_fn n) := by
            unfold encodePoly; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun n _ => by ring
          rw [hsum_poly]
          exact Nat.mod_eq_of_lt (encodePoly_lt hb fun n hn => by
            rw [← hpT_slice n hn]; have := hfP n hn; rw [hsplit_S n] at this; omega)
        rw [hadd_poly]
        have hfP' : ∀ n ≤ 79, (fP n + pT_fn n) + (S11T10GoodLt m n).card < base := by
          intro n hn; rw [← hpT_slice n hn]; have := hfP n hn; rw [hsplit_S n] at this; omega
        have hfE' : ∀ n ≤ 79, (fE n + ex_fn n) + (P2SetLt m n).card < base := by
          intro n hn; rw [← hex_slice n hn]; have := hfE n hn; rw [hsplit_P2 n] at this; omega
        rw [ih (by omega) _ _ hfP' hfE']
        exact congrArg₂ Prod.mk
          (encodePoly_congr (base := base) (N := 79) fun n hn79 => by
            rw [hsplit_S n, hpT_slice n hn79]; omega)
          (encodePoly_congr (base := base) (N := 79) fun n hn79 => by
            rw [hsplit_P2 n, hex_slice n hn79]; omega)
      · -- sB > 79: both `= m` slices are empty for all `n ≤ 79`!
        simp only [show (maskSumLen11 m).1 > 79 by omega, ↓reduceIte]
        have hmsl1 : (maskSumLen11 m).1 = (maskToFinset m).sum id := hmsl.1
        have hS_eq : ∀ n ≤ 79, (S11T10GoodLt (m + 1) n).card = (S11T10GoodLt m n).card := by
          intro n hn
          rw [hsplit_S n]
          have h0 : ((S11T10GoodLt (m + 1) n).filter fun A => finsetToMask (A ∩ S11Finset) = m).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro A hA hAm
            have hA_sum := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
            have hAS : A ∩ S11Finset = maskToFinset m := by
              rw [← hAm, maskToFinset_finsetToMask Finset.inter_subset_right]
            have hle_sum : (A ∩ S11Finset).sum id ≤ A.sum id :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => Nat.zero_le _)
            rw [hAS, ← hmsl1, hA_sum] at hle_sum; omega
          omega
        have hP2_eq : ∀ n ≤ 79, (P2SetLt (m + 1) n).card = (P2SetLt m n).card := by
          intro n hn
          rw [hsplit_P2 n]
          have h0 : ((P2SetLt (m + 1) n).filter fun A => finsetToMask (A ∩ S11Finset) = m).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro A hA hAm
            have hA_sum := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2
            have hAS : A ∩ S11Finset = maskToFinset m := by
              rw [← hAm, maskToFinset_finsetToMask Finset.inter_subset_right]
            have hle_sum : (A ∩ S11Finset).sum id ≤ A.sum id :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => Nat.zero_le _)
            rw [hAS, ← hmsl1, hA_sum] at hle_sum; omega
          omega
        rw [ih (by omega) fP fE (fun n hn => by rw [← hS_eq n hn]; exact hfP n hn)
          (fun n hn => by rw [← hP2_eq n hn]; exact hfE n hn)]
        exact congrArg₂ Prod.mk
          (encodePoly_congr (base := base) (N := 79) fun n hn79 => congrArg (fP n + ·) (hS_eq n hn79).symm)
          (encodePoly_congr (base := base) (N := 79) fun n hn79 => congrArg (fE n + ·) (hP2_eq n hn79).symm)
    · -- `!isGoodMask11 m`: both `= m` slices are empty!
      simp only [Bool.not_eq_true] at hgood
      simp only [hgood, Bool.not_false, ↓reduceIte]
      have hS_eq : ∀ n, (S11T10GoodLt (m + 1) n).card = (S11T10GoodLt m n).card := by
        intro n; rw [hsplit_S n]
        have h0 : ((S11T10GoodLt (m + 1) n).filter fun A => finsetToMask (A ∩ S11Finset) = m).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro A hA hAm
          have hg := (Finset.mem_filter.mp hA).2.2.1
          rw [hAm, hgood] at hg; cases hg
        omega
      have hP2_eq : ∀ n, (P2SetLt (m + 1) n).card = (P2SetLt m n).card := by
        intro n; rw [hsplit_P2 n]
        have h0 : ((P2SetLt (m + 1) n).filter fun A => finsetToMask (A ∩ S11Finset) = m).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro A hA hAm
          have hg := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1
          rw [hAm, hgood] at hg; cases hg
        omega
      rw [ih (by omega) fP fE (fun n hn => by rw [← hS_eq n]; exact hfP n hn)
        (fun n hn => by rw [← hP2_eq n]; exact hfE n hn)]
      exact congrArg₂ Prod.mk
        (encodePoly_congr (base := base) (N := 79) fun n _ => congrArg (fP n + ·) (hS_eq n).symm)
        (encodePoly_congr (base := base) (N := 79) fun n _ => congrArg (fE n + ·) (hP2_eq n).symm)

/-- Convolution of `subsetCount baseAvailFinset` and `S11T10GoodLt 2048` equals `(P3Set n).card`. -/
private lemma conv_base_S11T10_eq_P3 (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), subsetCount baseAvailFinset i * (S11T10GoodLt 2048 (n - i)).card =
      (P3Set n).card := by
  let RHS := (Finset.range (n + 1)).sigma fun i =>
    (baseAvailFinset.powerset.filter fun A => A.sum id = i) ×ˢ S11T10GoodLt 2048 (n - i)
  have hRHS : RHS.card = ∑ i ∈ Finset.range (n + 1),
      subsetCount baseAvailFinset i * (S11T10GoodLt 2048 (n - i)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.card_product _ _
  rw [← hRHS]
  have hdisj_BS : Disjoint baseAvailFinset S11Finset := baseAvail_props.2.2.1
  have hdisj_BT : Disjoint baseAvailFinset T10Finset := baseAvail_props.2.2.2.1
  have hdisj_B_ST : Disjoint baseAvailFinset (S11Finset ∪ T10Finset) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_BS, hdisj_BT⟩
  have hunion79 : baseAvailFinset ∪ (S11Finset ∪ T10Finset) = Finset.Icc 1 79 := by
    rw [← Finset.union_assoc]; exact baseAvail_props.2.2.2.2
  refine (Finset.card_bij
    (fun A _ => ⟨(A ∩ baseAvailFinset).sum id, (A ∩ baseAvailFinset, A ∩ (S11Finset ∪ T10Finset))⟩)
    ?_ ?_ ?_).symm
  · intro A hA
    rw [P3Set, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hA
    rcases hA with ⟨⟨hA_sub, hA_sum⟩, hgood, hnoforb⟩
    have hA_split : A = (A ∩ baseAvailFinset) ∪ (A ∩ (S11Finset ∪ T10Finset)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hx => by
        have hx' : x ∈ baseAvailFinset ∪ (S11Finset ∪ T10Finset) := hunion79.symm ▸ hA_sub hx
        rcases Finset.mem_union.mp hx' with hB | hST
        · exact Or.inl ⟨hx, hB⟩
        · exact Or.inr ⟨hx, Finset.mem_union.mp hST⟩,
        fun h => h.elim And.left And.left⟩
    have hdA : Disjoint (A ∩ baseAvailFinset) (A ∩ (S11Finset ∪ T10Finset)) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_B_ST
    have hsum_split : (A ∩ baseAvailFinset).sum id + (A ∩ (S11Finset ∪ T10Finset)).sum id = n := by
      rw [← Finset.sum_union hdA, ← hA_split, hA_sum]
    have hAS_eq : (A ∩ (S11Finset ∪ T10Finset)) ∩ S11Finset = A ∩ S11Finset := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨⟨hxA, _⟩, hxS⟩ => ⟨hxA, hxS⟩, fun ⟨hxA, hxS⟩ => ⟨⟨hxA, Or.inl hxS⟩, hxS⟩⟩
    have hAT_eq : (A ∩ (S11Finset ∪ T10Finset)) ∩ T10Finset = A ∩ T10Finset := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨⟨hxA, _⟩, hxT⟩ => ⟨hxA, hxT⟩, fun ⟨hxA, hxT⟩ => ⟨⟨hxA, Or.inr hxT⟩, hxT⟩⟩
    rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_powerset,
        S11T10GoodLt, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, hAS_eq, hAT_eq]
    dsimp only
    exact ⟨by omega, ⟨Finset.inter_subset_right, rfl⟩,
      ⟨⟨Finset.inter_subset_right, by omega⟩, finsetToMask_lt _, hgood, hnoforb⟩⟩
  · intro A1 h1 A2 h2 heq
    have hA1_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    have hA2_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
    have hpair : (A1 ∩ baseAvailFinset, A1 ∩ (S11Finset ∪ T10Finset)) =
        (A2 ∩ baseAvailFinset, A2 ∩ (S11Finset ∪ T10Finset)) := eq_of_heq (Sigma.mk.inj heq).2
    rcases Prod.mk.inj hpair with ⟨hB_eq, hST_eq⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hunion79.symm ▸ hA1_sub hx) with hB | hST
      · exact (Finset.mem_inter.mp (hB_eq ▸ Finset.mem_inter.mpr ⟨hx, hB⟩)).1
      · exact (Finset.mem_inter.mp (hST_eq ▸ Finset.mem_inter.mpr ⟨hx, hST⟩)).1
    · intro hx
      rcases Finset.mem_union.mp (hunion79.symm ▸ hA2_sub hx) with hB | hST
      · exact (Finset.mem_inter.mp (hB_eq.symm ▸ Finset.mem_inter.mpr ⟨hx, hB⟩)).1
      · exact (Finset.mem_inter.mp (hST_eq.symm ▸ Finset.mem_inter.mpr ⟨hx, hST⟩)).1
  · intro ⟨i, ⟨B, C⟩⟩ hBC
    rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_powerset,
        S11T10GoodLt, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hBC
    dsimp only at hBC
    rcases hBC with ⟨hi, ⟨hB_sub, hB_sum⟩, ⟨⟨hC_sub, hC_sum⟩, _, hgood, hnoforb⟩⟩
    have hdBC : Disjoint B C := Disjoint.mono hB_sub hC_sub hdisj_B_ST
    have hAB : (B ∪ C) ∩ baseAvailFinset = B := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxB⟩ => h.elim id fun hxC =>
        absurd hxB (Finset.disjoint_right.mp hdisj_B_ST (hC_sub hxC)),
        fun hx => ⟨Or.inl hx, hB_sub hx⟩⟩
    have hAC : (B ∪ C) ∩ (S11Finset ∪ T10Finset) = C := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxB | hxC, hxST⟩
        · exact absurd (Finset.mem_union.mpr hxST) (Finset.disjoint_left.mp hdisj_B_ST (hB_sub hxB))
        · exact hxC
      · intro hxC; exact ⟨Or.inr hxC, Finset.mem_union.mp (hC_sub hxC)⟩
    have hAS : (B ∪ C) ∩ S11Finset = C ∩ S11Finset := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxS⟩ => ⟨h.elim (fun hxB =>
        absurd hxS (Finset.disjoint_left.mp hdisj_BS (hB_sub hxB))) id, hxS⟩,
        fun ⟨hxC, hxS⟩ => ⟨Or.inr hxC, hxS⟩⟩
    have hAT : (B ∪ C) ∩ T10Finset = C ∩ T10Finset := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxT⟩ => ⟨h.elim (fun hxB =>
        absurd hxT (Finset.disjoint_left.mp hdisj_BT (hB_sub hxB))) id, hxT⟩,
        fun ⟨hxC, hxT⟩ => ⟨Or.inr hxC, hxT⟩⟩
    refine ⟨B ∪ C, ?_, ?_⟩
    · rw [P3Set, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, hAS, hAT]
      refine ⟨⟨hunion79 ▸ Finset.union_subset_union hB_sub hC_sub, ?_⟩, hgood, hnoforb⟩
      rw [Finset.sum_union hdBC, hB_sum, hC_sum]; omega
    · simp only [hAB, hAC, hB_sum]

/-- `computeUBS11Fast` encodes `(P3Set n).card + (P2Set n).card + (P1Set n).card` in base `2 ^ 26`. -/
private lemma computeUBS11Fast_eq_encodePoly :
    computeUBS11Fast = encodePoly (2 ^ 26) 79 (fun n => (P3Set n).card + (P2Set n).card + (P1Set n).card) := by
  have hgBase_gen : ∀ base : ℕ, 1 ≤ base → (∀ n ≤ 79, D n < base) →
      baseAvailList.foldl (fun acc x => (acc + acc * base ^ x) % base ^ 80) 1 =
        encodePoly base 79 (subsetCount baseAvailFinset) := by
    intro base hb hD
    have hinit : (1 : ℕ) = encodePoly base 79 (shiftSubsetCount 0 ∅) := by
      rw [encodePoly_shiftSubsetCount_empty (by omega), pow_zero]
    have hB79 : baseAvailFinset ⊆ Finset.Icc 1 79 := by
      rw [← baseAvail_props.2.2.2.2]
      exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hU : (∅ ∪ baseAvailList.toFinset : Finset ℕ) = baseAvailFinset := Finset.empty_union _
    have hstep := foldl_kron_shift (N := 79) hb baseAvailList ∅ baseAvail_props.1
      (fun x hx => (baseAvail_props.2.1 x hx).1) (Finset.disjoint_empty_left _)
      (fun m hm => by
        rw [hU, show shiftSubsetCount 0 baseAvailFinset m = subsetCount baseAvailFinset m by
          simp [shiftSubsetCount]]
        exact lt_of_le_of_lt (subsetCount_le_D hB79 hm) (hD m hm))
    rw [← hinit] at hstep
    rw [show (80 : ℕ) = 79 + 1 from rfl, hstep]
    refine encodePoly_congr (base := base) (N := 79) fun m _ => ?_
    rw [hU]; simp [shiftSubsetCount]
  have hcombine : ∀ base : ℕ, 1 ≤ base → (∀ n ≤ 79, D n < base) →
      ((encodePoly base 79 (subsetCount baseAvailFinset) *
        encodePoly base 79 (fun n => 0 + (S11T10GoodLt 2048 n).card)) % base ^ 80) +
        encodePoly base 79 (fun n => 0 + (P2SetLt 2048 n).card) + d4BadS11Poly base =
      encodePoly base 79 (fun n => (P3Set n).card + (P2Set n).card + (P1Set n).card) := by
    intro base hb hD
    have hconv : ∀ n ≤ 79,
        (∑ i ∈ Finset.range (n + 1), subsetCount baseAvailFinset i * (0 + (S11T10GoodLt 2048 (n - i)).card)) =
        (P3Set n).card := by
      intro n _; simp only [zero_add]; exact conv_base_S11T10_eq_P3 n
    have hmul : (encodePoly base 79 (subsetCount baseAvailFinset) *
        encodePoly base 79 (fun n => 0 + (S11T10GoodLt 2048 n).card)) % base ^ 80 =
        encodePoly base 79 (fun n => (P3Set n).card) := by
      rw [encodePoly_mul_mod hb (fun n hn => by
        rw [hconv n hn]
        have := card_P1_add_P2_add_P3_le_D hn
        exact lt_of_le_of_lt (by omega) (hD n hn))]
      refine encodePoly_congr (base := base) (N := 79) fun n hn => hconv n hn
    rw [hmul, d4BadS11Poly_eq_encodePoly base]
    have hP2_full : ∀ n, P2SetLt 2048 n = P2Set n := by
      intro n; ext A; simp [P2SetLt, finsetToMask_lt]
    unfold encodePoly
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only; rw [hP2_full n]; ring
  have hgen : ∀ (base : ℕ), 1 ≤ base → (∀ n ≤ 79, D n < base) →
      computeUBS11FastGen base =
        encodePoly base 79 (fun n => (P3Set n).card + (P2Set n).card + (P1Set n).card) := by
    intro base hb hD
    have h0 : (0 : ℕ) = encodePoly base 79 (fun _ => 0) := by unfold encodePoly; simp
    have hgo := goMaskUBS11_eq_encodePoly hb hD 2048 le_rfl (fun _ => 0) (fun _ => 0)
      (fun n hn => by rw [zero_add]; exact lt_of_le_of_lt (S11T10GoodLt_le_D hn) (hD n hn))
      (fun n hn => by rw [zero_add]; exact lt_of_le_of_lt (P2SetLt_le_D hn) (hD n hn))
    rw [← h0] at hgo
    have hgB := hgBase_gen base hb hD
    set gBVal := encodePoly base 79 (subsetCount baseAvailFinset)
    set sPVal := encodePoly base 79 (fun n => 0 + (S11T10GoodLt 2048 n).card)
    set sEVal := encodePoly base 79 (fun n => 0 + (P2SetLt 2048 n).card)
    have hgo' : goMaskUBS11 base (base ^ 80) 2048 0 0 = (sPVal, sEVal) := hgo
    have hgB' : baseAvailList.foldl (fun acc x => (acc + acc * base ^ x) % base ^ 80) 1 = gBVal := hgB
    rw [computeUBS11FastGen.eq_def]
    dsimp only
    have hba : ((List.range 79).filterMap fun i =>
        if !inS11orT10 (i + 1) then some (i + 1) else none) = baseAvailList := rfl
    rw [hba, hgB', hgo']
    exact hcombine base hb hD
  exact hgen (2 ^ 26) Nat.one_le_two_pow (fun n hn => D_lt_pow_26 (by omega))

private lemma computeUBS11Fast_coeff {n : ℕ} (hn : n ≤ 79) :
    (computeUBS11Fast / (2 ^ 26) ^ n) % (2 ^ 26) =
      (P3Set n).card + (P2Set n).card + (P1Set n).card := by
  have hgen : ∀ base : ℕ, 1 ≤ base →
      (∀ m ≤ 79, (P3Set m).card + (P2Set m).card + (P1Set m).card < base) →
      (encodePoly base 79 (fun m => (P3Set m).card + (P2Set m).card + (P1Set m).card) / base ^ n) % base =
        (P3Set n).card + (P2Set n).card + (P1Set n).card := by
    intro base hb hlt
    rw [encodePoly_div_pow hb hn hlt]
    have hmod := encodePoly_mod_pow (base := base) (N := 79 - n) (k := 0)
      (f := fun j => (P3Set (n + j)).card + (P2Set (n + j)).card + (P1Set (n + j)).card)
      hb (Nat.zero_le _) (fun m hm => hlt (n + m) (by omega))
    simpa [encodePoly, pow_one] using hmod
  rw [computeUBS11Fast_eq_encodePoly]
  refine hgen (2 ^ 26) Nat.one_le_two_pow fun m hm => ?_
  have hle : (P3Set m).card + (P2Set m).card + (P1Set m).card ≤ D m := by
    have := card_P1_add_P2_add_P3_le_D hm; omega
  exact lt_of_le_of_lt hle (D_lt_pow_26 (by omega))

/-! ### Part 5: Odd Witness Soundness (`extraWitnesses`) -/

private lemma powersetCard_succ_zero_eq (k : ℕ) :
    Multiset.powersetCard (k + 1) (0 : Multiset ℕ) = 0 :=
  Multiset.card_eq_zero.mp (by simp)

private lemma pre3Pairs_coe (a : ℕ) (l : List ℕ) :
    (pre3Pairs a l : Multiset ℕ) = (((l : Multiset ℕ).powersetCard 2).map (cons a)).map Multiset.prod := by
  induction l with
  | nil =>
    simp only [pre3Pairs, Multiset.coe_nil, powersetCard_succ_zero_eq 1, Multiset.map_zero]
  | cons b ys ih =>
    have hcons : ((b :: ys : List ℕ) : Multiset ℕ) = b ::ₘ (ys : Multiset ℕ) := rfl
    simp only [pre3Pairs, ← Multiset.coe_add, ih, hcons, Multiset.powersetCard_cons,
      Multiset.map_add, Multiset.map_map, Function.comp_def]
    rw [add_comm]
    congr 1
    clear ih hcons
    induction ys with
    | nil =>
      simp only [List.map_nil, Multiset.coe_nil, powersetCard_succ_zero_eq 0, Multiset.map_zero]
    | cons c zs ihz =>
      have hcons2 : ((c :: zs : List ℕ) : Multiset ℕ) = c ::ₘ (zs : Multiset ℕ) := rfl
      have hcons3 : ((a * b * c :: List.map (fun c => a * b * c) zs : List ℕ) : Multiset ℕ) =
          (a * b * c) ::ₘ ((List.map (fun c => a * b * c) zs : List ℕ) : Multiset ℕ) := rfl
      simp only [List.map_cons, hcons2, hcons3, Multiset.powersetCard_cons,
        Multiset.map_add, Multiset.prod_cons] at ihz ⊢
      rw [ihz, add_comm]
      have hpow0 : Multiset.powersetCard 0 (zs : Multiset ℕ) = {0} :=
        Multiset.powersetCard_zero_left _
      rw [hpow0]
      simp [mul_assoc]

private lemma pre3List_coe (l : List ℕ) :
    (pre3List l : Multiset ℕ) = ((l : Multiset ℕ).powersetCard 3).map Multiset.prod := by
  induction l with
  | nil =>
    simp only [pre3List, Multiset.coe_nil, powersetCard_succ_zero_eq 2, Multiset.map_zero]
  | cons a rest ih =>
    have hcons : ((a :: rest : List ℕ) : Multiset ℕ) = a ::ₘ (rest : Multiset ℕ) := rfl
    simp only [pre3List, ← Multiset.coe_add, ih, pre3Pairs_coe, hcons,
      Multiset.powersetCard_cons, Multiset.map_add, add_comm]

private lemma insertNat_coe (x : ℕ) (l : List ℕ) :
    (insertNat x l : Multiset ℕ) = x ::ₘ (l : Multiset ℕ) := by
  induction l with
  | nil => simp [insertNat]
  | cons y ys ih =>
    unfold insertNat
    split_ifs
    · rfl
    · change y ::ₘ (insertNat x ys : Multiset ℕ) = x ::ₘ y ::ₘ (ys : Multiset ℕ)
      rw [ih]
      exact Multiset.cons_swap y x _

private lemma insertNat_pairwise (x : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertNat x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertNat]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    unfold insertNat
    split_ifs with hxy
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun z hz => ?_, hl.1, hl.2⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact le_trans hxy (hl.1 z hz')
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hl.2⟩
      have hmem : z ∈ (insertNat x ys : Multiset ℕ) := Multiset.mem_coe.mpr hz
      rw [insertNat_coe, Multiset.mem_cons] at hmem
      rcases hmem with rfl | hz'
      · omega
      · exact hl.1 z (Multiset.mem_coe.mp hz')

private lemma sortNat_coe (l : List ℕ) : (sortNat l : Multiset ℕ) = (l : Multiset ℕ) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortNat, insertNat_coe, ih]

private lemma sortNat_pairwise (l : List ℕ) : (sortNat l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortNat]
  | cons x xs ih => exact insertNat_pairwise x ih

private lemma pre3Sorted_coe (l : List ℕ) :
    (pre3Sorted l : Multiset ℕ) = ((l : Multiset ℕ).powersetCard 3).map Multiset.prod := by
  rw [pre3Sorted, sortNat_coe, pre3List_coe]

private lemma pre3Sorted_pairwise (l : List ℕ) : (pre3Sorted l).Pairwise (· ≤ ·) :=
  sortNat_pairwise _

private lemma listLt_irrefl (l : List ℕ) : listLt l l = false := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [listLt, ih]

private lemma listLt_trans : ∀ {l1 l2 l3 : List ℕ},
    listLt l1 l2 = true → listLt l2 l3 = true → listLt l1 l3 = true := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 l3 h12 h23
    cases l2 with
    | nil => simp [listLt] at h12
    | cons _ _ =>
      cases l3 with
      | nil => simp [listLt] at h23
      | cons _ _ => rfl
  | cons a as ih =>
    intro l2 l3 h12 h23
    cases l2 with
    | nil => simp [listLt] at h12
    | cons b bs =>
      cases l3 with
      | nil => simp [listLt] at h23
      | cons c cs =>
        unfold listLt at h12 h23 ⊢
        simp only [beq_iff_eq] at h12 h23 ⊢
        split_ifs at h12 h23 ⊢
        all_goals first | rfl | exact ih h12 h23 | omega

private lemma isStrictlySorted_pairwise : ∀ {L : List (List ℕ)},
    isStrictlySorted L = true → L.Pairwise (fun x y => listLt x y = true) := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons x rest ih =>
    intro h
    cases rest with
    | nil => simp
    | cons y ys =>
      unfold isStrictlySorted at h
      simp only [Bool.and_eq_true] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨hpw.1, hpw.2⟩⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h.1
      · exact listLt_trans h.1 (hpw.1 z hz')

private lemma isStrictlySorted_nodup {L : List (List ℕ)} (h : isStrictlySorted L = true) :
    L.Nodup := by
  have hpw := isStrictlySorted_pairwise h
  exact hpw.imp fun {x y} hlt heq => by subst heq; rw [listLt_irrefl] at hlt; cases hlt

private lemma eq_of_pairwise_le_of_coe_eq {l1 l2 : List ℕ}
    (h1 : l1.Pairwise (· ≤ ·)) (h2 : l2.Pairwise (· ≤ ·))
    (heq : (l1 : Multiset ℕ) = (l2 : Multiset ℕ)) : l1 = l2 := by
  have hperm : l1.Perm l2 := Multiset.coe_eq_coe.mp heq
  exact hperm.eq_of_pairwise' h1 h2

/-- Unified disjointness: any valid witness `p` has `pre 3 p ≠ 0` and `pre 3 p ≠ pre 3 q` for all
`q ∈ oddsGeTwoOnes n`. -/
private lemma validWitness_disjoint {n : ℕ} (hn : 3 ≤ n) {p : List ℕ} (hv : validWitness n p = true) :
    let part : Nat.Partition n :=
      { parts := (p : Multiset ℕ)
        parts_pos := fun {x} hx => by
          unfold validWitness at hv
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
          exact (hv.1.1.1 x (Multiset.mem_coe.mp hx)).1
        parts_sum := by
          unfold validWitness at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          simpa using hv.1.1.2 }
    (∀ x ∈ part.parts, Odd x) ∧
    pre 3 part ≠ 0 ∧
    ∀ q ∈ oddsGeTwoOnes n, pre 3 part ≠ pre 3 q := by
  intro part
  have hv' := hv
  unfold validWitness at hv'
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hv'
  rcases hv' with ⟨⟨⟨hall, hsum⟩, hlen3⟩, hdisj_cond⟩
  have hodd : ∀ x ∈ part.parts, Odd x := by
    intro x hx
    have := (hall x (Multiset.mem_coe.mp hx)).2
    exact Nat.odd_iff.mpr this
  have hpre_coe : (pre3Sorted p : Multiset ℕ) = pre 3 part := pre3Sorted_coe p
  have hne0 : pre 3 part ≠ 0 := by
    intro h0
    have hcard : (pre 3 part).card = 0 := by rw [h0]; simp
    rw [pre, Multiset.card_map, Multiset.card_powersetCard] at hcard
    have hpos : 0 < Nat.choose part.parts.card 3 := Nat.choose_pos (by simpa [part] using hlen3)
    omega
  refine ⟨hodd, hne0, fun q hq heq => ?_⟩
  have hq1 : 2 ≤ q.parts.count 1 := (Finset.mem_filter.mp hq).2
  have hq3 : 3 ≤ q.parts.card := three_le_card_of_two_le_count_one hn q hq1
  have hcards : Nat.choose p.length 3 = Nat.choose q.parts.card 3 := by
    have := congrArg Multiset.card heq
    simpa [pre, part] using this
  have hlen_eq : p.length = q.parts.card := choose_three_inj (by omega) (by omega) hcards
  -- Write `q.parts = 1 ::ₘ 1 ::ₘ r`
  have hrep : Multiset.replicate 2 1 ≤ q.parts := Multiset.le_count_iff_replicate_le.mp hq1
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hrep
  have hr_card : r.card = p.length - 2 := by
    have := congrArg Multiset.card hr
    simp only [Multiset.card_add, Multiset.card_replicate] at this
    omega
  have hr_sum : r.sum = n - 2 := by
    have := congrArg Multiset.sum hr
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, q.parts_sum] at this
    omega
  have hq_parts : q.parts = 1 ::ₘ 1 ::ₘ r := by
    rw [hr]; change (1 ::ₘ 1 ::ₘ 0) + r = 1 ::ₘ 1 ::ₘ r; simp
  by_cases hlen_is3 : p.length = 3
  · -- Case `p.length = 3`: `r = {n - 2}`, so `pre 3 q = {n - 2}`, so `pre3Sorted p = [n - 2]`
    have hr1 : r.card = 1 := by omega
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hr1
    have hxn : x = n - 2 := by rw [hx] at hr_sum; simpa using hr_sum
    subst hxn
    have hpre_q : pre 3 q = {n - 2} := by
      rw [pre, hq_parts, hx]
      have hpow1 : ({n - 2} : Multiset ℕ).powersetCard 1 = {{n - 2}} := by
        rw [← Multiset.cons_zero, Multiset.powersetCard_cons, powersetCard_succ_zero_eq 0,
            Multiset.powersetCard_zero_left]
        simp
      simp [Multiset.powersetCard_cons, hpow1]
    have hsorted_eq : pre3Sorted p = [n - 2] :=
      eq_of_pairwise_le_of_coe_eq (pre3Sorted_pairwise p) (by simp)
        (by rw [hpre_coe, heq, hpre_q]; rfl)
    simp only [hlen_is3, ↓reduceIte, bne_iff_ne, ne_eq] at hdisj_cond
    exact hdisj_cond hsorted_eq
  · -- Case `p.length ≥ 4`: every `x ∈ r` is in `pre 3 q = pre 3 part`, so `head ≤ x`
    have hlen_ge4 : 4 ≤ p.length := by omega
    simp only [hlen_is3, ↓reduceIte, decide_eq_true_eq] at hdisj_cond
    have hhead_le : ∀ x ∈ r, (pre3Sorted p).headD 0 ≤ x := by
      intro x hx
      have hx_in_q : x ∈ pre 3 q := by
        rw [pre, Multiset.mem_map]
        refine ⟨1 ::ₘ 1 ::ₘ x ::ₘ 0, Multiset.mem_powersetCard.mpr ⟨?_, by simp⟩, by simp⟩
        rw [hq_parts]
        exact Multiset.cons_le_cons 1 (Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr hx))
      have hx_in_p : x ∈ pre3Sorted p := by
        rw [← Multiset.mem_coe, hpre_coe, heq]; exact hx_in_q
      cases hps : pre3Sorted p with
      | nil => rw [hps] at hx_in_p; cases hx_in_p
      | cons h t =>
        simp only [List.headD_cons]
        have hpw := pre3Sorted_pairwise p
        rw [hps, List.pairwise_cons] at hpw
        rw [hps] at hx_in_p
        rcases List.mem_cons.mp hx_in_p with rfl | ht
        · exact le_rfl
        · exact hpw.1 x ht
    have hsum_ge : r.card * (pre3Sorted p).headD 0 ≤ r.sum := by
      have := Multiset.card_nsmul_le_sum (s := r) (a := (pre3Sorted p).headD 0) hhead_le
      simpa [smul_eq_mul] using this
    rw [hr_card, hr_sum] at hsum_ge
    -- `hdisj_cond : headD * (p.length - 2) > n - 2` contradicts `hsum_ge`
    have hmul_comm : (p.length - 2) * (pre3Sorted p).headD 0 = (pre3Sorted p).headD 0 * (p.length - 2) :=
      mul_comm _ _
    omega

/-- Lower bound on `oddCount 3 n` incorporating `extraWitnesses n`. -/
lemma oddCount_ge_one_add_D_add_witnesses {n : ℕ} (hn1 : 21 ≤ n) (hn2 : n < 80) :
    1 + D (n - 2) + (extraWitnesses n).length ≤ oddCount 3 n := by
  by_cases h48 : n ≤ 48
  · -- Extract witness validity & strict sorting from `small_witnesses_valid`
    have hvalid_all := small_witnesses_valid
    unfold checkWitnessesAll at hvalid_all
    rw [List.all_eq_true] at hvalid_all
    have hi_mem : n - 21 ∈ List.range 28 := List.mem_range.mpr (by omega)
    have hn_chk := hvalid_all (n - 21) hi_mem
    have hn_eq : 21 + (n - 21) = n := by omega
    rw [hn_eq, Bool.and_eq_true] at hn_chk
    rcases hn_chk with ⟨hws_valid, hws_sorted⟩
    rw [List.all_eq_true] at hws_valid
    let ws := extraWitnesses n
    let toPart : List ℕ → Nat.Partition n := fun p =>
      if hv : validWitness n p = true then
        { parts := (p : Multiset ℕ)
          parts_pos := fun {x} hx => by
            unfold validWitness at hv
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
            exact (hv.1.1.1 x (Multiset.mem_coe.mp hx)).1
          parts_sum := by
            unfold validWitness at hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hv
            simpa using hv.1.1.2 }
      else Nat.Partition.indiscrete n
    let WList : List (Multiset ℕ) := ws.map (fun p => pre 3 (toPart p))
    have hW_nodup : WList.Nodup := by
      have hS_nodup : (ws.map pre3Sorted).Nodup := isStrictlySorted_nodup hws_sorted
      have hlen_eq : WList.length = (ws.map pre3Sorted).length := by simp [WList]
      -- `pre 3 (toPart p) = (pre3Sorted p : Multiset ℕ)` for `p ∈ ws`
      have hmap_eq : ∀ p ∈ ws, pre 3 (toPart p) = (pre3Sorted p : Multiset ℕ) := by
        intro p hp
        have hv := hws_valid p hp
        dsimp only [toPart]; simp only [hv, ↓reduceDIte]
        exact (pre3Sorted_coe p).symm
      -- Show `WList` is `Nodup` from `(ws.map pre3Sorted).Nodup`
      have hgen : ∀ (L : List (List ℕ)), (∀ p ∈ L, validWitness n p = true) →
          (L.map pre3Sorted).Nodup → (L.map (fun p => pre 3 (toPart p))).Nodup := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons a rest ih =>
          intro hval hnd
          rw [List.map_cons, List.nodup_cons] at hnd ⊢
          refine ⟨fun hmem => ?_, ih (fun p hp => hval p (List.mem_cons_of_mem a hp)) hnd.2⟩
          rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
          have hva := hval a (List.mem_cons_self ..)
          have hvb := hval b (List.mem_cons_of_mem a hb)
          have hpa : pre 3 (toPart a) = (pre3Sorted a : Multiset ℕ) := by
            dsimp only [toPart]; simp only [hva, ↓reduceDIte]; exact (pre3Sorted_coe a).symm
          have hpb : pre 3 (toPart b) = (pre3Sorted b : Multiset ℕ) := by
            dsimp only [toPart]; simp only [hvb, ↓reduceDIte]; exact (pre3Sorted_coe b).symm
          rw [hpa, hpb] at hba
          have hseq := eq_of_pairwise_le_of_coe_eq (pre3Sorted_pairwise b) (pre3Sorted_pairwise a) hba
          exact hnd.1 (List.mem_map.mpr ⟨b, hb, hseq⟩)
      exact hgen ws hws_valid hS_nodup
    let WFin : Finset (Multiset ℕ) := WList.toFinset
    have hW_card : WFin.card = ws.length := by
      rw [List.toFinset_card_of_nodup hW_nodup]; simp [WList]
    let T : Finset (Multiset ℕ) := insert 0 ((oddsGeTwoOnes n).image (pre 3))
    have h0_notin : (0 : Multiset ℕ) ∉ (oddsGeTwoOnes n).image (pre 3) := by
      rw [Finset.mem_image]
      rintro ⟨p, hp, h0⟩
      exact pre_three_ne_zero_of_two_le_count_one (by omega) p (Finset.mem_filter.mp hp).2 h0
    have hT_card : T.card = 1 + D (n - 2) := by
      rw [Finset.card_insert_of_notMem h0_notin,
          Finset.card_image_of_injOn pre_three_injOn_oddsGeTwoOnes,
          card_oddsGeTwoOnes (by omega)]
      omega
    have hTW_disj : Disjoint T WFin := by
      rw [Finset.disjoint_left]
      intro m hmT hmW
      rcases List.mem_map.mp (List.mem_toFinset.mp hmW) with ⟨p, hp, rfl⟩
      have hv := hws_valid p hp
      have hdisj := validWitness_disjoint (by omega) hv
      have hpart_eq : toPart p =
          { parts := (p : Multiset ℕ)
            parts_pos := fun {x} hx => by
              unfold validWitness at hv
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
              exact (hv.1.1.1 x (Multiset.mem_coe.mp hx)).1
            parts_sum := by
              unfold validWitness at hv
              simp only [Bool.and_eq_true, beq_iff_eq] at hv
              simpa using hv.1.1.2 } := by
        dsimp only [toPart]; simp only [hv, ↓reduceDIte]
      rw [hpart_eq] at hmT
      simp only [T, Finset.mem_insert, Finset.mem_image] at hmT
      rcases hmT with h0 | ⟨q, hq, hqeq⟩
      · exact hdisj.2.1 h0
      · exact hdisj.2.2 q hq hqeq.symm
    have hsub : ((T ∪ WFin : Finset (Multiset ℕ)) : Set (Multiset ℕ)) ⊆
        {m : Multiset ℕ | (∃ p : Nat.Partition n, pre 3 p = m) ∧ ∀ x ∈ m, Odd x} := by
      intro m hm
      rw [Finset.mem_coe, Finset.mem_union] at hm
      rcases hm with hmT | hmW
      · simp only [T, Finset.mem_insert, Finset.mem_image] at hmT
        rcases hmT with rfl | ⟨p, hp, rfl⟩
        · refine ⟨⟨Nat.Partition.indiscrete n, ?_⟩, by simp⟩
          have hcard1 : (Nat.Partition.indiscrete n).parts.card ≤ 1 := by
            simp only [Nat.Partition.indiscrete, Nat.Partition.ofSums]
            have : ({n} : Multiset ℕ).filter (· ≠ 0) ≤ ({n} : Multiset ℕ) := Multiset.filter_le _ _
            have := Multiset.card_le_card this; simpa using this
          rw [pre]
          have h0 : ((Nat.Partition.indiscrete n).parts.powersetCard 3).card = 0 := by
            rw [Multiset.card_powersetCard]; exact Nat.choose_eq_zero_of_lt (by omega)
          rw [Multiset.card_eq_zero.mp h0]; simp
        · exact ⟨⟨p, rfl⟩, all_odd_pre_of_mem_odds (Finset.mem_filter.mp hp).1⟩
      · rcases List.mem_map.mp (List.mem_toFinset.mp hmW) with ⟨p, hp, rfl⟩
        have hv := hws_valid p hp
        have hdisj := validWitness_disjoint (by omega) hv
        have hpart_odd : toPart p ∈ Nat.Partition.odds n := by
          rw [mem_odds_iff]
          dsimp only [toPart]; simp only [hv, ↓reduceDIte]
          exact hdisj.1
        exact ⟨⟨toPart p, rfl⟩, all_odd_pre_of_mem_odds hpart_odd⟩
    have hfin : {m : Multiset ℕ | (∃ p : Nat.Partition n, pre 3 p = m) ∧ ∀ x ∈ m, Odd x}.Finite :=
      Set.Finite.subset (Set.finite_univ.image (pre 3 : Nat.Partition n → Multiset ℕ))
        fun m hm => by rcases hm.1 with ⟨p, rfl⟩; exact ⟨p, Set.mem_univ p, rfl⟩
    have hcard : (T ∪ WFin).card ≤ oddCount 3 n := by
      rw [oddCount, ← Set.ncard_coe_finset (T ∪ WFin)]
      exact Set.ncard_le_ncard hsub hfin
    rw [Finset.card_union_of_disjoint hTW_disj, hT_card, hW_card] at hcard
    exact hcard
  · -- For `49 ≤ n < 80`, `extraWitnesses n = []`!
    have hnil : extraWitnesses n = [] := by
      have : ∀ k : Fin 80, 49 ≤ k.val → extraWitnesses k.val = [] := by decide +kernel
      exact this ⟨n, hn2⟩ (by dsimp only; omega)
    rw [hnil, List.length_nil, add_zero]
    exact oddCount_ge_one_add_D (by omega)

/-! ### Part 6: Main Theorem for `21 ≤ n < 80` -/

/-- Opaque extraction of the inequality at `n` from `checkSmallInequalities`, avoiding unfolding
`computeUBS11Fast`, `dpD80`, or `2 ^ 26` in tactic `whnf`. -/
private lemma small_ineq_at (ub d base : ℕ)
    (hchk : ((List.range 59).all fun i =>
      let n := 21 + i
      let ubn := (ub / base ^ n) % base
      let dn2 := (d / base ^ (n - 2)) % base
      let d3ub := exactP3Small n + (ubn - exactDLe3Small n)
      d3ub <= dn2 + (extraWitnesses n).length) = true)
    {n : ℕ} (hn1 : 21 ≤ n) (hn2 : n < 80) :
    exactP3Small n + (((ub / base ^ n) % base) - exactDLe3Small n) ≤
      ((d / base ^ (n - 2)) % base) + (extraWitnesses n).length := by
  rw [List.all_eq_true] at hchk
  have hi_mem : n - 21 ∈ List.range 59 := List.mem_range.mpr (by omega)
  have hn_chk := hchk (n - 21) hi_mem
  have hn_eq : 21 + (n - 21) = n := by omega
  dsimp only at hn_chk
  rw [hn_eq, decide_eq_true_eq] at hn_chk
  exact hn_chk

/-- For every `21 ≤ n < 80`, `distinctCount 3 n ≤ oddCount 3 n`. -/
theorem oddCount_three_ge_distinctCount_three_of_21_lt_80 {n : ℕ}
    (hn1 : 21 ≤ n) (hn2 : n < 80) :
    distinctCount 3 n ≤ oddCount 3 n := by
  -- Step 1: Upper bound on `distinctCount 3 n`
  let D4 := (Nat.Partition.distincts n).filter fun p => 4 ≤ p.parts.card ∧ (pre 3 p).Nodup
  let Dle3 := (Nat.Partition.distincts n).filter fun p => p.parts.card ≤ 3
  have hd3_upper : distinctCount 3 n ≤ 1 + p3 n + D4.card := by
    let P3Set' := Finset.univ.filter fun p : Nat.Partition n => p.parts.card = 3
    let S : Finset (Multiset ℕ) := insert 0 (P3Set'.image (pre 3) ∪ D4.image (pre 3))
    have hsub : {m : Multiset ℕ | (∃ p : Nat.Partition n, pre 3 p = m) ∧ m.Nodup} ⊆ (S : Set (Multiset ℕ)) := by
      intro m ⟨⟨p, hp⟩, hnod⟩
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_union]
      by_cases hle2 : p.parts.card ≤ 2
      · left
        rw [← hp, pre]
        have h0 : (p.parts.powersetCard 3).card = 0 := by
          rw [Multiset.card_powersetCard]; exact Nat.choose_eq_zero_of_lt (by omega)
        rw [Multiset.card_eq_zero.mp h0]; simp
      · by_cases h3 : p.parts.card = 3
        · right; left
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, h3⟩, hp⟩
        · right; right
          have h4 : 4 ≤ p.parts.card := by omega
          have hdist : p ∈ Nat.Partition.distincts n := by
            simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact nodup_parts_of_nodup_pre_three h4 (hp ▸ hnod)
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hdist, h4, hp ▸ hnod⟩, hp⟩
    have hncard : distinctCount 3 n ≤ S.card := by
      rw [distinctCount, ← Set.ncard_coe_finset S]
      exact Set.ncard_le_ncard hsub S.finite_toSet
    have hScard : S.card ≤ 1 + p3 n + D4.card := by
      have h1 : S.card ≤ (P3Set'.image (pre 3) ∪ D4.image (pre 3)).card + 1 := Finset.card_insert_le _ _
      have h2 : (P3Set'.image (pre 3) ∪ D4.image (pre 3)).card ≤
          (P3Set'.image (pre 3)).card + (D4.image (pre 3)).card := Finset.card_union_le _ _
      have h3 : (P3Set'.image (pre 3)).card ≤ P3Set'.card := Finset.card_image_le
      have h4 : (D4.image (pre 3)).card ≤ D4.card := Finset.card_image_le
      have hp3 : P3Set'.card = p3 n := rfl
      omega
    exact le_trans hncard hScard
  -- Step 2: `D4.card + Dle3.card ≤ ubn`
  have hD4_Dle3_disj : Disjoint D4 Dle3 := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
  have hD4_Dle3_union : D4 ∪ Dle3 =
      (Nat.Partition.distincts n).filter fun p => p.parts.card ≤ 3 ∨ (4 ≤ p.parts.card ∧ (pre 3 p).Nodup) := by
    ext p; simp only [D4, Dle3, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun ⟨hd, h4, hn⟩ => ⟨hd, Or.inr ⟨h4, hn⟩⟩) (fun ⟨hd, h3⟩ => ⟨hd, Or.inl h3⟩),
           fun ⟨hd, h⟩ => h.elim (fun h3 => Or.inr ⟨hd, h3⟩) (fun ⟨h4, hn⟩ => Or.inl ⟨hd, h4, hn⟩)⟩
  set ubn := (computeUBS11Fast / (2 ^ 26) ^ n) % (2 ^ 26) with hubn_def
  have hD4_Dle3_le_ub : D4.card + Dle3.card ≤ ubn := by
    rw [hubn_def, ← Finset.card_union_of_disjoint hD4_Dle3_disj, hD4_Dle3_union, computeUBS11Fast_coeff (by omega)]
    have := card_goodOrLe3_le_P1_P2_P3 (by omega : n ≤ 79)
    omega
  -- Step 3: Unpack `small_inequalities_hold` opaquely at `n`
  have hchk_raw := small_inequalities_hold
  unfold checkSmallInequalities at hchk_raw
  have hn_chk := small_ineq_at computeUBS11Fast dpD80 (2 ^ 26) hchk_raw hn1 hn2
  rw [← hubn_def, dpD80_coeff (by omega)] at hn_chk
  -- Step 4: Combine everything!
  have hp3_le := p3_le_exactP3Small n
  have hdle3_le : exactDLe3Small n ≤ Dle3.card := exactDLe3Small_le_card_distincts_le_three (by omega : 1 ≤ n)
  have hodd_ge := oddCount_ge_one_add_D_add_witnesses hn1 hn2
  omega

end Arxiv2408_13346

