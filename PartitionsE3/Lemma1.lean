module

public import PartitionsE3.Defs

@[expose] public section

namespace Arxiv.«2408.13346»

open Finset Multiset

/-- Odd-part partitions of `n` containing at least two parts equal to `1`. -/
def oddsGeTwoOnes (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.odds n).filter fun p => 2 ≤ p.parts.count 1

lemma mem_odds_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.odds n ↔ ∀ x ∈ p.parts, Odd x := by
  simp [Nat.Partition.odds, Nat.Partition.restricted, Nat.not_even_iff_odd]

/-- Every element of `pre 3 p` is odd when `p ∈ Nat.Partition.odds n`. -/
lemma all_odd_pre_of_mem_odds {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.odds n) : ∀ x ∈ pre 3 p, Odd x := by
  intro x hx
  rw [pre, Multiset.mem_map] at hx
  rcases hx with ⟨s, hs, rfl⟩
  rw [Multiset.mem_powersetCard] at hs
  have hodd : ∀ y ∈ s, Odd y := fun y hy =>
    (mem_odds_iff.mp hp) y (Multiset.subset_of_le hs.1 hy)
  clear hs hp
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hodd a (Multiset.mem_cons_self a s)).mul
      (ih fun y hy => hodd y (Multiset.mem_cons_of_mem hy))

/-- For `n ≥ 3`, any partition `p` with at least two `1`s has at least 3 parts. -/
lemma three_le_card_of_two_le_count_one {n : ℕ} (hn : 3 ≤ n) (p : Nat.Partition n)
    (h1 : 2 ≤ p.parts.count 1) : 3 ≤ p.parts.card := by
  by_contra hlt
  have hle : p.parts.count 1 ≤ p.parts.card := Multiset.count_le_card 1 p.parts
  have hcard : p.parts.card = 2 := by omega
  have hsub : Multiset.replicate 2 1 ≤ p.parts := Multiset.le_count_iff_replicate_le.mp h1
  have heq : Multiset.replicate 2 1 = p.parts :=
    Multiset.eq_of_le_of_card_le hsub (by simp [hcard])
  have hsum := p.parts_sum
  rw [← heq] at hsum
  simp at hsum
  omega

/-- For `n ≥ 3`, `pre 3 p ≠ 0` when `p` has at least two `1`s. -/
lemma pre_three_ne_zero_of_two_le_count_one {n : ℕ} (hn : 3 ≤ n) (p : Nat.Partition n)
    (h1 : 2 ≤ p.parts.count 1) : pre 3 p ≠ 0 := by
  intro h
  have hcard : (pre 3 p).card = 0 := by rw [h]; simp
  rw [pre, Multiset.card_map, Multiset.card_powersetCard] at hcard
  have h3 := three_le_card_of_two_le_count_one hn p h1
  have hpos : 0 < Nat.choose p.parts.card 3 := Nat.choose_pos h3
  omega

/-- Helper: count of `replicate k 1` in `(replicate c 1 + R).powersetCard k` when `1 ∉ R`. -/
lemma count_replicate_one_powersetCard (k c : ℕ) (R : Multiset ℕ) (h1R : 1 ∉ R) :
    ((Multiset.replicate c 1 + R).powersetCard k).count (Multiset.replicate k 1) =
      Nat.choose c k := by
  induction R using Multiset.induction with
  | empty =>
    simp only [add_zero]
    have hrep : (Multiset.replicate c 1).powersetCard k =
        Multiset.replicate (Nat.choose c k) (Multiset.replicate k 1) := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun s hs => ?_⟩
      rw [Multiset.mem_powersetCard] at hs
      rw [Multiset.eq_replicate]
      exact ⟨hs.2, fun x hx => Multiset.eq_of_mem_replicate (Multiset.subset_of_le hs.1 hx)⟩
    rw [hrep, Multiset.count_replicate_self]
  | cons b r ih =>
    have hb1 : b ≠ 1 := fun h => h1R (h ▸ Multiset.mem_cons_self b r)
    have h1r : 1 ∉ r := fun h => h1R (Multiset.mem_cons_of_mem h)
    cases k with
    | zero => simp
    | succ k =>
      rw [Multiset.add_cons, Multiset.powersetCard_cons, Multiset.count_add, ih h1r]
      have hzero : (Multiset.map (cons b) ((Multiset.replicate c 1 + r).powersetCard k)).count
          (Multiset.replicate (k + 1) 1) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        rw [Multiset.mem_map] at hmem
        rcases hmem with ⟨t, _, ht⟩
        exact hb1 (Multiset.eq_of_mem_replicate (ht ▸ Multiset.mem_cons_self b t))
      omega

/-- Multiplicity of `1` in `pre 3 p` equals `Nat.choose (p.parts.count 1) 3`. -/
lemma count_one_pre_three {n : ℕ} (p : Nat.Partition n) :
    (pre 3 p).count 1 = Nat.choose (p.parts.count 1) 3 := by
  rw [pre, Multiset.count_map]
  have hfilt : (p.parts.powersetCard 3).filter (fun s => 1 = s.prod) =
      (p.parts.powersetCard 3).filter (fun s => s = Multiset.replicate 3 1) := by
    refine Multiset.filter_congr fun s hs => ?_
    rw [Multiset.mem_powersetCard] at hs
    constructor
    · intro hprod
      rw [Multiset.eq_replicate]
      refine ⟨hs.2, fun x hx => ?_⟩
      have hpos : 0 < x := p.parts_pos (Multiset.subset_of_le hs.1 hx)
      have hdvd : x ∣ s.prod := Multiset.dvd_prod hx
      rw [← hprod] at hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · intro heq
      rw [heq]; simp
  rw [hfilt, Multiset.filter_eq', Multiset.card_replicate]
  have hsplit : p.parts = Multiset.replicate (p.parts.count 1) 1 + p.parts.filter (· ≠ 1) := by
    ext a
    by_cases ha : a = 1
    · subst ha; simp
    · simp [Multiset.count_replicate, Ne.symm ha, ha]
  conv_lhs => rw [hsplit]
  exact count_replicate_one_powersetCard 3 (p.parts.count 1) (p.parts.filter (· ≠ 1)) (by simp)

/-- `c ↦ Nat.choose c 3` is injective on `c ≥ 2`. -/
lemma choose_three_inj {c₁ c₂ : ℕ} (h₁ : 2 ≤ c₁) (h₂ : 2 ≤ c₂)
    (heq : Nat.choose c₁ 3 = Nat.choose c₂ 3) : c₁ = c₂ := by
  have hstep : ∀ m, 2 ≤ m → Nat.choose m 3 < Nat.choose (m + 1) 3 := by
    intro m hm
    have hrec : Nat.choose (m + 1) 3 = Nat.choose m 2 + Nat.choose m 3 :=
      Nat.choose_succ_succ m 2
    have hpos : 0 < Nat.choose m 2 := Nat.choose_pos hm
    omega
  have hstrict : ∀ a b, 2 ≤ a → a < b → Nat.choose a 3 < Nat.choose b 3 := by
    intro a b ha hab
    induction hab with
    | refl => exact hstep a ha
    | step h ih =>
      rename_i m
      have hm : 2 ≤ m := Nat.le_trans ha (Nat.le_of_lt h)
      exact lt_trans ih (hstep m hm)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd heq (ne_of_lt (hstrict c₁ c₂ h₁ hlt))
  · exact absurd heq (ne_of_gt (hstrict c₂ c₁ h₂ hgt))

/-- Decomposition of `(pre 3 p).count m` for `m > 1`: triples with product `m` split into
those equal to `{1, 1, m}` (count `C(c, 2) * count m p.parts`) and those using only parts `< m`. -/
lemma count_pre_three_eq_of_gt_one {n m : ℕ} (hm : 1 < m) (p : Nat.Partition n) :
    (pre 3 p).count m =
      Nat.choose (p.parts.count 1) 2 * p.parts.count m +
        ((p.parts.filter (· < m)).powersetCard 3).countP (fun s => s.prod = m) := by
  have hsplit : p.parts =
      p.parts.filter (· < m) + Multiset.replicate (p.parts.count m) m + p.parts.filter (m < ·) := by
    ext x
    by_cases hlt : x < m
    · have hne : x ≠ m := ne_of_lt hlt
      have hgt : ¬ (m < x) := not_lt_of_gt hlt
      simp [Multiset.count_replicate, hlt, Ne.symm hne, hgt]
    · by_cases heq : x = m
      · subst heq; simp
      · have hgt : m < x := by omega
        simp [Multiset.count_replicate, hlt, Ne.symm heq, hgt]
  have hdrop_gt : ∀ (A B : Multiset ℕ), (∀ x ∈ A, 0 < x) → (∀ x ∈ B, m < x) →
      ((A + B).powersetCard 3).countP (fun s => s.prod = m) =
        (A.powersetCard 3).countP (fun s => s.prod = m) := by
    intro A B hA hB
    induction B using Multiset.induction with
    | empty => simp
    | cons b r ih =>
      have hbm : m < b := hB b (Multiset.mem_cons_self b r)
      have hr : ∀ x ∈ r, m < x := fun x hx => hB x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.add_cons, Multiset.powersetCard_cons, Multiset.countP_add, ih hr]
      have hzero : (Multiset.map (cons b) ((A + r).powersetCard 2)).countP (fun s => s.prod = m) = 0 := by
        rw [Multiset.countP_eq_zero]
        intro s hs
        rw [Multiset.mem_map] at hs
        rcases hs with ⟨t, ht, rfl⟩
        rw [Multiset.mem_powersetCard] at ht
        have htpos : 0 < t.prod := by
          apply Nat.pos_of_ne_zero
          apply Multiset.prod_ne_zero
          intro h0
          have hx' := Multiset.subset_of_le ht.1 h0
          rw [Multiset.mem_add] at hx'
          rcases hx' with hxA | hxr
          · exact Nat.lt_irrefl 0 (hA 0 hxA)
          · have := hr 0 hxr; omega
        rw [Multiset.prod_cons]
        nlinarith
      omega
  have hadd_m : ∀ (A : Multiset ℕ) (k : ℕ), (∀ x ∈ A, 0 < x ∧ x < m) →
      ((A + Multiset.replicate k m).powersetCard 3).countP (fun s => s.prod = m) =
        Nat.choose (A.count 1) 2 * k + (A.powersetCard 3).countP (fun s => s.prod = m) := by
    intro A k hA
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Multiset.replicate_succ, Multiset.add_cons, Multiset.powersetCard_cons,
          Multiset.countP_add, ih]
      have hmap : (Multiset.map (cons m) ((A + Multiset.replicate k m).powersetCard 2)).countP
          (fun s => s.prod = m) = Nat.choose (A.count 1) 2 := by
        rw [Multiset.countP_map]
        have hfilt : ((A + Multiset.replicate k m).powersetCard 2).filter
            (fun t => (m ::ₘ t).prod = m) =
            ((A + Multiset.replicate k m).powersetCard 2).filter
            (fun t => t = Multiset.replicate 2 1) := by
          refine Multiset.filter_congr fun t ht => ?_
          rw [Multiset.mem_powersetCard] at ht
          rw [Multiset.prod_cons]
          constructor
          · intro hprod
            have ht1 : t.prod = 1 :=
              Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by simpa using hprod)
            rw [Multiset.eq_replicate]
            refine ⟨ht.2, fun x hx => ?_⟩
            have hx' := Multiset.subset_of_le ht.1 hx
            have hpos : 0 < x := by
              rw [Multiset.mem_add] at hx'
              rcases hx' with hxA | hxm
              · exact (hA x hxA).1
              · rw [Multiset.eq_of_mem_replicate hxm]; omega
            have hdvd : x ∣ t.prod := Multiset.dvd_prod hx
            rw [ht1] at hdvd
            have := Nat.le_of_dvd (by norm_num) hdvd
            omega
          · intro hrep; rw [hrep]; simp
        change (((A + Multiset.replicate k m).powersetCard 2).filter
            (fun t => (m ::ₘ t).prod = m)).card = Nat.choose (A.count 1) 2
        rw [hfilt, Multiset.filter_eq', Multiset.card_replicate]
        have hsplitA : A + Multiset.replicate k m =
            Multiset.replicate (A.count 1) 1 + (A.filter (· ≠ 1) + Multiset.replicate k m) := by
          ext x
          by_cases hx : x = 1
          · subst hx
            simp [Multiset.count_replicate]
          · simp [Multiset.count_replicate, Ne.symm hx, hx]
        rw [hsplitA]
        apply count_replicate_one_powersetCard
        simp only [Multiset.mem_add, Multiset.mem_filter, Multiset.mem_replicate, not_or]
        exact ⟨by simp, by omega⟩
      rw [hmap]
      ring
  rw [pre, Multiset.count_map]
  have hcomm : (p.parts.powersetCard 3).filter (fun s => m = s.prod) =
      (p.parts.powersetCard 3).filter (fun s => s.prod = m) :=
    Multiset.filter_congr fun _ _ => eq_comm
  rw [hcomm, ← Multiset.countP_eq_card_filter]
  conv_lhs => rw [hsplit]
  rw [hdrop_gt]
  · rw [hadd_m]
    · have h1_lt : (p.parts.filter (· < m)).count 1 = p.parts.count 1 := by
        simp [hm]
      rw [h1_lt]
    · intro x hx
      rw [Multiset.mem_filter] at hx
      exact ⟨p.parts_pos hx.1, hx.2⟩
  · intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx1 | hx2
    · rw [Multiset.mem_filter] at hx1; exact p.parts_pos hx1.1
    · rw [Multiset.eq_of_mem_replicate hx2]; omega
  · intro x hx
    rw [Multiset.mem_filter] at hx; exact hx.2

/-- **Injectivity of `pre 3` on `oddsGeTwoOnes n`.** -/
lemma pre_three_injOn_oddsGeTwoOnes {n : ℕ} :
    Set.InjOn (pre 3 : Nat.Partition n → Multiset ℕ) (oddsGeTwoOnes n : Set (Nat.Partition n)) := by
  intro p hp q hq heq
  rw [Finset.mem_coe, oddsGeTwoOnes, Finset.mem_filter] at hp hq
  have hc1 : p.parts.count 1 = q.parts.count 1 := by
    have h1 := congrArg (Multiset.count 1) heq
    rw [count_one_pre_three p, count_one_pre_three q] at h1
    exact choose_three_inj hp.2 hq.2 h1
  ext x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx0 : x = 0
    · subst hx0
      have hp0 : 0 ∉ p.parts := fun h => Nat.lt_irrefl 0 (p.parts_pos h)
      have hq0 : 0 ∉ q.parts := fun h => Nat.lt_irrefl 0 (q.parts_pos h)
      simp [Multiset.count_eq_zero.mpr hp0, Multiset.count_eq_zero.mpr hq0]
    · by_cases hx1 : x = 1
      · subst hx1; exact hc1
      · have hxgt : 1 < x := by omega
        have hfilt_eq : p.parts.filter (· < x) = q.parts.filter (· < x) := by
          ext y
          by_cases hy : y < x
          · simp [hy, ih y hy]
          · simp [hy]
        have hm := congrArg (Multiset.count x) heq
        rw [count_pre_three_eq_of_gt_one hxgt p, count_pre_three_eq_of_gt_one hxgt q,
            hc1, hfilt_eq] at hm
        have hmul : Nat.choose (q.parts.count 1) 2 * p.parts.count x =
            Nat.choose (q.parts.count 1) 2 * q.parts.count x := by omega
        have hpos : 0 < Nat.choose (q.parts.count 1) 2 := Nat.choose_pos hq.2
        exact Nat.eq_of_mul_eq_mul_left hpos hmul

/-- Bijection `oddsGeTwoOnes n ≃ Nat.Partition.odds (n - 2)` for `n ≥ 2`. -/
lemma card_oddsGeTwoOnes {n : ℕ} (hn : 2 ≤ n) :
    (oddsGeTwoOnes n).card = D (n - 2) := by
  rw [D, ← Nat.Partition.card_odds_eq_card_distincts]
  refine Finset.card_bij
    (fun p hp =>
      { parts := p.parts - Multiset.replicate 2 1
        parts_pos := fun {x} hx => p.parts_pos (Multiset.subset_of_le (Multiset.sub_le_self _ _) hx)
        parts_sum := by
          have h1 : 2 ≤ p.parts.count 1 := (Finset.mem_filter.mp hp).2
          have hle : Multiset.replicate 2 1 ≤ p.parts := Multiset.le_count_iff_replicate_le.mp h1
          have hadd := Multiset.sub_add_cancel hle
          have hsum := congrArg Multiset.sum hadd
          simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, p.parts_sum] at hsum
          omega })
    ?_ ?_ ?_
  · intro p hp
    rw [mem_odds_iff]
    intro x hx
    exact (mem_odds_iff.mp (Finset.mem_filter.mp hp).1) x
      (Multiset.subset_of_le (Multiset.sub_le_self _ _) hx)
  · intro p hp q hq heq
    have h1p : Multiset.replicate 2 1 ≤ p.parts :=
      Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp).2
    have h1q : Multiset.replicate 2 1 ≤ q.parts :=
      Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hq).2
    have hparts : p.parts - Multiset.replicate 2 1 = q.parts - Multiset.replicate 2 1 :=
      congrArg Nat.Partition.parts heq
    ext x
    have haddp := Multiset.sub_add_cancel h1p
    have haddq := Multiset.sub_add_cancel h1q
    have : p.parts = q.parts := by rw [← haddp, hparts, haddq]
    rw [this]
  · intro r hr
    refine ⟨{
      parts := r.parts + Multiset.replicate 2 1
      parts_pos := fun {x} hx => by
        rw [Multiset.mem_add] at hx
        rcases hx with hxr | hx1
        · exact r.parts_pos hxr
        · rw [Multiset.eq_of_mem_replicate hx1]; norm_num
      parts_sum := by
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, r.parts_sum]
        omega
    }, ?_, ?_⟩
    · rw [oddsGeTwoOnes, Finset.mem_filter, mem_odds_iff]
      refine ⟨fun x hx => ?_, by simp⟩
      rw [Multiset.mem_add] at hx
      rcases hx with hxr | hx1
      · exact (mem_odds_iff.mp hr) x hxr
      · rw [Multiset.eq_of_mem_replicate hx1]; norm_num
    · ext x
      simp

/-- **Lemma 1:** For every `n ≥ 3`, `1 + D (n - 2) ≤ oddCount 3 n`. -/
theorem oddCount_ge_one_add_D {n : ℕ} (hn : 3 ≤ n) :
    1 + D (n - 2) ≤ oddCount 3 n := by
  let T : Finset (Multiset ℕ) := insert 0 ((oddsGeTwoOnes n).image (pre 3))
  have hsub : (T : Set (Multiset ℕ)) ⊆
      {m : Multiset ℕ | (∃ p : Nat.Partition n, pre 3 p = m) ∧ ∀ x ∈ m, Odd x} := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_insert] at hm
    rcases hm with rfl | hm'
    · refine ⟨⟨Nat.Partition.indiscrete n, ?_⟩, by simp⟩
      have hcard1 : (Nat.Partition.indiscrete n).parts.card ≤ 1 := by
        simp only [Nat.Partition.indiscrete, Nat.Partition.ofSums]
        have : ({n} : Multiset ℕ).filter (· ≠ 0) ≤ ({n} : Multiset ℕ) := Multiset.filter_le _ _
        have := Multiset.card_le_card this
        simpa using this
      rw [pre]
      have h0 : ((Nat.Partition.indiscrete n).parts.powersetCard 3).card = 0 := by
        rw [Multiset.card_powersetCard]
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [Multiset.card_eq_zero.mp h0]
      simp
    · rw [Finset.mem_image] at hm'
      rcases hm' with ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, all_odd_pre_of_mem_odds (Finset.mem_filter.mp hp).1⟩
  have hfin : {m : Multiset ℕ | (∃ p : Nat.Partition n, pre 3 p = m) ∧ ∀ x ∈ m, Odd x}.Finite := by
    refine Set.Finite.subset ((Set.finite_univ.image (pre 3 : Nat.Partition n → Multiset ℕ))) ?_
    intro m hm
    rcases hm.1 with ⟨p, rfl⟩
    exact ⟨p, Set.mem_univ p, rfl⟩
  have hcard : T.card ≤ oddCount 3 n := by
    rw [oddCount, ← Set.ncard_coe_finset T]
    exact Set.ncard_le_ncard hsub hfin
  have h0_notin : (0 : Multiset ℕ) ∉ (oddsGeTwoOnes n).image (pre 3) := by
    rw [Finset.mem_image]
    rintro ⟨p, hp, h0⟩
    exact pre_three_ne_zero_of_two_le_count_one hn p (Finset.mem_filter.mp hp).2 h0
  have hTcard : T.card = 1 + D (n - 2) := by
    rw [Finset.card_insert_of_notMem h0_notin,
        Finset.card_image_of_injOn pre_three_injOn_oddsGeTwoOnes,
        card_oddsGeTwoOnes (by omega)]
    omega
  omega

end Arxiv.«2408.13346»
