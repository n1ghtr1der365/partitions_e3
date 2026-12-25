module

public import PartitionsE3.Lemma1
public import PartitionsE3.Lemma2
public import PartitionsE3.Lemma3
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace Arxiv2408_13346

open Finset Multiset

/-- `D k ≤ D (k + 1)` for all `k`. -/
lemma D_mono_step (k : ℕ) : D k ≤ D (k + 1) := by
  cases k with
  | zero =>
    have h0 : D 0 ≤ 1 := by
      unfold D
      have : (Nat.Partition.distincts 0).card ≤ (Finset.univ : Finset (Nat.Partition 0)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hsub : Subsingleton (Nat.Partition 0) := ⟨fun p q => by
        ext x
        have hp : p.parts = 0 := Multiset.eq_zero_of_forall_notMem fun y hy => by
          have hpos := p.parts_pos hy
          have hle := Multiset.le_sum_of_mem hy
          rw [p.parts_sum] at hle; omega
        have hq : q.parts = 0 := Multiset.eq_zero_of_forall_notMem fun y hy => by
          have hpos := q.parts_pos hy
          have hle := Multiset.le_sum_of_mem hy
          rw [q.parts_sum] at hle; omega
        rw [hp, hq]⟩
      exact le_trans this (Fintype.card_le_one_iff_subsingleton.mpr hsub)
    have h1 : 1 ≤ D 1 := by
      unfold D
      refine Finset.card_pos.mpr ⟨Nat.Partition.indiscrete 1, ?_⟩
      simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
      have : (Nat.Partition.indiscrete 1).parts = {1} := by
        simp [Nat.Partition.indiscrete, Nat.Partition.ofSums]
      rw [this]; simp
    change D 0 ≤ D 1
    omega
  | succ k =>
    unfold D
    have hne_all : ∀ p ∈ Nat.Partition.distincts (k + 1), p.parts.toFinset.Nonempty := by
      intro p _
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hp0 : p.parts = 0 := Multiset.toFinset_eq_empty.mp h
      have hsum := p.parts_sum
      rw [hp0] at hsum; simp at hsum
    refine Finset.card_le_card_of_injOn
      (fun p =>
        if h : p.parts.toFinset.Nonempty then
          let M := p.parts.toFinset.max' h
          { parts := (M + 1) ::ₘ p.parts.erase M
            parts_pos := fun {x} hx => by
              rw [Multiset.mem_cons] at hx
              rcases hx with rfl | hx'
              · omega
              · exact p.parts_pos (Multiset.mem_of_mem_erase hx')
            parts_sum := by
              have hM : M ∈ p.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ h)
              have hcons := congrArg Multiset.sum (Multiset.cons_erase hM)
              rw [Multiset.sum_cons, p.parts_sum] at hcons
              rw [Multiset.sum_cons]; omega }
        else Nat.Partition.indiscrete (k + 2))
      ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      have hne := hne_all p hp
      simp only [hne, ↓reduceDIte]
      set M := p.parts.toFinset.max' hne
      have hnod : p.parts.Nodup := (Finset.mem_filter.mp hp).2
      simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
        Multiset.nodup_cons]
      refine ⟨fun hmem => ?_, hnod.erase M⟩
      have hle : M + 1 ≤ M := Finset.le_max' _ (M + 1)
        (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hmem))
      omega
    · intro p hp q hq heq
      rw [Finset.mem_coe] at hp hq
      have hnep := hne_all p hp
      have hneq := hne_all q hq
      simp only [hnep, hneq, ↓reduceDIte] at heq
      set Mp := p.parts.toFinset.max' hnep
      set Mq := q.parts.toFinset.max' hneq
      have hparts : (Mp + 1) ::ₘ p.parts.erase Mp = (Mq + 1) ::ₘ q.parts.erase Mq :=
        congrArg Nat.Partition.parts heq
      have hMp_le : Mp + 1 ≤ Mq + 1 := by
        have hmem : Mp + 1 ∈ (Mq + 1) ::ₘ q.parts.erase Mq := hparts ▸ Multiset.mem_cons_self _ _
        rw [Multiset.mem_cons] at hmem
        rcases hmem with h | h
        · omega
        · have := Finset.le_max' _ (Mp + 1) (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h))
          omega
      have hMq_le : Mq + 1 ≤ Mp + 1 := by
        have hmem : Mq + 1 ∈ (Mp + 1) ::ₘ p.parts.erase Mp := hparts.symm ▸ Multiset.mem_cons_self _ _
        rw [Multiset.mem_cons] at hmem
        rcases hmem with h | h
        · omega
        · have := Finset.le_max' _ (Mq + 1) (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h))
          omega
      have hMeq : Mp = Mq := by omega
      rw [hMeq] at hparts
      have herase := (Multiset.cons_inj_right (Mq + 1)).mp hparts
      have hMp_mem : Mq ∈ p.parts := hMeq ▸ Multiset.mem_toFinset.mp (Finset.max'_mem _ hnep)
      have hMq_mem : Mq ∈ q.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hneq)
      exact Nat.Partition.ext (by rw [← Multiset.cons_erase hMp_mem, herase, Multiset.cons_erase hMq_mem])

lemma D_mono {a b : ℕ} (hab : a ≤ b) : D a ≤ D b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (D_mono_step _)

/-- Helper: `2 * ∑ x ∈ Finset.range k, x = k * (k - 1)`. -/
private lemma two_mul_sum_range (k : ℕ) : 2 * ∑ x ∈ Finset.range k, x = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel] at ih ⊢; linarith

/-- Elementary 2-block lower bound: if `1 ≤ t` and `103 * t^2 + 9 * t ≤ 4 * m`, then
    `2 ^ (7 * t - 1) * Nat.choose (7 * t) t ≤ (m + 1) * D m`. -/
lemma two_block_le_mul_D {m t : ℕ} (ht : 1 ≤ t) (hmt : 103 * t * t + 9 * t ≤ 4 * m) :
    2 ^ (7 * t - 1) * Nat.choose (7 * t) t ≤ (m + 1) * D m := by
  let A : Finset ℕ := Finset.Icc 1 (7 * t)
  have hAcard : A.card = 7 * t := by simp [A, Nat.card_Icc]
  have hAsum : 2 * A.sum id = 7 * t * (7 * t + 1) := by
    have hIcc : A = Finset.range (7 * t + 1) \ Finset.range 1 := by
      ext x; simp [A, Finset.mem_sdiff, Finset.mem_range]; omega
    have hsd := Finset.sum_sdiff (f := fun x : ℕ => x) (Finset.range_mono (by omega : 1 ≤ 7 * t + 1))
    change 2 * ∑ x ∈ A, x = 7 * t * (7 * t + 1)
    rw [hIcc]
    have h1 := two_mul_sum_range (7 * t + 1)
    simp only [Nat.add_sub_cancel, Finset.sum_range_one, add_zero] at h1 hsd
    rw [hsd]; nlinarith
  let HalfA : Finset (Finset ℕ) := A.powerset.filter fun S => 4 * S.sum id ≤ 7 * t * (7 * t + 1)
  have hHalfA_card : 2 ^ (7 * t - 1) ≤ HalfA.card := by
    -- Involution `S ↦ A \ S` maps `A.powerset \ HalfA` injectively into `HalfA`
    have hcomp : (A.powerset \ HalfA).card ≤ HalfA.card := by
      refine Finset.card_le_card_of_injOn (fun S => A \ S) ?_ ?_
      · intro S hS
        rw [Finset.mem_coe] at hS ⊢
        rw [Finset.mem_sdiff] at hS
        have hSpow : S ∈ A.powerset := hS.1
        have hSsub : S ⊆ A := Finset.mem_powerset.mp hSpow
        have hSnot : ¬ (4 * S.sum id ≤ 7 * t * (7 * t + 1)) := by
          intro hle; exact hS.2 (Finset.mem_filter.mpr ⟨hSpow, hle⟩)
        have hsd : (A \ S).sum id + S.sum id = A.sum id := Finset.sum_sdiff hSsub
        rw [Finset.mem_filter, Finset.mem_powerset]
        dsimp only
        exact ⟨Finset.sdiff_subset, by omega⟩
      · intro S1 hS1 S2 hS2 heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_powerset] at hS1 hS2
        have h1 : A \ (A \ S1) = S1 := Finset.sdiff_sdiff_eq_self hS1.1
        have h2 : A \ (A \ S2) = S2 := Finset.sdiff_sdiff_eq_self hS2.1
        rw [← h1, ← h2, heq]
    have hsub : HalfA ⊆ A.powerset := Finset.filter_subset _ _
    have htot : (A.powerset \ HalfA).card + HalfA.card = A.powerset.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hpow : A.powerset.card = 2 ^ (7 * t) := by rw [Finset.card_powerset, hAcard]
    have h2pow : 2 ^ (7 * t) = 2 * 2 ^ (7 * t - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 7 * t), pow_succ]
      ring
    omega
  let B : Finset (Finset ℕ) := (Finset.Icc (7 * t + 1) (14 * t)).powersetCard t
  have hBcard : B.card = Nat.choose (7 * t) t := by
    simp [B, Finset.card_powersetCard, Nat.card_Icc]; congr 1; omega
  have hBsum : ∀ T ∈ B, 2 * T.sum id ≤ 27 * t * t + t := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    let Top : Finset ℕ := Finset.Icc (13 * t + 1) (14 * t)
    have hTop_card : Top.card = t := by simp [Top, Nat.card_Icc]; omega
    have hTop_sum : 2 * Top.sum id = 27 * t * t + t := by
      have hIcc : Top = Finset.range (14 * t + 1) \ Finset.range (13 * t + 1) := by
        ext x; simp [Top, Finset.mem_sdiff, Finset.mem_range]; omega
      have hsd := Finset.sum_sdiff (f := fun x : ℕ => x) (Finset.range_mono (by omega : 13 * t + 1 ≤ 14 * t + 1))
      change 2 * ∑ x ∈ Top, x = 27 * t * t + t
      rw [hIcc]
      have h14 := two_mul_sum_range (14 * t + 1)
      have h13 := two_mul_sum_range (13 * t + 1)
      simp only [Nat.add_sub_cancel] at h14 h13
      nlinarith
    have hT_le_Top : T.sum id ≤ Top.sum id := by
      have hsplitT : T.sum id = (T \ Top).sum id + (T ∩ Top).sum id := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T Top), Finset.sdiff_union_inter]
      have hsplitTop : Top.sum id = (Top \ T).sum id + (Top ∩ T).sum id := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Top T), Finset.sdiff_union_inter]
      rw [hsplitT, hsplitTop, Finset.inter_comm Top T]
      have hcard_eq : (T \ Top).card = (Top \ T).card := by
        have h1 := Finset.card_inter_add_card_sdiff T Top
        have h2 := Finset.card_inter_add_card_sdiff Top T
        rw [Finset.inter_comm Top T] at h2
        omega
      have hle1 : (T \ Top).sum id ≤ (T \ Top).card * (13 * t) := by
        calc (T \ Top).sum id ≤ ∑ _x ∈ T \ Top, 13 * t := Finset.sum_le_sum fun x hx => by
              rw [Finset.mem_sdiff] at hx
              have hxI := Finset.mem_Icc.mp (hT.1 hx.1)
              have hxT := hx.2
              simp only [Top, Finset.mem_Icc, not_and, not_le] at hxT
              change x ≤ 13 * t; omega
          _ = (T \ Top).card * (13 * t) := by rw [Finset.sum_const, smul_eq_mul]
      have hge2 : (Top \ T).card * (13 * t) ≤ (Top \ T).sum id := by
        calc (Top \ T).card * (13 * t) = ∑ _x ∈ Top \ T, 13 * t := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (Top \ T).sum id := Finset.sum_le_sum fun x hx => by
              have hxT := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
              change 13 * t ≤ x; omega
      rw [hcard_eq] at hle1
      omega
    omega
  -- Inject `HalfA ×ˢ B` into `(range (m + 1)).sigma Nat.Partition.distincts` via `(S, T) ↦ S ∪ T`
  have hdisj : ∀ S ∈ HalfA, ∀ T ∈ B, Disjoint S T := by
    intro S hS T hT
    rw [Finset.disjoint_left]
    intro x hxS hxT
    have h1 := Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hxS)
    have h2 := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hT).1 hxT)
    omega
  have hinj : (HalfA ×ˢ B).card ≤ ((Finset.range (m + 1)).sigma Nat.Partition.distincts).card := by
    refine Finset.card_le_card_of_injOn
      (fun ST : Finset ℕ × Finset ℕ =>
        let s := (ST.1 ∪ ST.2).val.filter (0 < ·)
        (⟨s.sum, {
          parts := s
          parts_pos := fun {x} hx => (Multiset.mem_filter.mp hx).2
          parts_sum := rfl
        }⟩ : (k : ℕ) × Nat.Partition k))
      ?_ ?_
    · intro ST hST
      rw [Finset.mem_coe, Finset.mem_product] at hST
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      have hpos : ∀ x ∈ (ST.1 ∪ ST.2).val, 0 < x := fun x hx => by
        rcases Finset.mem_union.mp (Finset.mem_val.mp hx) with h1 | h2
        · exact (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hST.1).1 h1)).1
        · exact Nat.lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hST.2).1 h2)).1
      have hfilt : (ST.1 ∪ ST.2).val.filter (0 < ·) = (ST.1 ∪ ST.2).val :=
        Multiset.filter_eq_self.mpr hpos
      have hsumU : (ST.1 ∪ ST.2).val.sum = ST.1.sum id + ST.2.sum id := by
        have : (ST.1 ∪ ST.2).val.sum = (ST.1 ∪ ST.2).sum id := by
          change (ST.1 ∪ ST.2).val.sum = ((ST.1 ∪ ST.2).val.map id).sum; rw [Multiset.map_id]
        rw [this, Finset.sum_union (hdisj ST.1 hST.1 ST.2 hST.2)]
      have hS_le : 4 * ST.1.sum id ≤ 7 * t * (7 * t + 1) := (Finset.mem_filter.mp hST.1).2
      have hT_le : 2 * ST.2.sum id ≤ 27 * t * t + t := hBsum ST.2 hST.2
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [hfilt, hsumU]
        have : ST.1.sum id + ST.2.sum id ≤ m := by nlinarith
        exact Nat.lt_succ_of_le this
      · simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (ST.1 ∪ ST.2).nodup.filter _
    · intro ST1 hST1 ST2 hST2 heq
      rw [Finset.mem_coe, Finset.mem_product] at hST1 hST2
      have hpos1 : ∀ x ∈ (ST1.1 ∪ ST1.2).val, 0 < x := fun x hx => by
        rcases Finset.mem_union.mp (Finset.mem_val.mp hx) with h1 | h2
        · exact (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hST1.1).1 h1)).1
        · exact Nat.lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hST1.2).1 h2)).1
      have hpos2 : ∀ x ∈ (ST2.1 ∪ ST2.2).val, 0 < x := fun x hx => by
        rcases Finset.mem_union.mp (Finset.mem_val.mp hx) with h1 | h2
        · exact (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hST2.1).1 h1)).1
        · exact Nat.lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hST2.2).1 h2)).1
      have hfilt1 : (ST1.1 ∪ ST1.2).val.filter (0 < ·) = (ST1.1 ∪ ST1.2).val :=
        Multiset.filter_eq_self.mpr hpos1
      have hfilt2 : (ST2.1 ∪ ST2.2).val.filter (0 < ·) = (ST2.1 ∪ ST2.2).val :=
        Multiset.filter_eq_self.mpr hpos2
      have hfst : ((ST1.1 ∪ ST1.2).val.filter (0 < ·)).sum = ((ST2.1 ∪ ST2.2).val.filter (0 < ·)).sum :=
        congrArg Sigma.fst heq
      have hsnd_parts : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {p₁ : Nat.Partition m₁} {p₂ : Nat.Partition m₂},
          HEq p₁ p₂ → p₁.parts = p₂.parts := by
        rintro k _ rfl p₁ p₂ h; exact congrArg Nat.Partition.parts (eq_of_heq h)
      have hparts : (ST1.1 ∪ ST1.2).val.filter (0 < ·) = (ST2.1 ∪ ST2.2).val.filter (0 < ·) :=
        hsnd_parts hfst (Sigma.mk.inj heq).2
      rw [hfilt1, hfilt2] at hparts
      have hunion : ST1.1 ∪ ST1.2 = ST2.1 ∪ ST2.2 := Finset.val_injective hparts
      ext x
      · constructor
        · intro hx
          have hmem : x ∈ ST2.1 ∪ ST2.2 := hunion ▸ Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exfalso
            have h1 := Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hST1.1).1 hx)
            have h2 := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hST2.2).1 h)
            omega
        · intro hx
          have hmem : x ∈ ST1.1 ∪ ST1.2 := hunion.symm ▸ Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exfalso
            have h1 := Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hST2.1).1 hx)
            have h2 := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hST1.2).1 h)
            omega
      · constructor
        · intro hx
          have hmem : x ∈ ST2.1 ∪ ST2.2 := hunion ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exfalso
            have h1 := Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hST2.1).1 h)
            have h2 := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hST1.2).1 hx)
            omega
          · exact h
        · intro hx
          have hmem : x ∈ ST1.1 ∪ ST1.2 := hunion.symm ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exfalso
            have h1 := Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hST1.1).1 h)
            have h2 := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hST2.2).1 hx)
            omega
          · exact h
  rw [Finset.card_product, Finset.card_sigma] at hinj
  calc 2 ^ (7 * t - 1) * Nat.choose (7 * t) t
      ≤ HalfA.card * B.card := Nat.mul_le_mul hHalfA_card (by rw [hBcard])
    _ ≤ ∑ k ∈ Finset.range (m + 1), D k := hinj
    _ ≤ ∑ _k ∈ Finset.range (m + 1), D m :=
        Finset.sum_le_sum fun k hk => D_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = (m + 1) * D m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Odd-part partitions of `m` containing no part equal to `1`. -/
def oddsNoOne (m : ℕ) : Finset (Nat.Partition m) :=
  (Nat.Partition.odds m).filter fun p => 1 ∉ p.parts

/-- For `m ≥ 1`, `D m = D (m - 1) + (oddsNoOne m).card`. -/
lemma D_eq_D_pred_add_oddsNoOne {m : ℕ} (hm : 1 ≤ m) :
    D m = D (m - 1) + (oddsNoOne m).card := by
  rw [D, D, ← Nat.Partition.card_odds_eq_card_distincts, ← Nat.Partition.card_odds_eq_card_distincts]
  have hsplit : (Nat.Partition.odds m).card =
      ((Nat.Partition.odds m).filter fun p => 1 ∈ p.parts).card + (oddsNoOne m).card := by
    unfold oddsNoOne
    exact (Finset.card_filter_add_card_filter_not (s := Nat.Partition.odds m)
      (fun p => 1 ∈ p.parts)).symm
  rw [hsplit]
  congr 1
  refine Finset.card_bij
    (fun p hp =>
      { parts := p.parts.erase 1
        parts_pos := fun {x} hx => p.parts_pos (Multiset.mem_of_mem_erase hx)
        parts_sum := by
          have h1 : 1 ∈ p.parts := (Finset.mem_filter.mp hp).2
          have hcons := congrArg Multiset.sum (Multiset.cons_erase h1)
          rw [Multiset.sum_cons, p.parts_sum] at hcons
          omega })
    ?_ ?_ ?_
  · intro p hp
    rw [mem_odds_iff]
    intro x hx
    exact (mem_odds_iff.mp (Finset.mem_filter.mp hp).1) x (Multiset.mem_of_mem_erase hx)
  · intro p hp q hq heq
    have h1p : 1 ∈ p.parts := (Finset.mem_filter.mp hp).2
    have h1q : 1 ∈ q.parts := (Finset.mem_filter.mp hq).2
    have her : p.parts.erase 1 = q.parts.erase 1 := congrArg Nat.Partition.parts heq
    exact Nat.Partition.ext (by rw [← Multiset.cons_erase h1p, her, Multiset.cons_erase h1q])
  · intro r hr
    refine ⟨{
      parts := 1 ::ₘ r.parts
      parts_pos := fun {x} hx => by
        rw [Multiset.mem_cons] at hx
        rcases hx with rfl | hx'
        · norm_num
        · exact r.parts_pos hx'
      parts_sum := by rw [Multiset.sum_cons, r.parts_sum]; omega
    }, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_odds_iff]
      refine ⟨fun x hx => ?_, Multiset.mem_cons_self _ _⟩
      rw [Multiset.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact odd_one
      · exact (mem_odds_iff.mp hr) x hx'
    · exact Nat.Partition.ext (Multiset.erase_cons_head 1 r.parts)

/-- Unique factorization of `2^a * y` with `Odd y`. -/
lemma eq_of_pow_two_mul_odd {a b y z : ℕ} (hy : Odd y) (hz : Odd z)
    (heq : 2 ^ a * y = 2 ^ b * z) : a = b ∧ y = z := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b =>
      exfalso
      have hev : Even (2 ^ (b + 1) * z) := by
        rw [pow_succ', mul_assoc]; exact even_two_mul _
      rw [← heq, pow_zero, one_mul] at hev
      exact (Nat.not_even_iff_odd.mpr hy) hev
  | succ a ih =>
    cases b with
    | zero =>
      exfalso
      have hev : Even (2 ^ (a + 1) * y) := by
        rw [pow_succ', mul_assoc]; exact even_two_mul _
      rw [heq, pow_zero, one_mul] at hev
      exact (Nat.not_even_iff_odd.mpr hz) hev
    | succ b =>
      have h2 : 2 ^ a * y = 2 ^ b * z := by
        rw [pow_succ, pow_succ] at heq
        have : 2 * (2 ^ a * y) = 2 * (2 ^ b * z) := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
      obtain ⟨hab, hyz⟩ := ih h2
      exact ⟨congrArg Nat.succ hab, hyz⟩

/-- Weight `w(p) = ∑_{y ∈ supp(p)} (log₂(mult_p(y)) + 1)`. -/
def partWeight {m : ℕ} (p : Nat.Partition m) : ℕ :=
  ∑ y ∈ p.parts.toFinset, (Nat.log 2 (p.parts.count y) + 1)

/-- **Power-of-2 injection:** `K * |{p ∈ oddsNoOne m | K ≤ partWeight p}| ≤ D m`. -/
lemma power_of_two_injection (m K : ℕ) :
    K * ((oddsNoOne m).filter fun p => K ≤ partWeight p).card ≤ D m := by
  rw [D, ← Nat.Partition.card_odds_eq_card_distincts]
  let S_hi := (oddsNoOne m).filter fun p => K ≤ partWeight p
  let pairs (p : Nat.Partition m) : Finset ((_ : ℕ) × ℕ) :=
    p.parts.toFinset.sigma fun y => Finset.range (Nat.log 2 (p.parts.count y) + 1)
  have hcard_pairs : ∀ p, (pairs p).card = partWeight p := by
    intro p
    simp [pairs, partWeight, Finset.card_sigma]
  have hK_le : K * S_hi.card ≤ (S_hi.sigma pairs).card := by
    rw [Finset.card_sigma]
    calc K * S_hi.card = ∑ _p ∈ S_hi, K := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ S_hi, (pairs p).card := Finset.sum_le_sum fun p hp => by
          rw [hcard_pairs]; exact (Finset.mem_filter.mp hp).2
  refine le_trans hK_le ?_
  -- Inject `S_hi.sigma pairs` into `Nat.Partition.odds m`!
  refine Finset.card_le_card_of_injOn
    (fun ⟨p, ya⟩ =>
      let y := ya.1; let a := ya.2
      if h : 2 ^ a ≤ p.parts.count y then
        { parts := (p.parts - Multiset.replicate (2 ^ a) y) + Multiset.replicate (2 ^ a * y) 1
          parts_pos := fun {x} hx => by
            rw [Multiset.mem_add] at hx
            rcases hx with hx1 | hx2
            · exact p.parts_pos (Multiset.subset_of_le (Multiset.sub_le_self _ _) hx1)
            · rw [Multiset.eq_of_mem_replicate hx2]; norm_num
          parts_sum := by
            have hle : Multiset.replicate (2 ^ a) y ≤ p.parts :=
              Multiset.le_count_iff_replicate_le.mp h
            have hsub := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsub
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
            omega }
      else p)
    ?_ ?_
  · intro ⟨p, ⟨y, a⟩⟩ hmem
    rw [Finset.mem_coe, Finset.mem_sigma] at hmem
    rcases hmem with ⟨hp, hya⟩
    have hp_no1 := (Finset.mem_filter.mp hp).1
    have hp_odds := (Finset.mem_filter.mp hp_no1).1
    simp only [pairs, Finset.mem_sigma, Multiset.mem_toFinset, Finset.mem_range] at hya
    rcases hya with ⟨hy_in, ha_lt⟩
    have hcnt_pos : 0 < p.parts.count y := Multiset.count_pos.mpr hy_in
    have hpow_le : 2 ^ a ≤ p.parts.count y :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp ha_lt))
        (Nat.pow_log_le_self 2 (Nat.ne_of_gt hcnt_pos))
    rw [Finset.mem_coe]
    dsimp only
    simp only [hpow_le, ↓reduceDIte, mem_odds_iff]
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx1 | hx2
    · exact (mem_odds_iff.mp hp_odds) x (Multiset.subset_of_le (Multiset.sub_le_self _ _) hx1)
    · rw [Multiset.eq_of_mem_replicate hx2]; exact odd_one
  · intro ⟨p1, ⟨y1, a1⟩⟩ hmem1 ⟨p2, ⟨y2, a2⟩⟩ hmem2 heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hmem1 hmem2
    rcases hmem1 with ⟨hp1, hya1⟩
    rcases hmem2 with ⟨hp2, hya2⟩
    have hp1_no1 : 1 ∉ p1.parts := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
    have hp2_no1 : 1 ∉ p2.parts := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
    have hp1_odds := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1
    have hp2_odds := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1
    simp only [pairs, Finset.mem_sigma, Multiset.mem_toFinset, Finset.mem_range] at hya1 hya2
    rcases hya1 with ⟨hy1_in, ha1_lt⟩
    rcases hya2 with ⟨hy2_in, ha2_lt⟩
    have hpow1 : 2 ^ a1 ≤ p1.parts.count y1 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp ha1_lt))
        (Nat.pow_log_le_self 2 (Nat.ne_of_gt (Multiset.count_pos.mpr hy1_in)))
    have hpow2 : 2 ^ a2 ≤ p2.parts.count y2 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp ha2_lt))
        (Nat.pow_log_le_self 2 (Nat.ne_of_gt (Multiset.count_pos.mpr hy2_in)))
    dsimp only at heq
    simp only [hpow1, hpow2, ↓reduceDIte] at heq
    have hparts := congrArg Nat.Partition.parts heq
    -- Count of `1` on both sides is `2^a1 * y1` and `2^a2 * y2`!
    have hc1 := congrArg (Multiset.count 1) hparts
    have h1_zero1 : (p1.parts - Multiset.replicate (2 ^ a1) y1).count 1 = 0 :=
      Multiset.count_eq_zero.mpr fun h => hp1_no1 (Multiset.subset_of_le (Multiset.sub_le_self _ _) h)
    have h1_zero2 : (p2.parts - Multiset.replicate (2 ^ a2) y2).count 1 = 0 :=
      Multiset.count_eq_zero.mpr fun h => hp2_no1 (Multiset.subset_of_le (Multiset.sub_le_self _ _) h)
    simp only [Multiset.count_add, h1_zero1, h1_zero2, zero_add, Multiset.count_replicate_self] at hc1
    obtain ⟨ha_eq, hy_eq⟩ := eq_of_pow_two_mul_odd
      ((mem_odds_iff.mp hp1_odds) y1 hy1_in)
      ((mem_odds_iff.mp hp2_odds) y2 hy2_in) hc1
    subst ha_eq; subst hy_eq
    -- Cancel `replicate (2^a1 * y1) 1` and restore `replicate (2^a1) y1`!
    have hsub_eq : p1.parts - Multiset.replicate (2 ^ a1) y1 = p2.parts - Multiset.replicate (2 ^ a1) y1 :=
      add_right_cancel hparts
    have hp_eq : p1 = p2 := Nat.Partition.ext (by
      rw [← Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hpow1),
          hsub_eq,
          Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hpow2)])
    subst hp_eq
    rfl

/-- Scaled error polynomial `E_scaled m = 2^43 * (43!)^2 * E(m)`. -/
def E_scaled (m : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 1 44,
    Nat.choose 44 r * 2 ^ (44 / r - 1) * m ^ (r - 1) * 2 ^ (44 - r) *
      (Nat.factorial 43 / Nat.factorial (r - 1)) ^ 2

def errScale : ℕ := 2 ^ 43 * (Nat.factorial 43) ^ 2

/-- Stars-and-bars: number of `e : Fin r → ℕ` with `∀ i, 1 ≤ e i` and `∑ i, e i ≤ N` is `≤ C(N, r)`. -/
lemma card_compositions_le_choose (N r : ℕ) :
    ((Fintype.piFinset fun _ : Fin r => Finset.Icc 1 N).filter
      fun e => ∑ i : Fin r, e i ≤ N).card ≤ Nat.choose N r := by
  have hcard_p : ((Finset.Icc 1 N).powersetCard r).card = Nat.choose N r := by
    simp [Finset.card_powersetCard, Nat.card_Icc]
  rw [← hcard_p]
  -- Map `e` to the `r`-element subset of prefix sums `{∑_{j ≤ i} e j | i : Fin r} ⊆ Icc 1 N`
  let pref (e : Fin r → ℕ) (i : Fin r) : ℕ := ∑ j ∈ Finset.univ.filter (· ≤ i), e j
  have hstrict : ∀ e, (∀ i, 1 ≤ e i) → StrictMono (pref e) := by
    intro e he i j hij
    unfold pref
    have hss : Finset.univ.filter (· ≤ i) ⊂ Finset.univ.filter (· ≤ j) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by simp at hx ⊢; exact le_trans hx (le_of_lt hij), fun h => ?_⟩
      have hj_in : j ∈ Finset.univ.filter (· ≤ j) := by simp
      rw [← h] at hj_in; simp at hj_in; exact not_le_of_gt hij hj_in
    have hle := Finset.sum_lt_sum_of_subset (Finset.ssubset_iff_subset_ne.mp hss).1
      (by simp : j ∈ Finset.univ.filter (· ≤ j))
      (by simp [not_le_of_gt hij])
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (he j))
      (fun _ _ _ => Nat.zero_le _)
    exact hle
  refine Finset.card_le_card_of_injOn (fun e => Finset.univ.image (pref e)) ?_ ?_
  · intro e he
    rw [Finset.mem_coe] at he ⊢
    have he1 : ∀ i, 1 ≤ e i := fun i =>
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp he).1 i)).1
    have hesum : ∑ i : Fin r, e i ≤ N := (Finset.mem_filter.mp he).2
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · calc 1 ≤ e i := he1 i
          _ ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), e j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
      · exact le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) hesum
    · rw [Finset.card_image_of_injective _ (hstrict e he1).injective, Finset.card_univ, Fintype.card_fin]
  · intro e1 he1 e2 he2 himg
    dsimp only at himg
    rw [Finset.mem_coe] at he1 he2
    have h1 : ∀ i, 1 ≤ e1 i := fun i =>
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp he1).1 i)).1
    have h2 : ∀ i, 1 ≤ e2 i := fun i =>
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp he2).1 i)).1
    have hpref_eq : pref e1 = pref e2 := by
      have hs1 := hstrict e1 h1
      have hs2 := hstrict e2 h2
      ext i
      induction hi : i.val using Nat.strong_induction_on generalizing i with
      | h k ih =>
        have hm1 : pref e1 i ∈ Finset.univ.image (pref e2) := by
          rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨j2, _, hj2⟩ := Finset.mem_image.mp hm1
        have hm2 : pref e2 i ∈ Finset.univ.image (pref e1) := by
          rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨j1, _, hj1⟩ := Finset.mem_image.mp hm2
        have hij2 : i ≤ j2 := by
          by_contra hlt
          have hlt' : j2 < i := not_le.mp hlt
          have := ih j2.val (by omega) j2 rfl
          rw [← this] at hj2
          exact ne_of_lt (hs1 hlt') hj2
        have hij1 : i ≤ j1 := by
          by_contra hlt
          have hlt' : j1 < i := not_le.mp hlt
          have := ih j1.val (by omega) j1 rfl
          rw [this] at hj1
          exact ne_of_lt (hs2 hlt') hj1
        have hle1 : pref e2 i ≤ pref e1 i := hj2 ▸ hs2.monotone hij2
        have hle2 : pref e1 i ≤ pref e2 i := hj1 ▸ hs1.monotone hij1
        omega
    ext i
    have hstep : ∀ e : Fin r → ℕ, ∀ i : Fin r,
        pref e i = e i + ∑ j ∈ Finset.univ.filter (· < i), e j := by
      intro e i
      unfold pref
      have hdisj : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
        ext x; simp [le_iff_eq_or_lt]
      rw [hdisj, Finset.sum_insert (by simp)]
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | h k ih =>
      have hp1 := hstep e1 i
      have hp2 := hstep e2 i
      have hpeq := congrFun hpref_eq i
      have hsum_lt : ∑ j ∈ Finset.univ.filter (· < i), e1 j =
          ∑ j ∈ Finset.univ.filter (· < i), e2 j :=
        Finset.sum_congr rfl fun j hj => by
          have hjlt : j.val < k := by rw [← hi]; exact Finset.mem_filter.mp hj |>.2
          exact ih j.val hjlt j rfl
      omega

/-- Weighted stars-and-bars: for positive weights `w : Fin k → ℕ`,
    `(∏ i, w i) * |{z : Fin k → ℕ | (∀ i, 1 ≤ z i) ∧ ∑ i, w i * z i ≤ M}| ≤ C(M, k)`. -/
lemma weighted_stars_and_bars {k M : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 1 ≤ w i) :
    (∏ i : Fin k, w i) *
      ((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 M).filter
        fun z => ∑ i : Fin k, w i * z i ≤ M).card ≤ Nat.choose M k := by
  let Z := (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 M).filter
    fun z => ∑ i : Fin k, w i * z i ≤ M
  let U := Fintype.piFinset fun i : Fin k => Finset.range (w i)
  have hUcard : U.card = ∏ i : Fin k, w i := by
    simp [U, Fintype.card_piFinset]
  rw [← hUcard, mul_comm, ← Finset.card_product]
  refine le_trans ?_ (card_compositions_le_choose M k)
  refine Finset.card_le_card_of_injOn
    (fun zu : (Fin k → ℕ) × (Fin k → ℕ) => fun i : Fin k => w i * (zu.1 i - 1) + zu.2 i + 1)
    ?_ ?_
  · intro zu hzu
    rw [Finset.mem_coe, Finset.mem_product] at hzu
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    have hz1 : ∀ i, 1 ≤ zu.1 i := fun i =>
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hzu.1).1 i)).1
    have hzsum : ∑ i : Fin k, w i * zu.1 i ≤ M := (Finset.mem_filter.mp hzu.1).2
    have hu : ∀ i, zu.2 i < w i := fun i => Finset.mem_range.mp (Fintype.mem_piFinset.mp hzu.2 i)
    have hle_term : ∀ i, w i * (zu.1 i - 1) + zu.2 i + 1 ≤ w i * zu.1 i := by
      intro i
      have h1 := hz1 i
      have h2 := hu i
      have hmul : w i * (zu.1 i - 1) + w i = w i * zu.1 i := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
      omega
    have hsum_le : ∑ i : Fin k, (w i * (zu.1 i - 1) + zu.2 i + 1) ≤ M :=
      le_trans (Finset.sum_le_sum fun i _ => hle_term i) hzsum
    refine ⟨fun i => Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩, hsum_le⟩
    exact le_trans (Finset.single_le_sum (f := fun j : Fin k => w j * (zu.1 j - 1) + zu.2 j + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum_le
  · intro zu1 hzu1 zu2 hzu2 heq
    rw [Finset.mem_coe, Finset.mem_product] at hzu1 hzu2
    have hz1 : ∀ i, 1 ≤ zu1.1 i := fun i =>
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hzu1.1).1 i)).1
    have hz2 : ∀ i, 1 ≤ zu2.1 i := fun i =>
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hzu2.1).1 i)).1
    have hu1 : ∀ i, zu1.2 i < w i := fun i => Finset.mem_range.mp (Fintype.mem_piFinset.mp hzu1.2 i)
    have hu2 : ∀ i, zu2.2 i < w i := fun i => Finset.mem_range.mp (Fintype.mem_piFinset.mp hzu2.2 i)
    ext i
    · have hi := congrFun heq i
      dsimp only at hi
      have hdm : w i * (zu1.1 i - 1) + zu1.2 i = w i * (zu2.1 i - 1) + zu2.2 i := by omega
      have hq : zu1.1 i - 1 = zu2.1 i - 1 := by
        have h1 : (w i * (zu1.1 i - 1) + zu1.2 i) / w i = zu1.1 i - 1 := by
          rw [Nat.mul_add_div (hw i), Nat.div_eq_of_lt (hu1 i), add_zero]
        have h2 : (w i * (zu2.1 i - 1) + zu2.2 i) / w i = zu2.1 i - 1 := by
          rw [Nat.mul_add_div (hw i), Nat.div_eq_of_lt (hu2 i), add_zero]
        rw [← h1, hdm, h2]
      have := hz1 i; have := hz2 i; omega
    · have hi := congrFun heq i
      dsimp only at hi
      have hdm : w i * (zu1.1 i - 1) + zu1.2 i = w i * (zu2.1 i - 1) + zu2.2 i := by omega
      have h1 : (w i * (zu1.1 i - 1) + zu1.2 i) % w i = zu1.2 i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hu1 i)]
      have h2 : (w i * (zu2.1 i - 1) + zu2.2 i) % w i = zu2.2 i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hu2 i)]
      rw [← h1, hdm, h2]

/-- Count of odd integers in `Icc 3 m` is at most `m / 2`. -/
lemma card_odd_Icc_three_le (m : ℕ) :
    ((Finset.Icc 3 m).filter Odd).card ≤ m / 2 := by
  -- Map `y ↦ (y - 3) / 2` injectively into `Finset.range (m / 2)`
  have hsub : ((Finset.Icc 3 m).filter Odd).image (fun y => (y - 3) / 2) ⊆ Finset.range (m / 2) := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hy
    rw [Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun y => (y - 3) / 2) ((Finset.Icc 3 m).filter Odd) := by
    intro y1 hy1 y2 hy2 heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy1 hy2
    rcases hy1.2 with ⟨k1, hk1⟩
    rcases hy2.2 with ⟨k2, hk2⟩
    omega
  rw [← Finset.card_image_of_injOn hinj]
  calc (((Finset.Icc 3 m).filter Odd).image (fun y => (y - 3) / 2)).card
      ≤ (Finset.range (m / 2)).card := Finset.card_le_card hsub
    _ = m / 2 := Finset.card_range _

/-- `(a.choose k) * k! ≤ a^k`. -/
lemma choose_mul_factorial_le_pow (a k : ℕ) : Nat.choose a k * Nat.factorial k ≤ a ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow a k

/-- `∑ x ∈ s.toFinset, s.count x * x = s.sum`. -/
lemma multiset_sum_eq_sum_count (s : Multiset ℕ) :
    ∑ x ∈ s.toFinset, s.count x * x = s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · have htf : (a ::ₘ s).toFinset = s.toFinset := by ext x; simp [ha]
      rw [htf, Multiset.sum_cons, ← ih]
      have hmem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [← Finset.add_sum_erase s.toFinset (fun x => (a ::ₘ s).count x * x) hmem,
          ← Finset.add_sum_erase s.toFinset (fun x => s.count x * x) hmem]
      have hrest : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x * x =
          ∑ x ∈ s.toFinset.erase a, s.count x * x :=
        Finset.sum_congr rfl fun x hx => by
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
      rw [hrest, Multiset.count_cons_self]; ring
    · have htf : (a ::ₘ s).toFinset = insert a s.toFinset := by ext x; simp
      rw [htf, Finset.sum_insert (by simp [ha]), Multiset.sum_cons, ← ih]
      have hrest : ∑ x ∈ s.toFinset, (a ::ₘ s).count x * x =
          ∑ x ∈ s.toFinset, s.count x * x :=
        Finset.sum_congr rfl fun x hx => by
          have hne : x ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp hx)
          rw [Multiset.count_cons_of_ne hne]
      rw [hrest, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha]; ring

/-- **Upper bound on low-weight partitions:** `errScale * |{p ∈ oddsNoOne m | partWeight p ≤ 44}| ≤ E_scaled m`. -/
lemma card_oddsNoOne_le_weight_44 (m : ℕ) (hm : 1 ≤ m) :
    errScale * ((oddsNoOne m).filter fun p => partWeight p ≤ 44).card ≤ E_scaled m := by
  classical
  let Low := (oddsNoOne m).filter fun p => partWeight p ≤ 44
  have hmaps : ∀ p ∈ Low, p.parts.toFinset.card ∈ Finset.Icc 1 44 := by
    intro p hp
    have hw : partWeight p ≤ 44 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra h0
      have hemp : p.parts.toFinset = ∅ := Finset.card_eq_zero.mp (by omega)
      have hp0 : p.parts = 0 := Multiset.toFinset_eq_empty.mp hemp
      have hsum := p.parts_sum; rw [hp0] at hsum; simp at hsum; omega
    · calc p.parts.toFinset.card = ∑ _y ∈ p.parts.toFinset, 1 := by simp
        _ ≤ ∑ y ∈ p.parts.toFinset, (Nat.log 2 (p.parts.count y) + 1) :=
          Finset.sum_le_sum fun _ _ => by omega
        _ = partWeight p := rfl
        _ ≤ 44 := hw
  have hsplit : Low.card = ∑ r ∈ Finset.Icc 1 44, (Low.filter fun p => p.parts.toFinset.card = r).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hp => ⟨p.parts.toFinset.card, hmaps p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
    · intro r1 _ r2 _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
        hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [hsplit, Finset.mul_sum, E_scaled]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr_bounds := Finset.mem_Icc.mp hr
  let k := r - 1
  have hr_eq : r = k + 1 := by omega
  let Low_r := Low.filter fun p => p.parts.toFinset.card = r
  -- Canonical minimum-weight element `yMin p` of `p.parts.toFinset`
  let yMin (p : Nat.Partition m) : ℕ :=
    if h : p.parts.toFinset.Nonempty then
      Classical.choose (Finset.exists_min_image p.parts.toFinset
        (fun y => Nat.log 2 (p.parts.count y) + 1) h)
    else 0
  have hyMin_spec : ∀ p ∈ Low_r, yMin p ∈ p.parts.toFinset ∧
      ∀ y ∈ p.parts.toFinset,
        Nat.log 2 (p.parts.count (yMin p)) + 1 ≤ Nat.log 2 (p.parts.count y) + 1 := by
    intro p hp
    have hcard_r : p.parts.toFinset.card = r := (Finset.mem_filter.mp hp).2
    have hne : p.parts.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    simp only [yMin, hne, ↓reduceDIte]
    exact Classical.choose_spec (Finset.exists_min_image p.parts.toFinset
      (fun y => Nat.log 2 (p.parts.count y) + 1) hne)
  -- Target sigma set: `e ∈ Comps`, `mult ∈ Mults e`, `z ∈ ZSet mult`
  let lastIdx : Fin r := ⟨k, by omega⟩
  let Comps := (Fintype.piFinset fun _ : Fin r => Finset.Icc 1 44).filter
    fun e => ∑ i : Fin r, e i ≤ 44 ∧ e lastIdx ≤ 44 / r
  let Mults (e : Fin r → ℕ) : Finset (Fin r → ℕ) :=
    Fintype.piFinset fun i : Fin r => Finset.Ico (2 ^ (e i - 1)) (2 ^ (e i))
  let ZSet (mult : Fin r → ℕ) : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 (m / 2)).filter
      fun z => ∑ i : Fin k, mult ⟨i.val, by omega⟩ * z i ≤ m / 2
  -- Inject `Low_r ×ˢ univ (Equiv.Perm (Fin k))` into `Comps.sigma (fun e => (Mults e).sigma ZSet)`
  have hcard_perm : Nat.factorial k * Low_r.card ≤
      (Comps.sigma fun e => (Mults e).sigma ZSet).card := by
    have hfp : (Low_r ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).card =
        Nat.factorial k * Low_r.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, mul_comm]
    rw [← hfp]
    let toTuple : Nat.Partition m × Equiv.Perm (Fin k) →
        (e : Fin r → ℕ) × ((mult : Fin r → ℕ) × (Fin k → ℕ)) := fun ⟨p, σ⟩ =>
      let ym := yMin p
      let l' := (p.parts.toFinset.erase ym).sort (· ≤ ·)
      let y : Fin r → ℕ := fun i => if h : i.val < k then l'.getD (σ ⟨i.val, h⟩).val 0 else ym
      let e : Fin r → ℕ := fun i => Nat.log 2 (p.parts.count (y i)) + 1
      let mult : Fin r → ℕ := fun i => p.parts.count (y i)
      let z : Fin k → ℕ := fun i => (l'.getD (σ i).val 0 - 1) / 2
      ⟨e, ⟨mult, z⟩⟩
    refine Finset.card_le_card_of_injOn toTuple ?_ ?_
    · intro pσ hpσ
      rcases pσ with ⟨p, σ⟩
      rw [Finset.mem_coe, Finset.mem_product] at hpσ
      have hp := hpσ.1
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sigma]
      have hpL := (Finset.mem_filter.mp hp).1
      have hcard_r : p.parts.toFinset.card = r := (Finset.mem_filter.mp hp).2
      have hp_no1 := (Finset.mem_filter.mp hpL).1
      have hp_hw : partWeight p ≤ 44 := (Finset.mem_filter.mp hpL).2
      have hp_odds := (Finset.mem_filter.mp hp_no1).1
      have h1_not : 1 ∉ p.parts := (Finset.mem_filter.mp hp_no1).2
      obtain ⟨hym_mem, hym_min⟩ := hyMin_spec p hp
      set ym := yMin p
      set S' := p.parts.toFinset.erase ym
      have hS'_card : S'.card = k := by
        rw [Finset.card_erase_of_mem hym_mem, hcard_r]
      set l' := S'.sort (· ≤ ·)
      have hlen' : l'.length = k := by simp [l', hS'_card]
      have hnod' : l'.Nodup := Finset.sort_nodup S' (· ≤ ·)
      have hmem' : ∀ x, x ∈ l' ↔ x ∈ S' := fun x => Finset.mem_sort (· ≤ ·)
      let y : Fin r → ℕ := fun i => if h : i.val < k then l'.getD (σ ⟨i.val, h⟩).val 0 else ym
      have hy_mem : ∀ i : Fin r, y i ∈ p.parts.toFinset := by
        intro i
        dsimp only [y]
        split_ifs with h
        · have hi : (σ ⟨i.val, h⟩).val < l'.length := hlen'.symm ▸ (σ ⟨i.val, h⟩).isLt
          have hget : l'.getD (σ ⟨i.val, h⟩).val 0 ∈ l' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            exact List.getElem_mem hi
          exact Finset.mem_of_mem_erase ((hmem' _).mp hget)
        · exact hym_mem
      have hy_inj : Function.Injective y := by
        intro i j hij
        dsimp only [y] at hij
        by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
          simp only [hi, hj, ↓reduceDIte] at hij
        · have hi' : (σ ⟨i.val, hi⟩).val < l'.length := hlen'.symm ▸ (σ ⟨i.val, hi⟩).isLt
          have hj' : (σ ⟨j.val, hj⟩).val < l'.length := hlen'.symm ▸ (σ ⟨j.val, hj⟩).isLt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
            List.getElem?_eq_getElem hj', Option.getD_some] at hij
          have hidx : (σ ⟨i.val, hi⟩).val = (σ ⟨j.val, hj⟩).val :=
            (List.Nodup.getElem_inj_iff hnod').mp hij
          have hfin : (⟨i.val, hi⟩ : Fin k) = ⟨j.val, hj⟩ := σ.injective (Fin.ext hidx)
          exact Fin.ext (by simpa using congrArg Fin.val hfin)
        · exfalso
          have hi' : (σ ⟨i.val, hi⟩).val < l'.length := hlen'.symm ▸ (σ ⟨i.val, hi⟩).isLt
          have hget : l'.getD (σ ⟨i.val, hi⟩).val 0 ∈ l' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
            exact List.getElem_mem hi'
          exact (Finset.mem_erase.mp ((hmem' _).mp hget)).1 hij
        · exfalso
          have hj' : (σ ⟨j.val, hj⟩).val < l'.length := hlen'.symm ▸ (σ ⟨j.val, hj⟩).isLt
          have hget : l'.getD (σ ⟨j.val, hj⟩).val 0 ∈ l' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
            exact List.getElem_mem hj'
          exact (Finset.mem_erase.mp ((hmem' _).mp hget)).1 hij.symm
        · exact Fin.ext (by omega)
      have hy_img : Finset.univ.image y = p.parts.toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact hy_mem i
        · rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin, hcard_r]
      have hsum_e : ∑ i : Fin r, (Nat.log 2 (p.parts.count (y i)) + 1) = partWeight p := by
        unfold partWeight
        rw [← hy_img, Finset.sum_image (fun a _ b _ h => hy_inj h)]
      refine ⟨?_, ?_, ?_⟩
      · -- `e ∈ Comps`
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        dsimp only [toTuple]
        refine ⟨fun i => Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_, ?_⟩
        · have hle : Nat.log 2 (p.parts.count (y i)) + 1 ≤
              ∑ j : Fin r, (Nat.log 2 (p.parts.count (y j)) + 1) :=
            Finset.single_le_sum (f := fun j : Fin r => Nat.log 2 (p.parts.count (y j)) + 1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          exact le_trans hle (hsum_e ▸ hp_hw)
        · exact hsum_e ▸ hp_hw
        · have hylast : y lastIdx = ym := by simp [y, lastIdx]
          change Nat.log 2 (p.parts.count (y lastIdx)) + 1 ≤ 44 / r
          rw [hylast]
          have hmul_le : r * (Nat.log 2 (p.parts.count ym) + 1) ≤ 44 := by
            calc r * (Nat.log 2 (p.parts.count ym) + 1)
                = ∑ _x ∈ p.parts.toFinset, (Nat.log 2 (p.parts.count ym) + 1) := by
                  rw [Finset.sum_const, hcard_r, smul_eq_mul]
              _ ≤ ∑ x ∈ p.parts.toFinset, (Nat.log 2 (p.parts.count x) + 1) :=
                  Finset.sum_le_sum fun x hx => hym_min x hx
              _ = partWeight p := rfl
              _ ≤ 44 := hp_hw
          exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
      · -- `mult ∈ Mults e`
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Ico]
        have hcnt_pos : 0 < p.parts.count (y i) :=
          Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hy_mem i))
        dsimp only [toTuple]
        simp only [Nat.add_sub_cancel]
        exact ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hcnt_pos), Nat.lt_pow_succ_log_self (by norm_num) _⟩
      · -- `z ∈ ZSet mult`
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        dsimp only [toTuple]
        have hz_sum : ∑ i : Fin k, p.parts.count (y ⟨i.val, by omega⟩) *
            ((l'.getD (σ i).val 0 - 1) / 2) ≤ m / 2 := by
          have h2 : 2 * ∑ i : Fin k, p.parts.count (y ⟨i.val, by omega⟩) *
              ((l'.getD (σ i).val 0 - 1) / 2) ≤ m := by
            rw [Finset.mul_sum]
            have hle_each : ∀ i : Fin k,
                2 * (p.parts.count (y ⟨i.val, by omega⟩) * ((l'.getD (σ i).val 0 - 1) / 2)) ≤
                p.parts.count (y ⟨i.val, by omega⟩) * y ⟨i.val, by omega⟩ := by
              intro i
              have hyi : y ⟨i.val, by omega⟩ = l'.getD (σ i).val 0 := by simp [y, i.isLt]
              rw [hyi]
              have hdiv : 2 * ((l'.getD (σ i).val 0 - 1) / 2) ≤ l'.getD (σ i).val 0 := by omega
              calc 2 * (p.parts.count (l'.getD (σ i).val 0) * ((l'.getD (σ i).val 0 - 1) / 2))
                  = p.parts.count (l'.getD (σ i).val 0) * (2 * ((l'.getD (σ i).val 0 - 1) / 2)) := by ring
                _ ≤ p.parts.count (l'.getD (σ i).val 0) * l'.getD (σ i).val 0 :=
                    Nat.mul_le_mul_left _ hdiv
            calc ∑ i : Fin k, 2 * (p.parts.count (y ⟨i.val, by omega⟩) * ((l'.getD (σ i).val 0 - 1) / 2))
                ≤ ∑ i : Fin k, p.parts.count (y ⟨i.val, by omega⟩) * y ⟨i.val, by omega⟩ :=
                  Finset.sum_le_sum fun i _ => hle_each i
              _ ≤ ∑ i : Fin r, p.parts.count (y i) * y i := by
                  have hsub : (Finset.univ : Finset (Fin k)).image (fun i : Fin k => (⟨i.val, by omega⟩ : Fin r)) ⊆ Finset.univ :=
                    Finset.subset_univ _
                  have hinj_fin : Function.Injective (fun i : Fin k => (⟨i.val, by omega⟩ : Fin r)) := by
                    intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  calc ∑ i : Fin k, p.parts.count (y ⟨i.val, by omega⟩) * y ⟨i.val, by omega⟩
                      = ∑ j ∈ (Finset.univ : Finset (Fin k)).image (fun i : Fin k => (⟨i.val, by omega⟩ : Fin r)),
                          p.parts.count (y j) * y j :=
                        (Finset.sum_image (f := fun j : Fin r => p.parts.count (y j) * y j)
                          (fun a _ b _ h => hinj_fin h)).symm
                    _ ≤ ∑ j : Fin r, p.parts.count (y j) * y j :=
                        Finset.sum_le_sum_of_subset hsub
              _ = ∑ x ∈ p.parts.toFinset, p.parts.count x * x := by
                  rw [← hy_img, Finset.sum_image (fun a _ b _ h => hy_inj h)]
              _ = p.parts.sum := multiset_sum_eq_sum_count p.parts
              _ = m := p.parts_sum
          omega
        refine ⟨fun i => Finset.mem_Icc.mpr ⟨?_, ?_⟩, hz_sum⟩
        · change 1 ≤ (l'.getD (σ i).val 0 - 1) / 2
          have hyi_eq : y ⟨i.val, by omega⟩ = l'.getD (σ i).val 0 := by simp [y, i.isLt]
          have hmem_p : l'.getD (σ i).val 0 ∈ p.parts :=
            Multiset.mem_toFinset.mp (hyi_eq ▸ hy_mem ⟨i.val, by omega⟩)
          have hodd : Odd (l'.getD (σ i).val 0) := (mem_odds_iff.mp hp_odds) _ hmem_p
          have hne1 : l'.getD (σ i).val 0 ≠ 1 := fun h => h1_not (h ▸ hmem_p)
          rcases hodd with ⟨q, hq⟩
          omega
        · change (l'.getD (σ i).val 0 - 1) / 2 ≤ m / 2
          have hyi_eq : y ⟨i.val, by omega⟩ = l'.getD (σ i).val 0 := by simp [y, i.isLt]
          have hcnt_pos : 1 ≤ p.parts.count (y ⟨i.val, by omega⟩) :=
            Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hy_mem ⟨i.val, by omega⟩))
          have hle_single : p.parts.count (y ⟨i.val, by omega⟩) * ((l'.getD (σ i).val 0 - 1) / 2) ≤ m / 2 :=
            le_trans (Finset.single_le_sum
              (f := fun j : Fin k => p.parts.count (y ⟨j.val, by omega⟩) * ((l'.getD (σ j).val 0 - 1) / 2))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hz_sum
          have : 1 * ((l'.getD (σ i).val 0 - 1) / 2) ≤ p.parts.count (y ⟨i.val, by omega⟩) * ((l'.getD (σ i).val 0 - 1) / 2) :=
            Nat.mul_le_mul_right _ hcnt_pos
          omega
    · -- Injectivity of `toTuple`
      intro pσ1 hpσ1 pσ2 hpσ2 heq
      rcases pσ1 with ⟨p1, σ1⟩
      rcases pσ2 with ⟨p2, σ2⟩
      rw [Finset.mem_coe, Finset.mem_product] at hpσ1 hpσ2
      have hp1 := hpσ1.1
      have hp2 := hpσ2.1
      have hp1L := (Finset.mem_filter.mp hp1).1
      have hp2L := (Finset.mem_filter.mp hp2).1
      have hcard1 : p1.parts.toFinset.card = r := (Finset.mem_filter.mp hp1).2
      have hcard2 : p2.parts.toFinset.card = r := (Finset.mem_filter.mp hp2).2
      have hp1_odds := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1L).1).1
      have hp2_odds := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2L).1).1
      have h1_not1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1L).1).2
      have h1_not2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2L).1).2
      obtain ⟨hym1_mem, _⟩ := hyMin_spec p1 hp1
      obtain ⟨hym2_mem, _⟩ := hyMin_spec p2 hp2
      set ym1 := yMin p1
      set ym2 := yMin p2
      set S1' := p1.parts.toFinset.erase ym1
      set S2' := p2.parts.toFinset.erase ym2
      set l1' := S1'.sort (· ≤ ·)
      set l2' := S2'.sort (· ≤ ·)
      have hlen1' : l1'.length = k := by simp [l1', S1', Finset.card_erase_of_mem hym1_mem, hcard1]; omega
      have hlen2' : l2'.length = k := by simp [l2', S2', Finset.card_erase_of_mem hym2_mem, hcard2]; omega
      have hnod1' : l1'.Nodup := Finset.sort_nodup S1' (· ≤ ·)
      have hnod2' : l2'.Nodup := Finset.sort_nodup S2' (· ≤ ·)
      let y1 : Fin r → ℕ := fun i => if h : i.val < k then l1'.getD (σ1 ⟨i.val, h⟩).val 0 else ym1
      let y2 : Fin r → ℕ := fun i => if h : i.val < k then l2'.getD (σ2 ⟨i.val, h⟩).val 0 else ym2
      have hmult_z : (⟨fun i => p1.parts.count (y1 i), fun i => (l1'.getD (σ1 i).val 0 - 1) / 2⟩ :
          (mult : Fin r → ℕ) × (Fin k → ℕ)) =
          ⟨fun i => p2.parts.count (y2 i), fun i => (l2'.getD (σ2 i).val 0 - 1) / 2⟩ :=
        eq_of_heq (Sigma.mk.inj heq).2
      have hmult : (fun i : Fin r => p1.parts.count (y1 i)) = (fun i : Fin r => p2.parts.count (y2 i)) :=
        congrArg Sigma.fst hmult_z
      have hz : (fun i : Fin k => (l1'.getD (σ1 i).val 0 - 1) / 2) =
          (fun i : Fin k => (l2'.getD (σ2 i).val 0 - 1) / 2) :=
        eq_of_heq (Sigma.mk.inj hmult_z).2
      -- Step 1: `y1 ⟨i, _⟩ = y2 ⟨i, _⟩` for all `i : Fin k` (since both are odd and have equal `(y - 1)/2`)
      have hy_init_eq : ∀ i : Fin k, l1'.getD (σ1 i).val 0 = l2'.getD (σ2 i).val 0 := by
        intro i
        have hzi := congrFun hz i
        have hi1 : (σ1 i).val < l1'.length := hlen1'.symm ▸ (σ1 i).isLt
        have hi2 : (σ2 i).val < l2'.length := hlen2'.symm ▸ (σ2 i).isLt
        have hm1 : l1'.getD (σ1 i).val 0 ∈ p1.parts := by
          have hget : l1'.getD (σ1 i).val 0 ∈ l1' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; exact List.getElem_mem hi1
          exact Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase ((Finset.mem_sort (· ≤ ·)).mp hget))
        have hm2 : l2'.getD (σ2 i).val 0 ∈ p2.parts := by
          have hget : l2'.getD (σ2 i).val 0 ∈ l2' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; exact List.getElem_mem hi2
          exact Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase ((Finset.mem_sort (· ≤ ·)).mp hget))
        rcases (mem_odds_iff.mp hp1_odds) _ hm1 with ⟨q1, hq1⟩
        rcases (mem_odds_iff.mp hp2_odds) _ hm2 with ⟨q2, hq2⟩
        omega
      -- Step 2: Recover `ym1 = ym2` from `∑ mult i * y i = m`!
      have hy1_inj : Function.Injective y1 := by
        intro a b hab
        dsimp only [y1] at hab
        by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
          simp only [ha, hb, ↓reduceDIte] at hab
        · have ha' : (σ1 ⟨a.val, ha⟩).val < l1'.length := hlen1'.symm ▸ (σ1 ⟨a.val, ha⟩).isLt
          have hb' : (σ1 ⟨b.val, hb⟩).val < l1'.length := hlen1'.symm ▸ (σ1 ⟨b.val, hb⟩).isLt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
            List.getElem?_eq_getElem hb', Option.getD_some] at hab
          have hidx := (List.Nodup.getElem_inj_iff hnod1').mp hab
          exact Fin.ext (by simpa using congrArg Fin.val (σ1.injective (Fin.ext hidx)))
        · exfalso
          have ha' : (σ1 ⟨a.val, ha⟩).val < l1'.length := hlen1'.symm ▸ (σ1 ⟨a.val, ha⟩).isLt
          have hget : l1'.getD (σ1 ⟨a.val, ha⟩).val 0 ∈ l1' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha']; exact List.getElem_mem ha'
          exact (Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hget)).1 hab
        · exfalso
          have hb' : (σ1 ⟨b.val, hb⟩).val < l1'.length := hlen1'.symm ▸ (σ1 ⟨b.val, hb⟩).isLt
          have hget : l1'.getD (σ1 ⟨b.val, hb⟩).val 0 ∈ l1' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb']; exact List.getElem_mem hb'
          exact (Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hget)).1 hab.symm
        · exact Fin.ext (by omega)
      have hy2_inj : Function.Injective y2 := by
        intro a b hab
        dsimp only [y2] at hab
        by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
          simp only [ha, hb, ↓reduceDIte] at hab
        · have ha' : (σ2 ⟨a.val, ha⟩).val < l2'.length := hlen2'.symm ▸ (σ2 ⟨a.val, ha⟩).isLt
          have hb' : (σ2 ⟨b.val, hb⟩).val < l2'.length := hlen2'.symm ▸ (σ2 ⟨b.val, hb⟩).isLt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
            List.getElem?_eq_getElem hb', Option.getD_some] at hab
          have hidx := (List.Nodup.getElem_inj_iff hnod2').mp hab
          exact Fin.ext (by simpa using congrArg Fin.val (σ2.injective (Fin.ext hidx)))
        · exfalso
          have ha' : (σ2 ⟨a.val, ha⟩).val < l2'.length := hlen2'.symm ▸ (σ2 ⟨a.val, ha⟩).isLt
          have hget : l2'.getD (σ2 ⟨a.val, ha⟩).val 0 ∈ l2' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha']; exact List.getElem_mem ha'
          exact (Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hget)).1 hab
        · exfalso
          have hb' : (σ2 ⟨b.val, hb⟩).val < l2'.length := hlen2'.symm ▸ (σ2 ⟨b.val, hb⟩).isLt
          have hget : l2'.getD (σ2 ⟨b.val, hb⟩).val 0 ∈ l2' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb']; exact List.getElem_mem hb'
          exact (Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hget)).1 hab.symm
        · exact Fin.ext (by omega)
      have hy1_img : Finset.univ.image y1 = p1.parts.toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          dsimp only [y1]
          split_ifs with hi
          · have hi' : (σ1 ⟨i.val, hi⟩).val < l1'.length := hlen1'.symm ▸ (σ1 ⟨i.val, hi⟩).isLt
            have hget : l1'.getD (σ1 ⟨i.val, hi⟩).val 0 ∈ l1' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem hi'
            exact Finset.mem_of_mem_erase ((Finset.mem_sort (· ≤ ·)).mp hget)
          · exact hym1_mem
        · rw [Finset.card_image_of_injective _ hy1_inj, Finset.card_univ, Fintype.card_fin, hcard1]
      have hy2_img : Finset.univ.image y2 = p2.parts.toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          dsimp only [y2]
          split_ifs with hi
          · have hi' : (σ2 ⟨i.val, hi⟩).val < l2'.length := hlen2'.symm ▸ (σ2 ⟨i.val, hi⟩).isLt
            have hget : l2'.getD (σ2 ⟨i.val, hi⟩).val 0 ∈ l2' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem hi'
            exact Finset.mem_of_mem_erase ((Finset.mem_sort (· ≤ ·)).mp hget)
          · exact hym2_mem
        · rw [Finset.card_image_of_injective _ hy2_inj, Finset.card_univ, Fintype.card_fin, hcard2]
      have hsum1 : ∑ i : Fin r, p1.parts.count (y1 i) * y1 i = m := by
        rw [← Finset.sum_image (f := fun x => p1.parts.count x * x) (fun a _ b _ h => hy1_inj h),
            hy1_img, multiset_sum_eq_sum_count, p1.parts_sum]
      have hsum2 : ∑ i : Fin r, p2.parts.count (y2 i) * y2 i = m := by
        rw [← Finset.sum_image (f := fun x => p2.parts.count x * x) (fun a _ b _ h => hy2_inj h),
            hy2_img, multiset_sum_eq_sum_count, p2.parts_sum]
      have hsplit1 := Finset.add_sum_erase Finset.univ (fun i : Fin r => p1.parts.count (y1 i) * y1 i) (Finset.mem_univ lastIdx)
      have hsplit2 := Finset.add_sum_erase Finset.univ (fun i : Fin r => p2.parts.count (y2 i) * y2 i) (Finset.mem_univ lastIdx)
      have hrest_eq : ∑ i ∈ Finset.univ.erase lastIdx, p1.parts.count (y1 i) * y1 i =
          ∑ i ∈ Finset.univ.erase lastIdx, p2.parts.count (y2 i) * y2 i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hilt : i.val < k := by
          have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
          have hval : i.val ≠ k := fun h => hne (Fin.ext h)
          have := i.isLt
          omega
        rw [congrFun hmult i]
        have hyi1 : y1 i = l1'.getD (σ1 ⟨i.val, hilt⟩).val 0 := by simp [y1, hilt]
        have hyi2 : y2 i = l2'.getD (σ2 ⟨i.val, hilt⟩).val 0 := by simp [y2, hilt]
        rw [hyi1, hyi2, hy_init_eq ⟨i.val, hilt⟩]
      have hlast_mul : p1.parts.count ym1 * ym1 = p1.parts.count ym1 * ym2 := by
        have hyl1 : y1 lastIdx = ym1 := by simp [y1, lastIdx]
        have hyl2 : y2 lastIdx = ym2 := by simp [y2, lastIdx]
        have hm_last : p1.parts.count ym1 = p2.parts.count ym2 := by
          have := congrFun hmult lastIdx; rwa [hyl1, hyl2] at this
        rw [hyl1] at hsplit1
        rw [hyl2, ← hm_last] at hsplit2
        omega
      have hcnt_pos : 0 < p1.parts.count ym1 :=
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hym1_mem)
      have hym_eq : ym1 = ym2 := Nat.eq_of_mul_eq_mul_left hcnt_pos hlast_mul
      have hy_eq : ∀ i : Fin r, y1 i = y2 i := by
        intro i
        dsimp only [y1, y2]
        split_ifs with h
        · exact hy_init_eq ⟨i.val, h⟩
        · exact hym_eq
      -- Step 3: `p1 = p2`
      have hp_eq : p1 = p2 := by
        apply Nat.Partition.ext
        ext x
        by_cases hx : x ∈ p1.parts.toFinset
        · rw [← hy1_img] at hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          have := congrFun hmult i
          rw [hy_eq i] at this ⊢
          exact this
        · have hx2 : x ∉ p2.parts.toFinset := by
            intro h2
            rw [← hy2_img] at h2
            rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
            exact hx (hy1_img ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hy_eq i⟩)
          rw [Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h)),
              Multiset.count_eq_zero.mpr (fun h => hx2 (Multiset.mem_toFinset.mpr h))]
      -- Step 4: `σ1 = σ2`
      subst hp_eq
      refine Prod.ext rfl (Equiv.ext fun i => Fin.ext ?_)
      have hi1 : (σ1 i).val < l1'.length := hlen1'.symm ▸ (σ1 i).isLt
      have hi2 : (σ2 i).val < l1'.length := hlen1'.symm ▸ (σ2 i).isLt
      have hl_eq : l2' = l1' := rfl
      have hget := hy_init_eq i
      rw [hl_eq] at hget
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
        List.getElem?_eq_getElem hi2, Option.getD_some] at hget
      exact (List.Nodup.getElem_inj_iff hnod1').mp hget
  -- Now bound `(Comps.sigma (fun e => (Mults e).sigma ZSet)).card ≤ C(44, r) * 2^(44/r - 1) * C(m/2, k)`!
  have hcard_sigma : (Comps.sigma fun e => (Mults e).sigma ZSet).card ≤
      Nat.choose 44 r * 2 ^ (44 / r - 1) * Nat.choose (m / 2) k := by
    rw [Finset.card_sigma]
    calc ∑ e ∈ Comps, ((Mults e).sigma ZSet).card
        ≤ ∑ _e ∈ Comps, (2 ^ (44 / r - 1) * Nat.choose (m / 2) k) := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [Finset.card_sigma]
          have he1 : ∀ i : Fin r, 1 ≤ e i := fun i =>
            (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp he).1 i)).1
          have helast : e lastIdx ≤ 44 / r := (Finset.mem_filter.mp he).2.2
          -- Split `Mults e` into `(mInit, mLast)` via `MultsInit ×ˢ MultLast`
          let MultsInit : Finset (Fin k → ℕ) :=
            Fintype.piFinset fun i : Fin k => Finset.Ico (2 ^ (e ⟨i.val, by omega⟩ - 1)) (2 ^ (e ⟨i.val, by omega⟩))
          let MultLast : Finset ℕ := Finset.Ico (2 ^ (e lastIdx - 1)) (2 ^ (e lastIdx))
          let combine (mI : Fin k → ℕ) (mL : ℕ) : Fin r → ℕ :=
            fun i => if h : i.val < k then mI ⟨i.val, h⟩ else mL
          have hbij : ∑ mult ∈ Mults e, (ZSet mult).card =
              ∑ p ∈ MultsInit ×ˢ MultLast, (ZSet (combine p.1 p.2)).card := by
            symm
            refine Finset.sum_bij (fun p _ => combine p.1 p.2) ?_ ?_ ?_ ?_
            · intro p hp
              rw [Finset.mem_product] at hp
              rw [Fintype.mem_piFinset]
              intro i
              dsimp only [combine]
              split_ifs with h
              · exact Fintype.mem_piFinset.mp hp.1 ⟨i.val, h⟩
              · have : i = lastIdx := Fin.ext (by simp [lastIdx]; omega)
                rw [this]; exact hp.2
            · intro p1 _ p2 _ h
              ext i
              · have := congrFun h ⟨i.val, by omega⟩
                simpa [combine, i.isLt] using this
              · have := congrFun h lastIdx
                simpa [combine, lastIdx] using this
            · intro mult hmult
              refine ⟨(fun i : Fin k => mult ⟨i.val, by omega⟩, mult lastIdx), ?_, ?_⟩
              · rw [Finset.mem_product]
                exact ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hmult ⟨i.val, by omega⟩,
                       Fintype.mem_piFinset.mp hmult lastIdx⟩
              · ext i
                dsimp only [combine]
                split_ifs with h
                · rfl
                · have : i = lastIdx := Fin.ext (by simp [lastIdx]; omega); rw [this]
            · intro _ _; rfl
          rw [hbij, Finset.sum_product_right]
          -- Each inner sum `∑ mI ∈ MultsInit, (ZSet (combine mI mL)).card ≤ Nat.choose (m / 2) k`
          have hPcard : MultsInit.card = ∏ i : Fin k, 2 ^ (e ⟨i.val, by omega⟩ - 1) := by
            simp only [MultsInit, Fintype.card_piFinset, Nat.card_Ico]
            refine Finset.prod_congr rfl fun i _ => ?_
            have h1 := he1 ⟨i.val, by omega⟩
            have hpow : 2 ^ (e ⟨i.val, by omega⟩) = 2 * 2 ^ (e ⟨i.val, by omega⟩ - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]
              ring
            omega
          have hPpos : 0 < MultsInit.card := by
            rw [hPcard]
            exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => by positivity)
          have hinner : ∀ mL, ∑ mI ∈ MultsInit, (ZSet (combine mI mL)).card ≤ Nat.choose (m / 2) k := by
            intro mL
            apply Nat.le_of_mul_le_mul_left _ hPpos
            rw [Finset.mul_sum]
            calc ∑ mI ∈ MultsInit, MultsInit.card * (ZSet (combine mI mL)).card
                ≤ ∑ _mI ∈ MultsInit, Nat.choose (m / 2) k := by
                  refine Finset.sum_le_sum fun mI hmI => ?_
                  have hmI_ge : ∀ i : Fin k, 2 ^ (e ⟨i.val, by omega⟩ - 1) ≤ mI i := fun i =>
                    (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hmI i)).1
                  have hmI_pos : ∀ i : Fin k, 1 ≤ mI i := fun i =>
                    le_trans (Nat.one_le_pow _ _ (by norm_num)) (hmI_ge i)
                  have hprod_le : MultsInit.card ≤ ∏ i : Fin k, mI i := by
                    rw [hPcard]
                    exact Finset.prod_le_prod fun i _ => hmI_ge i
                  have hZeq : ZSet (combine mI mL) =
                      (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 (m / 2)).filter
                        fun z => ∑ i : Fin k, mI i * z i ≤ m / 2 := by
                    ext z
                    simp only [ZSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
                      combine, Fin.is_lt, ↓reduceDIte]
                  rw [hZeq]
                  exact le_trans (Nat.mul_le_mul_right _ hprod_le)
                    (weighted_stars_and_bars mI hmI_pos)
              _ = MultsInit.card * Nat.choose (m / 2) k := by rw [Finset.sum_const, smul_eq_mul]
          have hMultLast_card : MultLast.card ≤ 2 ^ (44 / r - 1) := by
            simp only [MultLast, Nat.card_Ico]
            have h1 := he1 lastIdx
            have hpow : 2 ^ (e lastIdx) = 2 * 2 ^ (e lastIdx - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]
              ring
            have hsub : 2 ^ (e lastIdx) - 2 ^ (e lastIdx - 1) = 2 ^ (e lastIdx - 1) := by omega
            rw [hsub]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          calc ∑ mL ∈ MultLast, ∑ mI ∈ MultsInit, (ZSet (combine mI mL)).card
              ≤ ∑ _mL ∈ MultLast, Nat.choose (m / 2) k := Finset.sum_le_sum fun mL _ => hinner mL
            _ = MultLast.card * Nat.choose (m / 2) k := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 2 ^ (44 / r - 1) * Nat.choose (m / 2) k := Nat.mul_le_mul_right _ hMultLast_card
      _ = Comps.card * (2 ^ (44 / r - 1) * Nat.choose (m / 2) k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Nat.choose 44 r * (2 ^ (44 / r - 1) * Nat.choose (m / 2) k) := by
          apply Nat.mul_le_mul_right
          have hsub : Comps ⊆ (Fintype.piFinset fun _ : Fin r => Finset.Icc 1 44).filter
              fun e => ∑ i : Fin r, e i ≤ 44 := by
            intro e he
            rw [Finset.mem_filter] at he ⊢
            exact ⟨he.1, he.2.1⟩
          exact le_trans (Finset.card_le_card hsub) (card_compositions_le_choose 44 r)
      _ = Nat.choose 44 r * 2 ^ (44 / r - 1) * Nat.choose (m / 2) k := by ring
  -- Combine with `errScale = 2^43 * (43!)^2`
  have hfac_dvd : Nat.factorial k ∣ Nat.factorial 43 :=
    Nat.factorial_dvd_factorial (by omega)
  have hscale_eq : errScale =
      2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial k) ^ 2 *
        (Nat.factorial k * (Nat.factorial k * 2 ^ k)) := by
    unfold errScale
    have hpow : 2 ^ (44 - r) * 2 ^ k = 2 ^ 43 := by
      rw [← pow_add]; congr 1; omega
    have hfac : (Nat.factorial 43 / Nat.factorial k) * Nat.factorial k = Nat.factorial 43 :=
      Nat.div_mul_cancel hfac_dvd
    calc 2 ^ 43 * (Nat.factorial 43) ^ 2
        = (2 ^ (44 - r) * 2 ^ k) * (((Nat.factorial 43 / Nat.factorial k) * Nat.factorial k) ^ 2) := by
          rw [hpow, hfac]
      _ = 2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial k) ^ 2 *
            (Nat.factorial k * (Nat.factorial k * 2 ^ k)) := by ring
  have hpow_m : Nat.choose (m / 2) k * (Nat.factorial k * 2 ^ k) ≤ m ^ k := by
    calc Nat.choose (m / 2) k * (Nat.factorial k * 2 ^ k)
        = (Nat.choose (m / 2) k * Nat.factorial k) * 2 ^ k := by ring
      _ ≤ (m / 2) ^ k * 2 ^ k :=
          Nat.mul_le_mul_right _ (choose_mul_factorial_le_pow (m / 2) k)
      _ = (m / 2 * 2) ^ k := (Nat.mul_pow _ _ _).symm
      _ ≤ m ^ k := Nat.pow_le_pow_left (Nat.div_mul_le_self m 2) _
  have hlow_bound : Nat.factorial k * Low_r.card ≤
      Nat.choose 44 r * 2 ^ (44 / r - 1) * Nat.choose (m / 2) k :=
    le_trans hcard_perm hcard_sigma
  calc errScale * Low_r.card
      = 2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial k) ^ 2 *
          (Nat.factorial k * 2 ^ k) * (Nat.factorial k * Low_r.card) := by rw [hscale_eq]; ring
    _ ≤ 2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial k) ^ 2 *
          (Nat.factorial k * 2 ^ k) * (Nat.choose 44 r * 2 ^ (44 / r - 1) * Nat.choose (m / 2) k) :=
        Nat.mul_le_mul_left _ hlow_bound
    _ = Nat.choose 44 r * 2 ^ (44 / r - 1) *
          (Nat.choose (m / 2) k * (Nat.factorial k * 2 ^ k)) *
          2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial k) ^ 2 := by ring
    _ ≤ Nat.choose 44 r * 2 ^ (44 / r - 1) * m ^ k *
          2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial k) ^ 2 := by gcongr

/-- Upper endpoint of the `t`-th interval: `mMax t = (103*(t+1)^2 + 9*(t+1) - 1) / 4`. -/
def mMax (t : ℕ) : ℕ := (103 * (t + 1) * (t + 1) + 9 * (t + 1) - 1) / 4

lemma tail_base_22 :
    2000 * (mMax 22 + 1) * E_scaled (mMax 22) ≤ 2 ^ (7 * 22 - 1) * Nat.choose (7 * 22) 22 * errScale := by
  unfold E_scaled errScale mMax
  simp_rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma choose_7t_step_ge_16 {t : ℕ} (ht : 9 ≤ t) :
    16 * Nat.choose (7 * t) t ≤ Nat.choose (7 * (t + 1)) (t + 1) := by
  have hadd1 : ∀ n k, (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
    intro n k
    have := Nat.add_one_mul_choose_eq n k
    linarith
  have hsym : ∀ n k, k ≤ n → Nat.choose n k = Nat.choose n (n - k) := fun n k h => (Nat.choose_symm h).symm
  have hstep_top : ∀ n k, k ≤ n →
      Nat.choose (n + 1) k * (n + 1 - k) = (n + 1) * Nat.choose n k := by
    intro n k hk
    have h1 := hadd1 n (n - k)
    rw [← hsym n k hk] at h1
    have hsub : n - k + 1 = n + 1 - k := by omega
    rw [hsub] at h1
    have h2 : Nat.choose (n + 1) (n + 1 - k) = Nat.choose (n + 1) k := by
      rw [Nat.choose_symm (by omega : k ≤ n + 1)]
    rw [h2] at h1
    exact h1.symm
  have h1 : Nat.choose (7 * t + 7) (t + 1) * (t + 1) = (7 * t + 7) * Nat.choose (7 * t + 6) t :=
    (hadd1 (7 * t + 6) t).symm
  have h2 : Nat.choose (7 * t + 6) t * (6 * t + 6) = (7 * t + 6) * Nat.choose (7 * t + 5) t := by
    simpa [show 7 * t + 5 + 1 - t = 6 * t + 6 by omega] using hstep_top (7 * t + 5) t (by omega)
  have h3 : Nat.choose (7 * t + 5) t * (6 * t + 5) = (7 * t + 5) * Nat.choose (7 * t + 4) t := by
    simpa [show 7 * t + 4 + 1 - t = 6 * t + 5 by omega] using hstep_top (7 * t + 4) t (by omega)
  have h4 : Nat.choose (7 * t + 4) t * (6 * t + 4) = (7 * t + 4) * Nat.choose (7 * t + 3) t := by
    simpa [show 7 * t + 3 + 1 - t = 6 * t + 4 by omega] using hstep_top (7 * t + 3) t (by omega)
  have h5 : Nat.choose (7 * t + 3) t * (6 * t + 3) = (7 * t + 3) * Nat.choose (7 * t + 2) t := by
    simpa [show 7 * t + 2 + 1 - t = 6 * t + 3 by omega] using hstep_top (7 * t + 2) t (by omega)
  have h6 : Nat.choose (7 * t + 2) t * (6 * t + 2) = (7 * t + 2) * Nat.choose (7 * t + 1) t := by
    simpa [show 7 * t + 1 + 1 - t = 6 * t + 2 by omega] using hstep_top (7 * t + 1) t (by omega)
  have h7 : Nat.choose (7 * t + 1) t * (6 * t + 1) = (7 * t + 1) * Nat.choose (7 * t) t := by
    simpa [show 7 * t + 1 - t = 6 * t + 1 by omega] using hstep_top (7 * t) t (by omega)
  let Dden := (t + 1) * (6 * t + 6) * (6 * t + 5) * (6 * t + 4) * (6 * t + 3) * (6 * t + 2) * (6 * t + 1)
  let Nnum := (7 * t + 7) * (7 * t + 6) * (7 * t + 5) * (7 * t + 4) * (7 * t + 3) * (7 * t + 2) * (7 * t + 1)
  have hid : Dden * Nat.choose (7 * t + 7) (t + 1) = Nnum * Nat.choose (7 * t) t := by
    dsimp only [Dden, Nnum]
    calc (t + 1) * (6 * t + 6) * (6 * t + 5) * (6 * t + 4) * (6 * t + 3) * (6 * t + 2) * (6 * t + 1) *
            Nat.choose (7 * t + 7) (t + 1)
        = (6 * t + 6) * (6 * t + 5) * (6 * t + 4) * (6 * t + 3) * (6 * t + 2) * (6 * t + 1) *
            (Nat.choose (7 * t + 7) (t + 1) * (t + 1)) := by ring
      _ = (7 * t + 7) * (6 * t + 5) * (6 * t + 4) * (6 * t + 3) * (6 * t + 2) * (6 * t + 1) *
            (Nat.choose (7 * t + 6) t * (6 * t + 6)) := by rw [h1]; ring
      _ = (7 * t + 7) * (7 * t + 6) * (6 * t + 4) * (6 * t + 3) * (6 * t + 2) * (6 * t + 1) *
            (Nat.choose (7 * t + 5) t * (6 * t + 5)) := by rw [h2]; ring
      _ = (7 * t + 7) * (7 * t + 6) * (7 * t + 5) * (6 * t + 3) * (6 * t + 2) * (6 * t + 1) *
            (Nat.choose (7 * t + 4) t * (6 * t + 4)) := by rw [h3]; ring
      _ = (7 * t + 7) * (7 * t + 6) * (7 * t + 5) * (7 * t + 4) * (6 * t + 2) * (6 * t + 1) *
            (Nat.choose (7 * t + 3) t * (6 * t + 3)) := by rw [h4]; ring
      _ = (7 * t + 7) * (7 * t + 6) * (7 * t + 5) * (7 * t + 4) * (7 * t + 3) * (6 * t + 1) *
            (Nat.choose (7 * t + 2) t * (6 * t + 2)) := by rw [h5]; ring
      _ = (7 * t + 7) * (7 * t + 6) * (7 * t + 5) * (7 * t + 4) * (7 * t + 3) * (7 * t + 2) *
            (Nat.choose (7 * t + 1) t * (6 * t + 1)) := by rw [h6]; ring
      _ = (7 * t + 7) * (7 * t + 6) * (7 * t + 5) * (7 * t + 4) * (7 * t + 3) * (7 * t + 2) * (7 * t + 1) *
            Nat.choose (7 * t) t := by rw [h7]; ring
  -- `16 * Dden ≤ Nnum` for `t ≥ 9`: 6 elementary linear inequalities!
  have hpoly : 16 * Dden ≤ Nnum := by
    dsimp only [Dden, Nnum]
    have ha : 7 * (6 * t + 5) ≤ 6 * (7 * t + 6) := by omega
    have hb : 7 * (6 * t + 4) ≤ 6 * (7 * t + 5) := by omega
    have hc : 7 * (6 * t + 3) ≤ 6 * (7 * t + 4) := by omega
    have hd : 7 * (6 * t + 2) ≤ 6 * (7 * t + 3) := by omega
    have he : 7 * (6 * t + 1) ≤ 6 * (7 * t + 2) := by omega
    have hf : 16 * 7776 * (6 * t + 6) ≤ 7 * 16807 * (7 * t + 1) := by omega
    have h6 : 7776 * (16 * ((6 * t + 6) * (6 * t + 5) * (6 * t + 4) *
          (6 * t + 3) * (6 * t + 2) * (6 * t + 1))) ≤
        7776 * (7 * ((7 * t + 6) * (7 * t + 5) * (7 * t + 4) *
          (7 * t + 3) * (7 * t + 2) * (7 * t + 1))) := by
      have hprod : (16 * 7776 * (6 * t + 6)) * (7 * (6 * t + 5)) * (7 * (6 * t + 4)) *
            (7 * (6 * t + 3)) * (7 * (6 * t + 2)) * (7 * (6 * t + 1)) ≤
          (7 * 16807 * (7 * t + 1)) * (6 * (7 * t + 6)) * (6 * (7 * t + 5)) *
            (6 * (7 * t + 4)) * (6 * (7 * t + 3)) * (6 * (7 * t + 2)) := by
        gcongr
      -- Cancel `16807 = 7^5` on both sides
      have hL : (16 * 7776 * (6 * t + 6)) * (7 * (6 * t + 5)) * (7 * (6 * t + 4)) *
            (7 * (6 * t + 3)) * (7 * (6 * t + 2)) * (7 * (6 * t + 1)) =
          16807 * (7776 * (16 * ((6 * t + 6) * (6 * t + 5) * (6 * t + 4) *
            (6 * t + 3) * (6 * t + 2) * (6 * t + 1)))) := by ring
      have hR : (7 * 16807 * (7 * t + 1)) * (6 * (7 * t + 6)) * (6 * (7 * t + 5)) *
            (6 * (7 * t + 4)) * (6 * (7 * t + 3)) * (6 * (7 * t + 2)) =
          16807 * (7776 * (7 * ((7 * t + 6) * (7 * t + 5) * (7 * t + 4) *
            (7 * t + 3) * (7 * t + 2) * (7 * t + 1)))) := by ring
      rw [hL, hR] at hprod
      exact Nat.le_of_mul_le_mul_left hprod (by norm_num)
    have h6' := Nat.le_of_mul_le_mul_left h6 (by norm_num)
    have h7t : 7 * t + 7 = 7 * (t + 1) := by ring
    calc 16 * ((t + 1) * (6 * t + 6) * (6 * t + 5) * (6 * t + 4) *
            (6 * t + 3) * (6 * t + 2) * (6 * t + 1))
        = (t + 1) * (16 * ((6 * t + 6) * (6 * t + 5) * (6 * t + 4) *
            (6 * t + 3) * (6 * t + 2) * (6 * t + 1))) := by ring
      _ ≤ (t + 1) * (7 * ((7 * t + 6) * (7 * t + 5) * (7 * t + 4) *
            (7 * t + 3) * (7 * t + 2) * (7 * t + 1))) := Nat.mul_le_mul_left _ h6'
      _ = (7 * t + 7) * (7 * t + 6) * (7 * t + 5) * (7 * t + 4) *
            (7 * t + 3) * (7 * t + 2) * (7 * t + 1) := by rw [h7t]; ring
  have hDpos : 0 < Dden := by dsimp only [Dden]; positivity
  have hmul : Dden * (16 * Nat.choose (7 * t) t) ≤ Dden * Nat.choose (7 * (t + 1)) (t + 1) := by
    have h7 : 7 * (t + 1) = 7 * t + 7 := by ring
    rw [h7, hid]
    calc Dden * (16 * Nat.choose (7 * t) t)
        = (16 * Dden) * Nat.choose (7 * t) t := by ring
      _ ≤ Nnum * Nat.choose (7 * t) t := Nat.mul_le_mul_right _ hpoly
  exact Nat.le_of_mul_le_mul_left hmul hDpos

lemma E_scaled_mono {a b : ℕ} (hab : a ≤ b) : E_scaled a ≤ E_scaled b := by
  unfold E_scaled
  refine Finset.sum_le_sum fun r _ => ?_
  gcongr

lemma mMax_ratio_succ {t : ℕ} (ht : 22 ≤ t) :
    100 * (mMax (t + 1) + 1) ≤ 109 * (mMax t + 1) ∧ 100 * mMax (t + 1) ≤ 109 * mMax t := by
  have hdef1 : mMax t = (103 * t * t + 215 * t + 111) / 4 := by
    unfold mMax; congr 1; ring_nf; omega
  have hdef2 : mMax (t + 1) = (103 * t * t + 421 * t + 429) / 4 := by
    unfold mMax; congr 1; ring_nf; omega
  rw [hdef1, hdef2]
  have hq : 100 * (103 * t * t + 421 * t + 429) + 400 ≤
      109 * (103 * t * t + 215 * t + 111) := by nlinarith
  constructor <;> omega

lemma tail_induct {t : ℕ} (ht : 22 ≤ t) :
    2000 * (mMax t + 1) * E_scaled (mMax t) ≤ 2 ^ (7 * t - 1) * Nat.choose (7 * t) t * errScale := by
  induction t, ht using Nat.le_induction with
  | base => exact tail_base_22
  | succ t ht ih =>
    have hratio_m := (mMax_ratio_succ ht).1
    have hratio_m0 := (mMax_ratio_succ ht).2
    have hE : 100 ^ 43 * E_scaled (mMax (t + 1)) ≤ 109 ^ 43 * E_scaled (mMax t) := by
      unfold E_scaled
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrle : r - 1 ≤ 43 := by have := (Finset.mem_Icc.mp hr).2; omega
      have hpow : 100 ^ 43 * (mMax (t + 1)) ^ (r - 1) ≤ 109 ^ 43 * (mMax t) ^ (r - 1) := by
        have h1 : (100 * mMax (t + 1)) ^ (r - 1) ≤ (109 * mMax t) ^ (r - 1) :=
          Nat.pow_le_pow_left hratio_m0 _
        rw [Nat.mul_pow, Nat.mul_pow] at h1
        have h2 : 100 ^ (43 - (r - 1)) ≤ 109 ^ (43 - (r - 1)) :=
          Nat.pow_le_pow_left (by norm_num) _
        have h3 := Nat.mul_le_mul h2 h1
        have hp1 : 100 ^ (43 - (r - 1)) * 100 ^ (r - 1) = 100 ^ 43 := by
          rw [← pow_add]; congr 1; omega
        have hp2 : 109 ^ (43 - (r - 1)) * 109 ^ (r - 1) = 109 ^ 43 := by
          rw [← pow_add]; congr 1; omega
        calc 100 ^ 43 * mMax (t + 1) ^ (r - 1)
            = 100 ^ (43 - (r - 1)) * (100 ^ (r - 1) * mMax (t + 1) ^ (r - 1)) := by
              rw [← mul_assoc, hp1]
          _ ≤ 109 ^ (43 - (r - 1)) * (109 ^ (r - 1) * mMax t ^ (r - 1)) := h3
          _ = 109 ^ 43 * mMax t ^ (r - 1) := by rw [← mul_assoc, hp2]
      calc 100 ^ 43 * (Nat.choose 44 r * 2 ^ (44 / r - 1) * mMax (t + 1) ^ (r - 1) *
            2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)) ^ 2)
          = Nat.choose 44 r * 2 ^ (44 / r - 1) * (100 ^ 43 * mMax (t + 1) ^ (r - 1)) *
            2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)) ^ 2 := by ring
        _ ≤ Nat.choose 44 r * 2 ^ (44 / r - 1) * (109 ^ 43 * mMax t ^ (r - 1)) *
            2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)) ^ 2 := by gcongr
        _ = 109 ^ 43 * (Nat.choose 44 r * 2 ^ (44 / r - 1) * mMax t ^ (r - 1) *
            2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)) ^ 2) := by ring
    have h44 : 109 ^ 44 ≤ 2048 * 100 ^ 44 := by decide +kernel
    have hch := choose_7t_step_ge_16 (by omega : 9 ≤ t)
    have hpow2 : 2 ^ (7 * (t + 1) - 1) = 128 * 2 ^ (7 * t - 1) := by
      have : 7 * (t + 1) - 1 = (7 * t - 1) + 7 := by omega
      rw [this, pow_add]; ring
    have hstep : 100 ^ 44 * (2000 * (mMax (t + 1) + 1) * E_scaled (mMax (t + 1))) ≤
        100 ^ 44 * (2 ^ (7 * (t + 1) - 1) * Nat.choose (7 * (t + 1)) (t + 1) * errScale) := by
      calc 100 ^ 44 * (2000 * (mMax (t + 1) + 1) * E_scaled (mMax (t + 1)))
          = 2000 * (100 * (mMax (t + 1) + 1)) * (100 ^ 43 * E_scaled (mMax (t + 1))) := by ring
        _ ≤ 2000 * (109 * (mMax t + 1)) * (109 ^ 43 * E_scaled (mMax t)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hratio_m) hE
        _ = 109 ^ 44 * (2000 * (mMax t + 1) * E_scaled (mMax t)) := by ring
        _ ≤ (2048 * 100 ^ 44) * (2 ^ (7 * t - 1) * Nat.choose (7 * t) t * errScale) :=
            Nat.mul_le_mul h44 ih
        _ = 100 ^ 44 * (128 * 2 ^ (7 * t - 1) * (16 * Nat.choose (7 * t) t) * errScale) := by ring
        _ ≤ 100 ^ 44 * (128 * 2 ^ (7 * t - 1) * Nat.choose (7 * (t + 1)) (t + 1) * errScale) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch))
        _ = 100 ^ 44 * (2 ^ (7 * (t + 1) - 1) * Nat.choose (7 * (t + 1)) (t + 1) * errScale) := by
            rw [hpow2]
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

lemma quad_induct {t : ℕ} (ht : 22 ≤ t) :
    150 * mMax t * mMax t * (mMax t + 1) ≤ 2 ^ (7 * t - 1) * Nat.choose (7 * t) t := by
  induction t, ht using Nat.le_induction with
  | base =>
    unfold mMax
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  | succ t ht ih =>
    have hratio_m := (mMax_ratio_succ ht).1
    have hratio_m0 := (mMax_ratio_succ ht).2
    have hch := choose_7t_step_ge_16 (by omega : 9 ≤ t)
    have hpow2 : 2 ^ (7 * (t + 1) - 1) = 128 * 2 ^ (7 * t - 1) := by
      have : 7 * (t + 1) - 1 = (7 * t - 1) + 7 := by omega
      rw [this, pow_add]; ring
    have h3 : 109 ^ 3 ≤ 2048 * 100 ^ 3 := by decide
    have hstep : 100 ^ 3 * (150 * mMax (t + 1) * mMax (t + 1) * (mMax (t + 1) + 1)) ≤
        100 ^ 3 * (2 ^ (7 * (t + 1) - 1) * Nat.choose (7 * (t + 1)) (t + 1)) := by
      calc 100 ^ 3 * (150 * mMax (t + 1) * mMax (t + 1) * (mMax (t + 1) + 1))
          = 150 * (100 * mMax (t + 1)) * (100 * mMax (t + 1)) * (100 * (mMax (t + 1) + 1)) := by ring
        _ ≤ 150 * (109 * mMax t) * (109 * mMax t) * (109 * (mMax t + 1)) := by gcongr
        _ = 109 ^ 3 * (150 * mMax t * mMax t * (mMax t + 1)) := by ring
        _ ≤ (2048 * 100 ^ 3) * (2 ^ (7 * t - 1) * Nat.choose (7 * t) t) := Nat.mul_le_mul h3 ih
        _ = 100 ^ 3 * (128 * 2 ^ (7 * t - 1) * (16 * Nat.choose (7 * t) t)) := by ring
        _ ≤ 100 ^ 3 * (128 * 2 ^ (7 * t - 1) * Nat.choose (7 * (t + 1)) (t + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hch)
        _ = 100 ^ 3 * (2 ^ (7 * (t + 1) - 1) * Nat.choose (7 * (t + 1)) (t + 1)) := by rw [hpow2]
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

/-- **Lemma 4 (Main):** For every `m ≥ 12513`, `43 * D m ≤ 44 * D (m - 1)` and `150 * m * m ≤ D m`. -/
lemma lemma4_main {m : ℕ} (hm : 12513 ≤ m) :
    43 * D m ≤ 44 * D (m - 1) ∧ 150 * m * m ≤ D m := by
  have hex : ∃ t, 22 ≤ t ∧ 103 * t * t + 9 * t ≤ 4 * m ∧ m ≤ mMax t := by
    have hex_ub : ∃ t, m ≤ mMax t := ⟨m, by unfold mMax; omega⟩
    let t := Nat.find hex_ub
    have ht_le : m ≤ mMax t := Nat.find_spec hex_ub
    have ht_ge22 : 22 ≤ t := by
      by_contra hlt
      have ht_le21 : t ≤ 21 := by omega
      have hmax21 : mMax t ≤ mMax 21 := by
        unfold mMax
        have hle : 103 * (t + 1) * (t + 1) + 9 * (t + 1) ≤ 103 * (21 + 1) * (21 + 1) + 9 * (21 + 1) := by
          nlinarith
        exact Nat.div_le_div_right (by omega)
      have hval21 : mMax 21 = 12512 := by decide
      omega
    have ht_prev : ¬ (m ≤ mMax (t - 1)) := Nat.find_min hex_ub (by omega)
    have hlow : 103 * t * t + 9 * t ≤ 4 * m := by
      have hprev_lt : mMax (t - 1) < m := not_le.mp ht_prev
      have ht1 : (t - 1) + 1 = t := by omega
      unfold mMax at hprev_lt
      rw [ht1] at hprev_lt
      omega
    exact ⟨t, ht_ge22, hlow, ht_le⟩
  rcases hex with ⟨t, ht22, hlow, hhigh⟩
  have hD_lb : 2 ^ (7 * t - 1) * Nat.choose (7 * t) t ≤ (m + 1) * D m :=
    two_block_le_mul_D (by omega) hlow
  have htail := tail_induct ht22
  have hE_le : 2000 * E_scaled m ≤ D m * errScale := by
    have h1 : (m + 1) * (2000 * E_scaled m) ≤ (m + 1) * (D m * errScale) := by
      calc (m + 1) * (2000 * E_scaled m)
          = 2000 * (m + 1) * E_scaled m := by ring
        _ ≤ 2000 * (mMax t + 1) * E_scaled (mMax t) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hhigh 1))
              (E_scaled_mono hhigh)
        _ ≤ 2 ^ (7 * t - 1) * Nat.choose (7 * t) t * errScale := htail
        _ ≤ ((m + 1) * D m) * errScale := Nat.mul_le_mul_right _ hD_lb
        _ = (m + 1) * (D m * errScale) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hpart1 : 43 * D m ≤ 44 * D (m - 1) := by
    have hsplit_D := D_eq_D_pred_add_oddsNoOne (by omega : 1 ≤ m)
    have hsplit_no1 : (oddsNoOne m).card =
        ((oddsNoOne m).filter fun p => 45 ≤ partWeight p).card +
        ((oddsNoOne m).filter fun p => partWeight p ≤ 44).card := by
      have := (Finset.card_filter_add_card_filter_not (s := oddsNoOne m)
        (fun p => 45 ≤ partWeight p)).symm
      rw [this]
      congr 2
      ext p; simp; omega
    have hhi := power_of_two_injection m 45
    have hlo := card_oddsNoOne_le_weight_44 m (by omega)
    have hlo' : 2000 * ((oddsNoOne m).filter fun p => partWeight p ≤ 44).card ≤ D m := by
      have hpos : 0 < errScale := by unfold errScale; positivity
      have hmul : errScale * (2000 * ((oddsNoOne m).filter fun p => partWeight p ≤ 44).card) ≤
          errScale * D m := by
        calc errScale * (2000 * ((oddsNoOne m).filter fun p => partWeight p ≤ 44).card)
            = 2000 * (errScale * ((oddsNoOne m).filter fun p => partWeight p ≤ 44).card) := by ring
          _ ≤ 2000 * E_scaled m := Nat.mul_le_mul_left _ hlo
          _ ≤ D m * errScale := hE_le
          _ = errScale * D m := mul_comm _ _
      exact Nat.le_of_mul_le_mul_left hmul hpos
    omega
  have hpart2 : 150 * m * m ≤ D m := by
    have hq := quad_induct ht22
    have h1 : (m + 1) * (150 * m * m) ≤ (m + 1) * D m := by
      calc (m + 1) * (150 * m * m)
          = 150 * m * m * (m + 1) := by ring
        _ ≤ 150 * mMax t * mMax t * (mMax t + 1) := by gcongr
        _ ≤ 2 ^ (7 * t - 1) * Nat.choose (7 * t) t := hq
        _ ≤ (m + 1) * D m := hD_lb
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  exact ⟨hpart1, hpart2⟩

/-- Iterating `43 * D m ≤ 44 * D (m - 1)` `k` times. -/
lemma D_iter_bound {a k : ℕ} (ha : 12513 ≤ a + 1) :
    43 ^ k * D (a + k) ≤ 44 ^ k * D a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (lemma4_main (by omega : 12513 ≤ a + k + 1)).1
    have hsub : a + k + 1 - 1 = a + k := by omega
    rw [hsub] at hstep
    calc 43 ^ (k + 1) * D (a + (k + 1))
        = 43 ^ k * (43 * D (a + k + 1)) := by rw [pow_succ, ← Nat.add_assoc]; ring
      _ ≤ 43 ^ k * (44 * D (a + k)) := Nat.mul_le_mul_left _ hstep
      _ = 44 * (43 ^ k * D (a + k)) := by ring
      _ ≤ 44 * (44 ^ k * D a) := Nat.mul_le_mul_left _ ih
      _ = 44 ^ (k + 1) * D a := by rw [pow_succ]; ring

/-- **Main Tail Theorem:** For every `n ≥ 12600`, `distinctCount 3 n ≤ oddCount 3 n`. -/
theorem oddCount_three_ge_distinctCount_three_of_ge_12600 {n : ℕ} (hn : 12600 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  have h1 := oddCount_ge_one_add_D (by omega : 3 ≤ n)
  have h2 := distinctCount_le_one_add_p3_add_RS (by omega : 40 ≤ n)
  have h3 := lemma3_main (by omega : 110 ≤ n)
  have hp3 := p3_le_sq n
  have hiter := D_iter_bound (a := n - 50) (k := 92) (by omega)
  have hadd : n - 50 + 92 = n + 42 := by omega
  rw [hadd] at hiter
  have hmargin : (38 * 1024 * 150 + 1024 * 887) * 44 ^ 92 ≤ 430 * 887 * 150 * 43 ^ 92 := by
    decide +kernel
  have hD_sq : 150 * n * n ≤ D (n + 42) :=
    le_trans (lemma4_main (by omega : 12513 ≤ n)).2 (D_mono (by omega))
  have hcore : R_S n + p3 n ≤ D (n - 2) := by
    have hpos : 0 < 1024 * 887 * 150 * 44 ^ 92 := by positivity
    have hmul : (1024 * 887 * 150 * 44 ^ 92) * (R_S n + p3 n) ≤
        (1024 * 887 * 150 * 44 ^ 92) * D (n - 2) := by
      have hA : (1024 * 887 * 150 * 44 ^ 92) * R_S n +
          (430 * 887 * 150 * 43 ^ 92) * D (n + 42) ≤
          (1024 * 887 * 150 * 44 ^ 92) * D (n - 2) +
          (38 * 1024 * 150 * 44 ^ 92) * D (n + 42) := by
        calc (1024 * 887 * 150 * 44 ^ 92) * R_S n + (430 * 887 * 150 * 43 ^ 92) * D (n + 42)
            = 150 * 44 ^ 92 * (1024 * 887 * R_S n) + 430 * 887 * 150 * (43 ^ 92 * D (n + 42)) := by ring_nf
          _ ≤ 150 * 44 ^ 92 * (1024 * 887 * R_S n) + 430 * 887 * 150 * (44 ^ 92 * D (n - 50)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hiter) _
          _ = 150 * 44 ^ 92 * (1024 * 887 * R_S n + 430 * 887 * D (n - 50)) := by ring_nf
          _ ≤ 150 * 44 ^ 92 * (1024 * 887 * D (n - 2) + 38 * 1024 * D (n + 42)) :=
              Nat.mul_le_mul_left _ h3
          _ = (1024 * 887 * 150 * 44 ^ 92) * D (n - 2) + (38 * 1024 * 150 * 44 ^ 92) * D (n + 42) := by ring_nf
      have hB : (1024 * 887 * 150 * 44 ^ 92) * p3 n ≤ (1024 * 887 * 44 ^ 92) * D (n + 42) := by
        calc (1024 * 887 * 150 * 44 ^ 92) * p3 n
            ≤ (1024 * 887 * 150 * 44 ^ 92) * (n * n) := Nat.mul_le_mul_left _ hp3
          _ = (1024 * 887 * 44 ^ 92) * (150 * n * n) := by ring_nf
          _ ≤ (1024 * 887 * 44 ^ 92) * D (n + 42) := Nat.mul_le_mul_left _ hD_sq
      have hC : (38 * 1024 * 150 * 44 ^ 92) * D (n + 42) + (1024 * 887 * 44 ^ 92) * D (n + 42) ≤
          (430 * 887 * 150 * 43 ^ 92) * D (n + 42) := by
        calc (38 * 1024 * 150 * 44 ^ 92) * D (n + 42) + (1024 * 887 * 44 ^ 92) * D (n + 42)
            = ((38 * 1024 * 150 + 1024 * 887) * 44 ^ 92) * D (n + 42) := by
              rw [← add_mul, ← add_mul]
          _ ≤ (430 * 887 * 150 * 43 ^ 92) * D (n + 42) := Nat.mul_le_mul_right _ hmargin
      linarith
    exact Nat.le_of_mul_le_mul_left hmul hpos
  omega

/-- Corollary for `n ≥ 100000` (backwards-compatible name). -/
theorem oddCount_three_ge_distinctCount_three_of_ge_100000 {n : ℕ} (hn : 100000 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n :=
  oddCount_three_ge_distinctCount_three_of_ge_12600 (by omega)

end Arxiv2408_13346
