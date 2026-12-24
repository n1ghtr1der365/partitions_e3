module

public import PartitionsE3.Lemma1
public import PartitionsE3.Lemma2
public import PartitionsE3.Lemma3
public import Mathlib.Data.Nat.Log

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

/-- Elementary binomial lower bound: if `5 * t^2 + t ≤ 2 * m`, then `C(3t, t) ≤ (m + 1) * D m`. -/
lemma choose_3t_le_mul_D {m t : ℕ} (hmt : 5 * t * t + t ≤ 2 * m) :
    Nat.choose (3 * t) t ≤ (m + 1) * D m := by
  let U : Finset (Finset ℕ) := (Finset.Icc 1 (3 * t)).powersetCard t
  have hUcard : U.card = Nat.choose (3 * t) t := by
    simp [U, Finset.card_powersetCard, Nat.card_Icc]
  have hsum_le : ∀ A ∈ U, A.sum id ≤ m := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    let Top : Finset ℕ := Finset.Icc (2 * t + 1) (3 * t)
    have hTop_card : Top.card = t := by simp [Top, Nat.card_Icc]; omega
    have hTop_sum : 2 * Top.sum id = 5 * t * t + t := by
      have h1 : ∀ k, 2 * ∑ x ∈ Finset.range k, x = k * (k - 1) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          cases k with
          | zero => simp
          | succ k => simp only [Nat.add_sub_cancel] at ih ⊢; linarith
      have hIcc : Top = Finset.range (3 * t + 1) \ Finset.range (2 * t + 1) := by
        ext x; simp [Top, Finset.mem_sdiff, Finset.mem_range]; omega
      have hsub : Finset.range (2 * t + 1) ⊆ Finset.range (3 * t + 1) :=
        Finset.range_mono (by omega)
      have hsd : ∑ x ∈ Finset.range (3 * t + 1) \ Finset.range (2 * t + 1), x +
          ∑ x ∈ Finset.range (2 * t + 1), x = ∑ x ∈ Finset.range (3 * t + 1), x :=
        Finset.sum_sdiff hsub
      change 2 * ∑ x ∈ Top, x = 5 * t * t + t
      rw [hIcc]
      have h3 := h1 (3 * t + 1)
      have h2 := h1 (2 * t + 1)
      simp only [Nat.add_sub_cancel] at h3 h2
      nlinarith
    have hA_le_Top : A.sum id ≤ Top.sum id := by
      have hsplitA : A.sum id = (A \ Top).sum id + (A ∩ Top).sum id := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A Top), Finset.sdiff_union_inter]
      have hsplitT : Top.sum id = (Top \ A).sum id + (Top ∩ A).sum id := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Top A), Finset.sdiff_union_inter]
      rw [hsplitA, hsplitT, Finset.inter_comm Top A]
      have hcard_eq : (A \ Top).card = (Top \ A).card := by
        have h1 := Finset.card_inter_add_card_sdiff A Top
        have h2 := Finset.card_inter_add_card_sdiff Top A
        rw [Finset.inter_comm Top A] at h2
        omega
      have hle1 : (A \ Top).sum id ≤ (A \ Top).card * (2 * t) := by
        calc (A \ Top).sum id ≤ ∑ _x ∈ A \ Top, 2 * t := Finset.sum_le_sum fun x hx => by
              rw [Finset.mem_sdiff] at hx
              have hxI := Finset.mem_Icc.mp (hA.1 hx.1)
              have hxT := hx.2
              simp only [Top, Finset.mem_Icc, not_and, not_le] at hxT
              change x ≤ 2 * t; omega
          _ = (A \ Top).card * (2 * t) := by rw [Finset.sum_const, smul_eq_mul]
      have hge2 : (Top \ A).card * (2 * t) ≤ (Top \ A).sum id := by
        calc (Top \ A).card * (2 * t) = ∑ _x ∈ Top \ A, 2 * t := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (Top \ A).sum id := Finset.sum_le_sum fun x hx => by
              have hxT := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
              change 2 * t ≤ x; omega
      rw [hcard_eq] at hle1
      omega
    omega
  have hinj : U.card ≤ ((Finset.range (m + 1)).sigma Nat.Partition.distincts).card := by
    refine Finset.card_le_card_of_injOn
      (fun A : Finset ℕ =>
        let s := A.val.filter (0 < ·)
        (⟨s.sum, {
          parts := s
          parts_pos := fun {x} hx => (Multiset.mem_filter.mp hx).2
          parts_sum := rfl
        }⟩ : (k : ℕ) × Nat.Partition k))
      ?_ ?_
    · intro A hA
      rw [Finset.mem_coe] at hA ⊢
      have hposA : ∀ x ∈ A.val, 0 < x := fun x hx =>
        (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hA).1 (Finset.mem_val.mp hx))).1
      have hfilt : A.val.filter (0 < ·) = A.val := Multiset.filter_eq_self.mpr hposA
      have hsumA : A.val.sum = A.sum id := by
        change A.val.sum = (A.val.map id).sum; rw [Multiset.map_id]
      rw [Finset.mem_sigma, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [hfilt, hsumA]
        exact Nat.lt_succ_of_le (hsum_le A hA)
      · simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact A.nodup.filter _
    · intro A hA B hB heq
      rw [Finset.mem_coe] at hA hB
      have hposA : ∀ x ∈ A.val, 0 < x := fun x hx =>
        (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hA).1 (Finset.mem_val.mp hx))).1
      have hposB : ∀ x ∈ B.val, 0 < x := fun x hx =>
        (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hB).1 (Finset.mem_val.mp hx))).1
      have hfiltA : A.val.filter (0 < ·) = A.val := Multiset.filter_eq_self.mpr hposA
      have hfiltB : B.val.filter (0 < ·) = B.val := Multiset.filter_eq_self.mpr hposB
      have hfst : (A.val.filter (0 < ·)).sum = (B.val.filter (0 < ·)).sum := congrArg Sigma.fst heq
      have hsnd_parts : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {p₁ : Nat.Partition m₁} {p₂ : Nat.Partition m₂},
          HEq p₁ p₂ → p₁.parts = p₂.parts := by
        rintro k _ rfl p₁ p₂ h; exact congrArg Nat.Partition.parts (eq_of_heq h)
      have hparts : A.val.filter (0 < ·) = B.val.filter (0 < ·) :=
        hsnd_parts hfst (Sigma.mk.inj heq).2
      rw [hfiltA, hfiltB] at hparts
      exact Finset.val_injective hparts
  rw [Finset.card_sigma] at hinj
  calc Nat.choose (3 * t) t = U.card := hUcard.symm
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

/-- Scaled error polynomial `E_scaled m = 2^43 * 43! * E(m)`. -/
def E_scaled (m : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 1 44,
    Nat.choose 44 r * 2 ^ (44 - r) * m ^ (r - 1) * 2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1))

def errScale : ℕ := 2 ^ 43 * Nat.factorial 43

/-- Stars-and-bars: number of `e : Fin r → ℕ` with `∀ i, 1 ≤ e i` and `∑ i, e i ≤ 44` is `≤ C(44, r)`. -/
lemma card_compositions_le_choose (r : ℕ) :
    ((Fintype.piFinset fun _ : Fin r => Finset.Icc 1 44).filter
      fun e => ∑ i : Fin r, e i ≤ 44).card ≤ Nat.choose 44 r := by
  have hIcc : (Finset.Icc 1 44).card = 44 := by decide
  rw [← hIcc, ← Finset.card_powersetCard]
  -- Map `e` to the `r`-element subset of prefix sums `{∑_{j ≤ i} e j | i : Fin r} ⊆ Icc 1 44`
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
    have hesum : ∑ i : Fin r, e i ≤ 44 := (Finset.mem_filter.mp he).2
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
    -- Two strictly monotone functions `Fin r → ℕ` with the same image are equal!
    have hpref_eq : pref e1 = pref e2 := by
      have hs1 := hstrict e1 h1
      have hs2 := hstrict e2 h2
      -- Prove by strong induction on `i : ℕ`
      ext i
      induction hi : i.val using Nat.strong_induction_on generalizing i with
      | h k ih =>
        have hlt1 : ∀ a b : Fin r, a < b → pref e1 a < pref e1 b := fun a b h => hs1 h
        have hlt2 : ∀ a b : Fin r, a < b → pref e2 a < pref e2 b := fun a b h => hs2 h
        -- Both `pref e1 i` and `pref e2 i` are the minimum of `(image) \ {pref j | j < i}`!
        have hm1 : pref e1 i ∈ Finset.univ.image (pref e2) := by
          rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨j2, _, hj2⟩ := Finset.mem_image.mp hm1
        have hm2 : pref e2 i ∈ Finset.univ.image (pref e1) := by
          rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨j1, _, hj1⟩ := Finset.mem_image.mp hm2
        -- Show `i ≤ j2` and `i ≤ j1`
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
    -- Recover `e1 = e2` from `pref e1 = pref e2`!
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
  let Low := (oddsNoOne m).filter fun p => partWeight p ≤ 44
  -- Partition `Low` by `r = p.parts.toFinset.card ∈ Icc 1 44`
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
  let Low_r := Low.filter fun p => p.parts.toFinset.card = r
  -- For each `p ∈ Low_r`, map `p` to `(e, mult, Y_init)` where:
  -- - `Y_init` is the `(r - 1)`-element set of the first `r - 1` sorted elements of `p.parts.toFinset`
  -- - `e : Fin r → ℕ` has `e i = log₂(count(y_i)) + 1`
  -- - `mult : Fin r → ℕ` has `mult i = count(y_i) ∈ Ico (2^(e i - 1)) (2^(e i))`
  let Comps := (Fintype.piFinset fun _ : Fin r => Finset.Icc 1 44).filter fun e => ∑ i : Fin r, e i ≤ 44
  let Mults (e : Fin r → ℕ) : Finset (Fin r → ℕ) :=
    Fintype.piFinset fun i : Fin r => Finset.Ico (2 ^ (e i - 1)) (2 ^ (e i))
  let OddSets := ((Finset.Icc 3 m).filter Odd).powersetCard (r - 1)
  have hcard_Low_r : Low_r.card ≤ (Comps.sigma Mults).card * OddSets.card := by
    rw [← Finset.card_product]
    let toTuple : Nat.Partition m → ((e : Fin r → ℕ) × (Fin r → ℕ)) × Finset ℕ := fun p =>
      let l := p.parts.toFinset.sort (· ≤ ·)
      let y : Fin r → ℕ := fun i => l.getD i.val 0
      let e : Fin r → ℕ := fun i => Nat.log 2 (p.parts.count (y i)) + 1
      let mult : Fin r → ℕ := fun i => p.parts.count (y i)
      let Yinit : Finset ℕ := (l.take (r - 1)).toFinset
      (⟨e, mult⟩, Yinit)
    refine Finset.card_le_card_of_injOn toTuple ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      have hpL := (Finset.mem_filter.mp hp).1
      have hcard_r : p.parts.toFinset.card = r := (Finset.mem_filter.mp hp).2
      have hp_no1 := (Finset.mem_filter.mp hpL).1
      have hp_hw : partWeight p ≤ 44 := (Finset.mem_filter.mp hpL).2
      have hp_odds := (Finset.mem_filter.mp hp_no1).1
      have h1_not : 1 ∉ p.parts := (Finset.mem_filter.mp hp_no1).2
      set l := p.parts.toFinset.sort (· ≤ ·)
      have hlen : l.length = r := by simp [l, hcard_r]
      have hnod_l : l.Nodup := Finset.sort_nodup p.parts.toFinset (· ≤ ·)
      have hmem_l : ∀ x, x ∈ l ↔ x ∈ p.parts.toFinset := fun x => Finset.mem_sort (· ≤ ·)
      have hsum_e : ∑ i : Fin r, (Nat.log 2 (p.parts.count (l.getD i.val 0)) + 1) = partWeight p := by
        unfold partWeight
        have heq_f : p.parts.toFinset = Finset.univ.image (fun i : Fin r => l.getD i.val 0) := by
          ext x
          rw [← hmem_l x, Finset.mem_image]
          constructor
          · intro hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            exact ⟨⟨idx, hlen ▸ hidx⟩, Finset.mem_univ _, by simp [List.getD_eq_getElem?_getD, hidx]⟩
          · rintro ⟨i, _, rfl⟩
            have hi : i.val < l.length := hlen.symm ▸ i.isLt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            exact List.getElem_mem hi
        have hinj_y : Function.Injective (fun i : Fin r => l.getD i.val 0) := by
          intro i j hij
          have hi : i.val < l.length := hlen.symm ▸ i.isLt
          have hj : j.val < l.length := hlen.symm ▸ j.isLt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem hj, Option.getD_some] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnod_l).mp hij)
        rw [heq_f, Finset.sum_image (fun a _ b _ h => hinj_y h)]
      simp only [toTuple, Finset.mem_product, Finset.mem_sigma]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · -- `e ∈ Comps`
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hsum_e.trans_le hp_hw⟩
        calc Nat.log 2 (p.parts.count (l.getD i.val 0)) + 1
            ≤ ∑ j : Fin r, (Nat.log 2 (p.parts.count (l.getD j.val 0)) + 1) :=
              Finset.single_le_sum (f := fun j : Fin r => Nat.log 2 (p.parts.count (l.getD j.val 0)) + 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          _ = partWeight p := hsum_e
          _ ≤ 44 := hp_hw
      · -- `mult ∈ Mults e`
        rw [Fintype.mem_piFinset]
        intro i
        have hi : i.val < l.length := hlen.symm ▸ i.isLt
        have hy_mem : l.getD i.val 0 ∈ p.parts := by
          rw [← Multiset.mem_toFinset, ← hmem_l, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          exact List.getElem_mem hi
        have hcnt_pos : 0 < p.parts.count (l.getD i.val 0) := Multiset.count_pos.mpr hy_mem
        rw [Finset.mem_Ico]
        simp only [Nat.add_sub_cancel]
        exact ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hcnt_pos),
               Nat.lt_pow_succ_log_self (by norm_num) _⟩
      · -- `Yinit ∈ OddSets`
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, ?_⟩
        · rw [List.mem_toFinset] at hx
          have hx_p : x ∈ p.parts := Multiset.mem_toFinset.mp ((hmem_l x).mp (List.mem_of_mem_take hx))
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hodd := (mem_odds_iff.mp hp_odds) x hx_p
          have hpos := p.parts_pos hx_p
          have hne1 : x ≠ 1 := fun h => h1_not (h ▸ hx_p)
          have hle_m : x ≤ m := by have := Multiset.le_sum_of_mem hx_p; rw [p.parts_sum] at this; exact this
          rcases hodd with ⟨k, hk⟩
          exact ⟨⟨by omega, hle_m⟩, ⟨k, hk⟩⟩
        · rw [List.toFinset_card_of_nodup hnod_l.take, List.length_take, hlen]
          omega
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe] at hp1 hp2
      have hcard1 : p1.parts.toFinset.card = r := (Finset.mem_filter.mp hp1).2
      have hcard2 : p2.parts.toFinset.card = r := (Finset.mem_filter.mp hp2).2
      set l1 := p1.parts.toFinset.sort (· ≤ ·)
      set l2 := p2.parts.toFinset.sort (· ≤ ·)
      have hlen1 : l1.length = r := by simp [l1, hcard1]
      have hlen2 : l2.length = r := by simp [l2, hcard2]
      have hnod1 : l1.Nodup := Finset.sort_nodup p1.parts.toFinset (· ≤ ·)
      have hnod2 : l2.Nodup := Finset.sort_nodup p2.parts.toFinset (· ≤ ·)
      have hpair := Prod.mk.inj heq
      have hsig := Sigma.mk.inj hpair.1
      have hmult : (fun i : Fin r => p1.parts.count (l1.getD i.val 0)) =
          (fun i : Fin r => p2.parts.count (l2.getD i.val 0)) := eq_of_heq hsig.2
      have hYinit : (l1.take (r - 1)).toFinset = (l2.take (r - 1)).toFinset := hpair.2
      have htake_eq : l1.take (r - 1) = l2.take (r - 1) := by
        have hs1 : (l1.take (r - 1)).Pairwise (· ≤ ·) := (Finset.pairwise_sort p1.parts.toFinset (· ≤ ·)).take
        have hs2 : (l2.take (r - 1)).Pairwise (· ≤ ·) := (Finset.pairwise_sort p2.parts.toFinset (· ≤ ·)).take
        have hperm : (l1.take (r - 1)).Perm (l2.take (r - 1)) := by
          rw [List.perm_ext_iff_of_nodup hnod1.take hnod2.take]
          intro x; rw [← List.mem_toFinset, ← List.mem_toFinset, hYinit]
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hs1 hs2
      have hsum_parts : ∀ (p : Nat.Partition m) (l : List ℕ),
          l = p.parts.toFinset.sort (· ≤ ·) → l.length = r →
          ∑ i : Fin r, p.parts.count (l.getD i.val 0) * l.getD i.val 0 = m := by
        intro p l hl hlen
        have hnod_l : l.Nodup := hl ▸ Finset.sort_nodup p.parts.toFinset (· ≤ ·)
        have hmem_l : ∀ x, x ∈ l ↔ x ∈ p.parts.toFinset := fun x => hl ▸ Finset.mem_sort (· ≤ ·)
        have heq_f : p.parts.toFinset = Finset.univ.image (fun i : Fin r => l.getD i.val 0) := by
          ext x; rw [← hmem_l x, Finset.mem_image]
          constructor
          · intro hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            exact ⟨⟨idx, hlen ▸ hidx⟩, Finset.mem_univ _, by simp [List.getD_eq_getElem?_getD, hidx]⟩
          · rintro ⟨i, _, rfl⟩
            have hi : i.val < l.length := hlen.symm ▸ i.isLt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            exact List.getElem_mem hi
        have hinj_y : Function.Injective (fun i : Fin r => l.getD i.val 0) := by
          intro i j hij
          have hi : i.val < l.length := hlen.symm ▸ i.isLt
          have hj : j.val < l.length := hlen.symm ▸ j.isLt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem hj, Option.getD_some] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnod_l).mp hij)
        rw [← Finset.sum_image (f := fun x => p.parts.count x * x) (fun a _ b _ h => hinj_y h), ← heq_f]
        rw [multiset_sum_eq_sum_count, p.parts_sum]
      have hs1 := hsum_parts p1 l1 rfl hlen1
      have hs2 := hsum_parts p2 l2 rfl hlen2
      -- Split sums into `i.val < r - 1` and `i = ⟨r - 1, _⟩`
      let lastIdx : Fin r := ⟨r - 1, by omega⟩
      have hget_lt : ∀ i : Fin r, i ≠ lastIdx → l1.getD i.val 0 = l2.getD i.val 0 := by
        intro i hi
        have hilt : i.val < r - 1 := by
          have : i.val ≠ r - 1 := fun h => hi (Fin.ext h)
          omega
        have h1 : l1.getD i.val 0 = (l1.take (r - 1)).getD i.val 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hilt]
        have h2 : l2.getD i.val 0 = (l2.take (r - 1)).getD i.val 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hilt]
        rw [h1, h2, htake_eq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)] at hs1 hs2
      have hrest_eq : ∑ i ∈ Finset.univ.erase lastIdx, p1.parts.count (l1.getD i.val 0) * l1.getD i.val 0 =
          ∑ i ∈ Finset.univ.erase lastIdx, p2.parts.count (l2.getD i.val 0) * l2.getD i.val 0 :=
        Finset.sum_congr rfl fun i hi => by
          rw [congrFun hmult i, hget_lt i (Finset.mem_erase.mp hi).1]
      have hlast_mul : p1.parts.count (l1.getD lastIdx.val 0) * l1.getD lastIdx.val 0 =
          p1.parts.count (l1.getD lastIdx.val 0) * l2.getD lastIdx.val 0 := by
        rw [← congrFun hmult lastIdx] at hs2
        omega
      have hcnt_pos : 0 < p1.parts.count (l1.getD lastIdx.val 0) := by
        apply Multiset.count_pos.mpr
        rw [← Multiset.mem_toFinset, ← Finset.mem_sort (· ≤ ·)]
        have hi : lastIdx.val < l1.length := hlen1.symm ▸ lastIdx.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact List.getElem_mem hi
      have hlast_eq : l1.getD lastIdx.val 0 = l2.getD lastIdx.val 0 :=
        Nat.eq_of_mul_eq_mul_left hcnt_pos hlast_mul
      have hall_eq : ∀ i : Fin r, l1.getD i.val 0 = l2.getD i.val 0 := fun i =>
        if h : i = lastIdx then h ▸ hlast_eq else hget_lt i h
      -- Therefore `l1 = l2` and `p1.parts.count x = p2.parts.count x` for all `x`!
      have hl_eq : l1 = l2 := by
        apply List.ext_getElem (by omega)
        intro idx h1 h2
        have := hall_eq ⟨idx, hlen1 ▸ h1⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
               List.getElem?_eq_getElem h2] using this
      ext x
      by_cases hx : x ∈ l1
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
        have := congrFun hmult ⟨idx, hlen1 ▸ hidx⟩
        rw [← hl_eq] at this
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using this
      · have hx1 : x ∉ p1.parts := fun h => hx ((Finset.mem_sort (· ≤ ·)).mpr (Multiset.mem_toFinset.mpr h))
        have hx2 : x ∉ p2.parts := fun h => hx (hl_eq ▸ (Finset.mem_sort (· ≤ ·)).mpr (Multiset.mem_toFinset.mpr h))
        rw [Multiset.count_eq_zero.mpr hx1, Multiset.count_eq_zero.mpr hx2]
  -- Now bound `(Comps.sigma Mults).card ≤ C(44, r) * 2^(44 - r)` and `OddSets.card ≤ (m/2).choose (r-1)`!
  have hcard_sigma : (Comps.sigma Mults).card ≤ Nat.choose 44 r * 2 ^ (44 - r) := by
    rw [Finset.card_sigma]
    calc ∑ e ∈ Comps, (Mults e).card
        ≤ ∑ _e ∈ Comps, 2 ^ (44 - r) := Finset.sum_le_sum fun e he => by
          have he1 : ∀ i : Fin r, 1 ≤ e i := fun i =>
            (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp he).1 i)).1
          have hesum : ∑ i : Fin r, e i ≤ 44 := (Finset.mem_filter.mp he).2
          have hprod : (Mults e).card = ∏ i : Fin r, 2 ^ (e i - 1) := by
            simp only [Mults, Fintype.card_piFinset, Nat.card_Ico]
            refine Finset.prod_congr rfl fun i _ => ?_
            have h1 := he1 i
            have hpow : 2 ^ (e i) = 2 * 2 ^ (e i - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]
              ring
            omega
          rw [hprod, Finset.prod_pow_eq_pow_sum]
          apply Nat.pow_le_pow_right (by norm_num)
          have hsub : ∑ i : Fin r, (e i - 1) + r = ∑ i : Fin r, e i := by
            have := Finset.sum_add_distrib (s := Finset.univ) (f := fun i : Fin r => e i - 1) (g := fun _ => 1)
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
            rw [← this]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (he1 i)
          omega
      _ = Comps.card * 2 ^ (44 - r) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Nat.choose 44 r * 2 ^ (44 - r) :=
          Nat.mul_le_mul_right _ (card_compositions_le_choose r)
  have hcard_odd : OddSets.card ≤ Nat.choose (m / 2) (r - 1) := by
    simp only [OddSets, Finset.card_powersetCard]
    exact Nat.choose_le_choose (r - 1) (card_odd_Icc_three_le m)
  -- Combine with `errScale = 2^43 * 43!`
  have hfac_dvd : Nat.factorial (r - 1) ∣ Nat.factorial 43 :=
    Nat.factorial_dvd_factorial (by omega)
  have hscale_eq : errScale =
      2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)) * (2 ^ (r - 1) * Nat.factorial (r - 1)) := by
    unfold errScale
    have hpow : 2 ^ (44 - r) * 2 ^ (r - 1) = 2 ^ 43 := by
      rw [← pow_add]; congr 1; omega
    have hfac : (Nat.factorial 43 / Nat.factorial (r - 1)) * Nat.factorial (r - 1) = Nat.factorial 43 :=
      Nat.div_mul_cancel hfac_dvd
    calc 2 ^ 43 * Nat.factorial 43
        = (2 ^ (44 - r) * 2 ^ (r - 1)) * ((Nat.factorial 43 / Nat.factorial (r - 1)) * Nat.factorial (r - 1)) := by
          rw [hpow, hfac]
      _ = 2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)) * (2 ^ (r - 1) * Nat.factorial (r - 1)) := by
          ring
  have hpow_m : Nat.choose (m / 2) (r - 1) * (2 ^ (r - 1) * Nat.factorial (r - 1)) ≤ m ^ (r - 1) := by
    calc Nat.choose (m / 2) (r - 1) * (2 ^ (r - 1) * Nat.factorial (r - 1))
        = (Nat.choose (m / 2) (r - 1) * Nat.factorial (r - 1)) * 2 ^ (r - 1) := by ring
      _ ≤ (m / 2) ^ (r - 1) * 2 ^ (r - 1) :=
          Nat.mul_le_mul_right _ (choose_mul_factorial_le_pow (m / 2) (r - 1))
      _ = (m / 2 * 2) ^ (r - 1) := (Nat.mul_pow _ _ _).symm
      _ ≤ m ^ (r - 1) := Nat.pow_le_pow_left (Nat.div_mul_le_self m 2) _
  calc errScale * Low_r.card
      ≤ errScale * ((Comps.sigma Mults).card * OddSets.card) := Nat.mul_le_mul_left _ hcard_Low_r
    _ ≤ errScale * ((Nat.choose 44 r * 2 ^ (44 - r)) * Nat.choose (m / 2) (r - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hcard_sigma hcard_odd)
    _ = Nat.choose 44 r * 2 ^ (44 - r) *
        (Nat.choose (m / 2) (r - 1) * (2 ^ (r - 1) * Nat.factorial (r - 1))) *
        2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)) := by
        rw [hscale_eq]; ring
    _ ≤ Nat.choose 44 r * 2 ^ (44 - r) * m ^ (r - 1) *
        2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)) := by
        gcongr

/-- Base case & induction for `10^6 * (m_max(t) + 1) * E_scaled(m_max(t)) ≤ C(3t, t) * errScale` for all `t ≥ 199`. -/
def mMax (t : ℕ) : ℕ := (5 * t * t + 11 * t + 4) / 2

lemma tail_base_199 :
    10 ^ 6 * (mMax 199 + 1) * E_scaled (mMax 199) ≤ Nat.choose (3 * 199) 199 * errScale := by
  decide +kernel

lemma choose_3t_step_ge_6 {t : ℕ} (ht : 4 ≤ t) :
    6 * Nat.choose (3 * t) t ≤ Nat.choose (3 * (t + 1)) (t + 1) := by
  have hadd1 : ∀ n k, (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
    intro n k
    have := Nat.add_one_mul_choose_eq n k
    linarith
  have hid : (t + 1) * (2 * t + 2) * (2 * t + 1) * Nat.choose (3 * t + 3) (t + 1) =
      (3 * t + 3) * (3 * t + 2) * (3 * t + 1) * Nat.choose (3 * t) t := by
    have h1 : Nat.choose (3 * t + 3) (t + 1) * (t + 1) = (3 * t + 3) * Nat.choose (3 * t + 2) t :=
      (hadd1 (3 * t + 2) t).symm
    have h2 : Nat.choose (3 * t + 2) t * (2 * t + 2) = (3 * t + 2) * Nat.choose (3 * t + 1) t := by
      have hs1 : Nat.choose (3 * t + 2) t = Nat.choose (3 * t + 2) (2 * t + 2) := by
        rw [← Nat.choose_symm (by omega : t ≤ 3 * t + 2)]; congr 1; omega
      have hs2 : Nat.choose (3 * t + 1) t = Nat.choose (3 * t + 1) (2 * t + 1) := by
        rw [← Nat.choose_symm (by omega : t ≤ 3 * t + 1)]; congr 1; omega
      rw [hs1, hs2]
      exact (hadd1 (3 * t + 1) (2 * t + 1)).symm
    have h3 : Nat.choose (3 * t + 1) t * (2 * t + 1) = (3 * t + 1) * Nat.choose (3 * t) t := by
      have hs1 : Nat.choose (3 * t + 1) t = Nat.choose (3 * t + 1) (2 * t + 1) := by
        rw [← Nat.choose_symm (by omega : t ≤ 3 * t + 1)]; congr 1; omega
      have hs2 : Nat.choose (3 * t) t = Nat.choose (3 * t) (2 * t) := by
        rw [← Nat.choose_symm (by omega : t ≤ 3 * t)]; congr 1; omega
      rw [hs1, hs2]
      exact (hadd1 (3 * t) (2 * t)).symm
    calc (t + 1) * (2 * t + 2) * (2 * t + 1) * Nat.choose (3 * t + 3) (t + 1)
        = (2 * t + 2) * (2 * t + 1) * (Nat.choose (3 * t + 3) (t + 1) * (t + 1)) := by ring
      _ = (3 * t + 3) * (2 * t + 1) * (Nat.choose (3 * t + 2) t * (2 * t + 2)) := by rw [h1]; ring
      _ = (3 * t + 3) * (3 * t + 2) * (Nat.choose (3 * t + 1) t * (2 * t + 1)) := by rw [h2]; ring
      _ = (3 * t + 3) * (3 * t + 2) * (3 * t + 1) * Nat.choose (3 * t) t := by rw [h3]; ring
  have hpoly : 6 * ((t + 1) * (2 * t + 2) * (2 * t + 1)) ≤ (3 * t + 3) * (3 * t + 2) * (3 * t + 1) := by
    have h1 : 3 * t * t ≥ 9 * t + 6 := by nlinarith
    nlinarith
  have hpos : 0 < (t + 1) * (2 * t + 2) * (2 * t + 1) := by positivity
  have hmul : (t + 1) * (2 * t + 2) * (2 * t + 1) * (6 * Nat.choose (3 * t) t) ≤
      (t + 1) * (2 * t + 2) * (2 * t + 1) * Nat.choose (3 * (t + 1)) (t + 1) := by
    have h3t : 3 * (t + 1) = 3 * t + 3 := by ring
    rw [h3t, hid]
    calc (t + 1) * (2 * t + 2) * (2 * t + 1) * (6 * Nat.choose (3 * t) t)
        = (6 * ((t + 1) * (2 * t + 2) * (2 * t + 1))) * Nat.choose (3 * t) t := by ring
      _ ≤ ((3 * t + 3) * (3 * t + 2) * (3 * t + 1)) * Nat.choose (3 * t) t :=
          Nat.mul_le_mul_right _ hpoly
      _ = (3 * t + 3) * (3 * t + 2) * (3 * t + 1) * Nat.choose (3 * t) t := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

lemma two_mul_mMax (t : ℕ) : 2 * mMax t = 5 * t * t + 11 * t + 4 := by
  unfold mMax
  have hev : Even (5 * t * t + 11 * t + 4) := by
    rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨10 * k * k + 11 * k + 2, by rw [hk]; ring⟩
    · exact ⟨10 * k * k + 21 * k + 10, by rw [hk]; ring⟩
  rcases hev with ⟨q, hq⟩
  omega

lemma E_scaled_mono {a b : ℕ} (hab : a ≤ b) : E_scaled a ≤ E_scaled b := by
  unfold E_scaled
  refine Finset.sum_le_sum fun r _ => ?_
  gcongr

lemma tail_induct {t : ℕ} (ht : 199 ≤ t) :
    10 ^ 6 * (mMax t + 1) * E_scaled (mMax t) ≤ Nat.choose (3 * t) t * errScale := by
  induction t, ht using Nat.le_induction with
  | base => exact tail_base_199
  | succ t ht ih =>
    -- Show `1000 * (mMax (t + 1) + 1) ≤ 1011 * (mMax t + 1)`
    have hratio_m : 1000 * (mMax (t + 1) + 1) ≤ 1011 * (mMax t + 1) := by
      have hm1 := two_mul_mMax t
      have hm2 := two_mul_mMax (t + 1)
      have hq : 1000 * (5 * (t + 1) * (t + 1) + 11 * (t + 1) + 6) ≤
          1011 * (5 * t * t + 11 * t + 6) := by nlinarith
      omega
    have hratio_m0 : 1000 * mMax (t + 1) ≤ 1011 * mMax t := by
      have hm1 := two_mul_mMax t
      have hm2 := two_mul_mMax (t + 1)
      have hq : 1000 * (5 * (t + 1) * (t + 1) + 11 * (t + 1) + 4) ≤
          1011 * (5 * t * t + 11 * t + 4) := by nlinarith
      omega
    -- Show `1000^43 * E_scaled (mMax (t + 1)) ≤ 1011^43 * E_scaled (mMax t)`
    have hE : 1000 ^ 43 * E_scaled (mMax (t + 1)) ≤ 1011 ^ 43 * E_scaled (mMax t) := by
      unfold E_scaled
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrle : r - 1 ≤ 43 := by have := (Finset.mem_Icc.mp hr).2; omega
      have hpow : 1000 ^ 43 * (mMax (t + 1)) ^ (r - 1) ≤ 1011 ^ 43 * (mMax t) ^ (r - 1) := by
        have h1 : (1000 * mMax (t + 1)) ^ (r - 1) ≤ (1011 * mMax t) ^ (r - 1) :=
          Nat.pow_le_pow_left hratio_m0 _
        rw [Nat.mul_pow, Nat.mul_pow] at h1
        have h2 : 1000 ^ (43 - (r - 1)) ≤ 1011 ^ (43 - (r - 1)) :=
          Nat.pow_le_pow_left (by norm_num) _
        have h3 := Nat.mul_le_mul h2 h1
        have hp1 : 1000 ^ (43 - (r - 1)) * 1000 ^ (r - 1) = 1000 ^ 43 := by
          rw [← pow_add]; congr 1; omega
        have hp2 : 1011 ^ (43 - (r - 1)) * 1011 ^ (r - 1) = 1011 ^ 43 := by
          rw [← pow_add]; congr 1; omega
        calc 1000 ^ 43 * mMax (t + 1) ^ (r - 1)
            = 1000 ^ (43 - (r - 1)) * (1000 ^ (r - 1) * mMax (t + 1) ^ (r - 1)) := by
              rw [← mul_assoc, hp1]
          _ ≤ 1011 ^ (43 - (r - 1)) * (1011 ^ (r - 1) * mMax t ^ (r - 1)) := h3
          _ = 1011 ^ 43 * mMax t ^ (r - 1) := by rw [← mul_assoc, hp2]
      calc 1000 ^ 43 * (Nat.choose 44 r * 2 ^ (44 - r) * mMax (t + 1) ^ (r - 1) *
            2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)))
          = Nat.choose 44 r * 2 ^ (44 - r) * (1000 ^ 43 * mMax (t + 1) ^ (r - 1)) *
            2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)) := by ring
        _ ≤ Nat.choose 44 r * 2 ^ (44 - r) * (1011 ^ 43 * mMax t ^ (r - 1)) *
            2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)) := by gcongr
        _ = 1011 ^ 43 * (Nat.choose 44 r * 2 ^ (44 - r) * mMax t ^ (r - 1) *
            2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1))) := by ring
    have h44 : 1011 ^ 44 ≤ 6 * 1000 ^ 44 := by decide +kernel
    have hch := choose_3t_step_ge_6 (by omega : 4 ≤ t)
    have hstep : 1000 ^ 44 * (10 ^ 6 * (mMax (t + 1) + 1) * E_scaled (mMax (t + 1))) ≤
        1000 ^ 44 * (Nat.choose (3 * (t + 1)) (t + 1) * errScale) := by
      calc 1000 ^ 44 * (10 ^ 6 * (mMax (t + 1) + 1) * E_scaled (mMax (t + 1)))
          = 10 ^ 6 * (1000 * (mMax (t + 1) + 1)) * (1000 ^ 43 * E_scaled (mMax (t + 1))) := by ring
        _ ≤ 10 ^ 6 * (1011 * (mMax t + 1)) * (1011 ^ 43 * E_scaled (mMax t)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hratio_m) hE
        _ = 1011 ^ 44 * (10 ^ 6 * (mMax t + 1) * E_scaled (mMax t)) := by ring
        _ ≤ (6 * 1000 ^ 44) * (Nat.choose (3 * t) t * errScale) := Nat.mul_le_mul h44 ih
        _ = 1000 ^ 44 * ((6 * Nat.choose (3 * t) t) * errScale) := by ring
        _ ≤ 1000 ^ 44 * (Nat.choose (3 * (t + 1)) (t + 1) * errScale) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hch)
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

/-- **Lemma 4 (Main):** For every `m ≥ 99102`, `43 * D m ≤ 44 * D (m - 1)` and `150 * m * m ≤ D m`. -/
lemma lemma4_main {m : ℕ} (hm : 99102 ≤ m) :
    43 * D m ≤ 44 * D (m - 1) ∧ 150 * m * m ≤ D m := by
  -- Find `t ≥ 199` with `5*t^2 + t ≤ 2*m` and `m ≤ mMax t`!
  -- Specifically, `t = (Nat.sqrt (1 + 40 * m) - 1) / 10` works; even simpler, use `Nat.find` on `m ≤ mMax t`!
  have hex : ∃ t, 199 ≤ t ∧ 5 * t * t + t ≤ 2 * m ∧ m ≤ mMax t := by
    -- Pick the largest `t` with `5 * t^2 + t ≤ 2 * m` (i.e. least `t` with `m ≤ mMax t`)
    have hex_ub : ∃ t, m ≤ mMax t := ⟨m, by have := two_mul_mMax m; nlinarith⟩
    let t := Nat.find hex_ub
    have ht_le : m ≤ mMax t := Nat.find_spec hex_ub
    have ht_ge199 : 199 ≤ t := by
      by_contra hlt
      have ht_le198 : t ≤ 198 := by omega
      have hmax198 : mMax t ≤ mMax 198 := by
        unfold mMax; exact Nat.div_le_div_right (by nlinarith)
      have hval198 : mMax 198 = 99101 := by decide
      omega
    have ht_prev : ¬ (m ≤ mMax (t - 1)) := Nat.find_min hex_ub (by omega)
    have hlow : 5 * t * t + t ≤ 2 * m := by
      have hprev_eq : 2 * mMax (t - 1) = 5 * (t - 1) * (t - 1) + 11 * (t - 1) + 4 := by
        unfold mMax
        have : Even (5 * (t - 1) * (t - 1) + 11 * (t - 1) + 4) := by
          rcases Nat.even_or_odd (t - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          · use 10 * k * k + 11 * k + 2; rw [hk]; ring
          · use 10 * k * k + 21 * k + 10; rw [hk]; ring
        rcases this with ⟨q, hq⟩; omega
      have hprev_lt : mMax (t - 1) < m := not_le.mp ht_prev
      have ht1 : t = (t - 1) + 1 := by omega
      nlinarith
    exact ⟨t, ht_ge199, hlow, ht_le⟩
  rcases hex with ⟨t, ht199, hlow, hhigh⟩
  have hD_lb : Nat.choose (3 * t) t ≤ (m + 1) * D m := choose_3t_le_mul_D hlow
  have htail := tail_induct ht199
  have hE_le : 10 ^ 6 * E_scaled m ≤ D m * errScale := by
    have h1 : (m + 1) * (10 ^ 6 * E_scaled m) ≤ (m + 1) * (D m * errScale) := by
      calc (m + 1) * (10 ^ 6 * E_scaled m)
          = 10 ^ 6 * (m + 1) * E_scaled m := by ring
        _ ≤ 10 ^ 6 * (mMax t + 1) * E_scaled (mMax t) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hhigh 1))
              (E_scaled_mono hhigh)
        _ ≤ Nat.choose (3 * t) t * errScale := htail
        _ ≤ ((m + 1) * D m) * errScale := Nat.mul_le_mul_right _ hD_lb
        _ = (m + 1) * (D m * errScale) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  -- Part 1: `43 * D m ≤ 44 * D (m - 1)`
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
    have hlo' : 10 ^ 6 * ((oddsNoOne m).filter fun p => partWeight p ≤ 44).card ≤ D m := by
      have hpos : 0 < errScale := by unfold errScale; positivity
      have hmul : errScale * (10 ^ 6 * ((oddsNoOne m).filter fun p => partWeight p ≤ 44).card) ≤
          errScale * D m := by
        calc errScale * (10 ^ 6 * ((oddsNoOne m).filter fun p => partWeight p ≤ 44).card)
            = 10 ^ 6 * (errScale * ((oddsNoOne m).filter fun p => partWeight p ≤ 44).card) := by ring
          _ ≤ 10 ^ 6 * E_scaled m := Nat.mul_le_mul_left _ hlo
          _ ≤ D m * errScale := hE_le
          _ = errScale * D m := mul_comm _ _
      exact Nat.le_of_mul_le_mul_left hmul hpos
    omega
  -- Part 2: `150 * m * m ≤ D m` (from the `r = 3` term of `E_scaled m`!)
  have hpart2 : 150 * m * m ≤ D m := by
    have hr3 : Nat.choose 44 3 * 2 ^ 41 * m ^ 2 * 2 ^ 41 * (Nat.factorial 43 / Nat.factorial 2) ≤ E_scaled m := by
      unfold E_scaled
      exact Finset.single_le_sum (f := fun r => Nat.choose 44 r * 2 ^ (44 - r) * m ^ (r - 1) *
        2 ^ (44 - r) * (Nat.factorial 43 / Nat.factorial (r - 1)))
        (fun _ _ => Nat.zero_le _) (by decide : 3 ∈ Finset.Icc 1 44)
    have hconst : 150 * errScale ≤
        10 ^ 6 * (Nat.choose 44 3 * 2 ^ 41 * 2 ^ 41 * (Nat.factorial 43 / Nat.factorial 2)) := by
      decide +kernel
    have hpos : 0 < errScale := by unfold errScale; positivity
    have hmul : errScale * (150 * m * m) ≤ errScale * D m := by
      calc errScale * (150 * m * m)
          = (150 * errScale) * m ^ 2 := by ring
        _ ≤ (10 ^ 6 * (Nat.choose 44 3 * 2 ^ 41 * 2 ^ 41 * (Nat.factorial 43 / Nat.factorial 2))) * m ^ 2 :=
            Nat.mul_le_mul_right _ hconst
        _ = 10 ^ 6 * (Nat.choose 44 3 * 2 ^ 41 * m ^ 2 * 2 ^ 41 * (Nat.factorial 43 / Nat.factorial 2)) := by ring
        _ ≤ 10 ^ 6 * E_scaled m := Nat.mul_le_mul_left _ hr3
        _ ≤ D m * errScale := hE_le
        _ = errScale * D m := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hmul hpos
  exact ⟨hpart1, hpart2⟩

/-- Iterating `43 * D m ≤ 44 * D (m - 1)` `k` times. -/
lemma D_iter_bound {a k : ℕ} (ha : 99102 ≤ a + 1) :
    43 ^ k * D (a + k) ≤ 44 ^ k * D a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (lemma4_main (by omega : 99102 ≤ a + k + 1)).1
    have hsub : a + k + 1 - 1 = a + k := by omega
    rw [hsub] at hstep
    calc 43 ^ (k + 1) * D (a + (k + 1))
        = 43 ^ k * (43 * D (a + k + 1)) := by rw [pow_succ, ← Nat.add_assoc]; ring
      _ ≤ 43 ^ k * (44 * D (a + k)) := Nat.mul_le_mul_left _ hstep
      _ = 44 * (43 ^ k * D (a + k)) := by ring
      _ ≤ 44 * (44 ^ k * D a) := Nat.mul_le_mul_left _ ih
      _ = 44 ^ (k + 1) * D a := by rw [pow_succ]; ring

/-- **Main Tail Theorem:** For every `n ≥ 100000`, `distinctCount 3 n ≤ oddCount 3 n`. -/
theorem oddCount_three_ge_distinctCount_three_of_ge_100000 {n : ℕ} (hn : 100000 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  have h1 := oddCount_ge_one_add_D (by omega : 3 ≤ n)
  have h2 := distinctCount_le_one_add_p3_add_RS (by omega : 40 ≤ n)
  have h3 := lemma3_main (by omega : 110 ≤ n)
  have hp3 := p3_le_sq n
  -- Iterate Lemma 4 from `a = n - 50` with `k = 92` (`a + 92 = n + 42`)
  have hiter := D_iter_bound (a := n - 50) (k := 92) (by omega)
  have hadd : n - 50 + 92 = n + 42 := by omega
  rw [hadd] at hiter
  -- `430/1024 * (43/44)^92 - 38/887 > 1/150` in exact `ℕ`:
  have hmargin : (38 * 1024 * 150 + 1024 * 887) * 44 ^ 92 ≤ 430 * 887 * 150 * 43 ^ 92 := by
    decide +kernel
  have hD_sq : 150 * n * n ≤ D (n + 42) :=
    le_trans (lemma4_main (by omega : 99102 ≤ n)).2 (D_mono (by omega))
  -- Prove `R_S n + p3 n ≤ D (n - 2)` by multiplying by `1024 * 887 * 150 * 44^92`!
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

end Arxiv2408_13346
