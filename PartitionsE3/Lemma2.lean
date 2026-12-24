module

public import PartitionsE3.Defs

@[expose] public section

namespace Arxiv.«2408.13346»

open Finset Multiset

/-- If `p.parts.card ≥ 4` and `(pre 3 p).Nodup`, then `p.parts.Nodup`. -/
lemma nodup_parts_of_nodup_pre_three {n : ℕ} {p : Nat.Partition n}
    (hcard : 4 ≤ p.parts.card) (hnodup : (pre 3 p).Nodup) : p.parts.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra hgt
  have h2 : 2 ≤ p.parts.count a := by omega
  have hrep : Multiset.replicate 2 a ≤ p.parts := Multiset.le_count_iff_replicate_le.mp h2
  obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hrep
  have hrest_card : 2 ≤ rest.card := by
    have := congrArg Multiset.card hrest
    simp only [Multiset.card_add, Multiset.card_replicate] at this
    omega
  obtain ⟨b, hb_mem⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < rest.card))
  obtain ⟨r1, hr1⟩ := Multiset.exists_cons_of_mem hb_mem
  have hr1_card : 1 ≤ r1.card := by
    have := congrArg Multiset.card hr1
    rw [Multiset.card_cons] at this; omega
  obtain ⟨c, hc_mem⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < r1.card))
  obtain ⟨r2, hr2⟩ := Multiset.exists_cons_of_mem hc_mem
  -- Now `p.parts = a ::ₘ a ::ₘ b ::ₘ c ::ₘ r2`, so `a * b * c` occurs at least twice in `pre 3 p`!
  have hsub4 : (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) ≤ p.parts := by
    rw [hrest, hr1, hr2]
    have hrep2 : Multiset.replicate 2 a = a ::ₘ a ::ₘ 0 := rfl
    rw [hrep2]
    simp only [Multiset.cons_add, Multiset.zero_add]
    exact Multiset.cons_le_cons a (Multiset.cons_le_cons a (Multiset.cons_le_cons b
      (Multiset.cons_le_cons c (Multiset.zero_le r2))))
  have hpow : (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0).powersetCard 3 ≤ p.parts.powersetCard 3 :=
    Multiset.powersetCard_mono 3 hsub4
  have hmap : ((a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0).powersetCard 3).map Multiset.prod ≤ pre 3 p :=
    Multiset.map_le_map hpow
  have hcnt : 2 ≤ (((a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0).powersetCard 3).map Multiset.prod).count (a * b * c) := by
    have hcalc : (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0).powersetCard 3 =
        (b ::ₘ c ::ₘ 0).powersetCard 3 +
        ((b ::ₘ c ::ₘ 0).powersetCard 2).map (cons a) +
        ((b ::ₘ c ::ₘ 0).powersetCard 2).map (cons a) +
        ((b ::ₘ c ::ₘ 0).powersetCard 1).map (fun t => a ::ₘ a ::ₘ t) := by
      simp only [Multiset.powersetCard_cons, Multiset.map_add, Multiset.map_map]
      abel
    rw [hcalc]
    have hmem : (b ::ₘ c ::ₘ 0) ∈ (b ::ₘ c ::ₘ 0).powersetCard 2 := by
      rw [Multiset.mem_powersetCard]
      exact ⟨le_rfl, by simp⟩
    have h1 : 1 ≤ (((b ::ₘ c ::ₘ 0).powersetCard 2).map (cons a) |>.map Multiset.prod).count (a * b * c) := by
      rw [Multiset.one_le_count_iff_mem, Multiset.mem_map]
      refine ⟨a ::ₘ b ::ₘ c ::ₘ 0, Multiset.mem_map.mpr ⟨b ::ₘ c ::ₘ 0, hmem, rfl⟩, ?_⟩
      simp [mul_assoc]
    simp only [Multiset.map_add, Multiset.count_add]
    omega
  have hle1 : (pre 3 p).count (a * b * c) ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup (a * b * c)
  have hle_cnt := Multiset.count_le_of_le (a * b * c) hmap
  omega

/-- If `p ∈ Nat.Partition.distincts n`, `n ≥ 40`, and `(pre 3 p).Nodup`, then `p.parts.toFinset ∩ S10` is good. -/
lemma isGoodSubset_inter_S10_of_nodup_pre_three {n : ℕ} (hn : 40 ≤ n) {p : Nat.Partition n}
    (hdist : p ∈ Nat.Partition.distincts n) (hnodup : (pre 3 p).Nodup) :
    IsGoodSubset (p.parts.toFinset ∩ S10) := by
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd heq
  rw [Finset.mem_inter, Multiset.mem_toFinset] at ha hb hc hd
  have hnod : p.parts.Nodup := (Finset.mem_filter.mp hdist).2
  let Q : Finset ℕ := {a, b, c, d}
  have hQsub : Q ⊆ p.parts.toFinset := by
    intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Multiset.mem_toFinset]
    rcases hx with rfl | rfl | rfl | rfl <;> tauto
  have hQsubS : Q ⊆ S10 := by
    intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> tauto
  -- Sum of 4 distinct elements of S10 is at most 12 + 10 + 9 + 8 = 39 < 40 ≤ n!
  have hQcard : Q.card = 4 := by
    simp [Q, hab, hac, had, hbc, hbd, hcd]
  have hQsum : Q.sum id ≤ 39 := by
    have hsum : Q.sum id = a + b + c + d := by
      simp [Q, hab, hac, had, hbc, hbd, hcd, add_assoc]
    rw [hsum]
    have hmem : ∀ x ∈ S10, x ≤ 12 ∧ x ≠ 11 := by decide
    have ha' := hmem a ha.2; have hb' := hmem b hb.2
    have hc' := hmem c hc.2; have hd' := hmem d hd.2
    omega
  have hpsum : p.parts.toFinset.sum id = n := by
    change (p.parts.toFinset.val.map id).sum = n
    rw [Multiset.map_id, Multiset.toFinset_val, hnod.dedup]
    exact p.parts_sum
  have hne : Q ≠ p.parts.toFinset := by
    intro h
    rw [h, hpsum] at hQsum
    omega
  obtain ⟨x, hx_in, hx_not⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hQsub, hne⟩)
  rw [Multiset.mem_toFinset] at hx_in
  have hxa : x ≠ a := fun h => hx_not (by simp [Q, h])
  have hxb : x ≠ b := fun h => hx_not (by simp [Q, h])
  have hxc : x ≠ c := fun h => hx_not (by simp [Q, h])
  have hxd : x ≠ d := fun h => hx_not (by simp [Q, h])
  -- Now `{a, b, x}` and `{c, d, x}` are two distinct 3-subsets of `p.parts` with equal product!
  let s1 : Multiset ℕ := a ::ₘ b ::ₘ x ::ₘ 0
  let s2 : Multiset ℕ := c ::ₘ d ::ₘ x ::ₘ 0
  have hs1_ne_s2 : s1 ≠ s2 := by
    intro h
    have ha_in : a ∈ s2 := h ▸ Multiset.mem_cons_self a _
    simp only [s2, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha_in
    rcases ha_in with rfl | rfl | rfl
    · exact hac rfl
    · exact had rfl
    · exact hxa rfl
  have hs1_sub : s1 ≤ p.parts := by
    rw [Multiset.le_iff_subset (by simp [s1, hab, Ne.symm hxa, Ne.symm hxb])]
    intro y hy
    simp only [s1, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha.1
    · exact hb.1
    · exact hx_in
  have hs2_sub : s2 ≤ p.parts := by
    rw [Multiset.le_iff_subset (by simp [s2, hcd, Ne.symm hxc, Ne.symm hxd])]
    intro y hy
    simp only [s2, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hc.1
    · exact hd.1
    · exact hx_in
  have hs1_mem : s1 ∈ p.parts.powersetCard 3 := Multiset.mem_powersetCard.mpr ⟨hs1_sub, by simp [s1]⟩
  have hs2_mem : s2 ∈ p.parts.powersetCard 3 := Multiset.mem_powersetCard.mpr ⟨hs2_sub, by simp [s2]⟩
  have hpair_le : (s1 ::ₘ s2 ::ₘ 0) ≤ p.parts.powersetCard 3 := by
    rw [Multiset.le_iff_subset (by simp [hs1_ne_s2])]
    intro y hy
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
    rcases hy with rfl | rfl <;> assumption
  have hprod_eq : s1.prod = s2.prod := by
    simp only [s1, s2, Multiset.prod_cons, Multiset.prod_zero, mul_one]
    calc a * (b * x) = (a * b) * x := (mul_assoc a b x).symm
      _ = (c * d) * x := by rw [heq]
      _ = c * (d * x) := mul_assoc c d x
  have hmap_le : ((s1 ::ₘ s2 ::ₘ 0).map Multiset.prod) ≤ pre 3 p :=
    Multiset.map_le_map hpair_le
  have hcnt2 : 2 ≤ ((s1 ::ₘ s2 ::ₘ 0).map Multiset.prod).count s1.prod := by
    simp [hprod_eq]
  have hle1 : (pre 3 p).count s1.prod ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup s1.prod
  have hle := Multiset.count_le_of_le s1.prod hmap_le
  omega

/-- **Lemma 2:** For every `n ≥ 40`, `distinctCount 3 n ≤ 1 + p3 n + R_S n`. -/
theorem distinctCount_le_one_add_p3_add_RS {n : ℕ} (hn : 40 ≤ n) :
    distinctCount 3 n ≤ 1 + p3 n + R_S n := by
  let P3 : Finset (Nat.Partition n) := Finset.univ.filter fun p => p.parts.card = 3
  let T : Finset (Multiset ℕ) := insert 0 (P3.image (pre 3) ∪ (distGoodS10 n).image (pre 3))
  have hsub : {m : Multiset ℕ | (∃ p : Nat.Partition n, pre 3 p = m) ∧ m.Nodup} ⊆ (T : Set (Multiset ℕ)) := by
    intro m hm
    rcases hm with ⟨⟨p, rfl⟩, hnodup⟩
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_union]
    by_cases hlt3 : p.parts.card < 3
    · left
      rw [pre]
      have h0 : (p.parts.powersetCard 3).card = 0 := by
        rw [Multiset.card_powersetCard]
        exact Nat.choose_eq_zero_of_lt hlt3
      rw [Multiset.card_eq_zero.mp h0]
      simp
    · by_cases h3 : p.parts.card = 3
      · right; left
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, h3⟩, rfl⟩
      · right; right
        have h4 : 4 ≤ p.parts.card := by omega
        have hdist : p ∈ Nat.Partition.distincts n := by
          simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact nodup_parts_of_nodup_pre_three h4 hnodup
        have hgood : IsGoodSubset (p.parts.toFinset ∩ S10) :=
          isGoodSubset_inter_S10_of_nodup_pre_three hn hdist hnodup
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hdist, hgood⟩, rfl⟩
  have hcard : distinctCount 3 n ≤ T.card := by
    rw [distinctCount, ← Set.ncard_coe_finset T]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet T)
  have hTcard : T.card ≤ 1 + p3 n + R_S n := by
    calc T.card
        ≤ 1 + (P3.image (pre 3) ∪ (distGoodS10 n).image (pre 3)).card := by
          dsimp only [T]
          have := Finset.card_insert_le 0 (P3.image (pre 3) ∪ (distGoodS10 n).image (pre 3))
          omega
      _ ≤ 1 + ((P3.image (pre 3)).card + ((distGoodS10 n).image (pre 3)).card) := by
          have := Finset.card_union_le (P3.image (pre 3)) ((distGoodS10 n).image (pre 3))
          omega
      _ ≤ 1 + (P3.card + (distGoodS10 n).card) := by
          have h1 := Finset.card_image_le (f := pre 3) (s := P3)
          have h2 := Finset.card_image_le (f := pre 3) (s := distGoodS10 n)
          omega
      _ = 1 + p3 n + R_S n := by unfold p3 R_S P3; omega
  exact le_trans hcard hTcard

/-- Elementary upper bound `p3 n ≤ n * n / 12 + n` (in fact `p3 n ≤ n * n` suffices for tail!). -/
lemma p3_le_sq (n : ℕ) : p3 n ≤ n * n := by
  -- Injection from 3-part partitions of `n` to `Fin n × Fin n` via `(min part, second part)`
  -- Even simpler: map `p` to `(a, b)` where `p.parts = {a, b, c}` sorted (`p.parts.sort (· ≤ ·)`).
  let f : Nat.Partition n → ℕ × ℕ := fun p =>
    let l := p.parts.sort (· ≤ ·)
    (l.getD 0 0, l.getD 1 0)
  have hsub : (Finset.univ.filter fun p : Nat.Partition n => p.parts.card = 3).image f ⊆
      Finset.range n ×ˢ Finset.range n := by
    intro xy hxy
    rw [Finset.mem_image] at hxy
    rcases hxy with ⟨p, hp, rfl⟩
    have hcard : p.parts.card = 3 := (Finset.mem_filter.mp hp).2
    have hl : (p.parts.sort (· ≤ ·)).length = 3 := by simp [hcard]
    have hsum : (p.parts.sort (· ≤ ·)).sum = n := by
      rw [← Multiset.sum_coe, Multiset.sort_eq]; exact p.parts_sum
    match hmatch : p.parts.sort (· ≤ ·) with
    | [a, b, c] =>
      have hc_pos : 0 < c := by
        have : c ∈ p.parts := by
          rw [← Multiset.mem_sort (· ≤ ·), hmatch]; simp
        exact p.parts_pos this
      have ha_pos : 0 < a := by
        have : a ∈ p.parts := by
          rw [← Multiset.mem_sort (· ≤ ·), hmatch]; simp
        exact p.parts_pos this
      have hb_pos : 0 < b := by
        have : b ∈ p.parts := by
          rw [← Multiset.mem_sort (· ≤ ·), hmatch]; simp
        exact p.parts_pos this
      rw [hmatch] at hsum
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      simp only [f, hmatch, List.getD_cons_zero, List.getD_cons_succ, Finset.mem_product,
        Finset.mem_range]
      omega
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
      rw [hmatch] at hl; simp at hl
  have hinj : Set.InjOn f (Finset.univ.filter fun p : Nat.Partition n => p.parts.card = 3) := by
    intro p hp q hq heq
    have hcp : (p.parts.sort (· ≤ ·)).length = 3 := by simp [(Finset.mem_filter.mp hp).2]
    have hcq : (q.parts.sort (· ≤ ·)).length = 3 := by simp [(Finset.mem_filter.mp hq).2]
    have hsp : (p.parts.sort (· ≤ ·)).sum = n := by
      rw [← Multiset.sum_coe, Multiset.sort_eq]; exact p.parts_sum
    have hsq : (q.parts.sort (· ≤ ·)).sum = n := by
      rw [← Multiset.sum_coe, Multiset.sort_eq]; exact q.parts_sum
    match hmp : p.parts.sort (· ≤ ·), hmq : q.parts.sort (· ≤ ·) with
    | [a1, b1, c1], [a2, b2, c2] =>
      simp only [f, hmp, hmq, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq] at heq
      rw [hmp] at hsp; rw [hmq] at hsq
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsp hsq
      have hc : c1 = c2 := by omega
      have hsort_eq : p.parts.sort (· ≤ ·) = q.parts.sort (· ≤ ·) := by
        rw [hmp, hmq, heq.1, heq.2, hc]
      ext x
      have hp_eq : (p.parts.sort (· ≤ ·) : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
      have hq_eq : (q.parts.sort (· ≤ ·) : Multiset ℕ) = q.parts := Multiset.sort_eq _ _
      rw [← hp_eq, ← hq_eq, hsort_eq]
    | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => rw [hmp] at hcp; simp at hcp
    | _, [] | _, [_] | _, [_, _] | _, _ :: _ :: _ :: _ :: _ => rw [hmq] at hcq; simp at hcq
  unfold p3
  rw [← Finset.card_image_of_injOn hinj]
  calc ((Finset.univ.filter fun p : Nat.Partition n => p.parts.card = 3).image f).card
      ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_le_card hsub
    _ = n * n := by simp

end Arxiv.«2408.13346»
