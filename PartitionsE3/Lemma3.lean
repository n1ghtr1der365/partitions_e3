module

public import PartitionsE3.Defs

@[expose] public section

namespace Arxiv.«2408.13346»

open Finset Multiset

/-- Every subset of `S10` has sum at most `60`. -/
lemma sum_le_60_of_subset_S10 {A : Finset ℕ} (hA : A ⊆ S10) : A.sum id ≤ 60 := by
  have hS : S10.sum id = 60 := by decide
  calc A.sum id ≤ S10.sum id := Finset.sum_le_sum_of_subset hA
    _ = 60 := hS

/-- Every element of `S10` is positive. -/
lemma pos_of_mem_S10 {x : ℕ} (hx : x ∈ S10) : 0 < x := by
  have h : ∀ y ∈ S10, 0 < y := by decide
  exact h x hx

/-- For a nodup multiset `s`, `(s.toFinset ∩ S10).val = s.filter (· ∈ S10)`. -/
lemma inter_S10_val_eq_filter {s : Multiset ℕ} (hnod : s.Nodup) :
    (s.toFinset ∩ S10).val = s.filter (· ∈ S10) := by
  refine (Multiset.Nodup.ext (s.toFinset ∩ S10).nodup (hnod.filter _)).mpr fun x => ?_
  simp [Finset.mem_val, Multiset.mem_filter]

/-- Decomposition of distinct-part partitions of `n` (with `n ≥ 60`) by their intersection with `S10`. -/
lemma card_distincts_filter_inter_S10 {n : ℕ} (hn : 60 ≤ n)
    (P : Finset ℕ → Prop) [DecidablePred P] :
    ((Nat.Partition.distincts n).filter fun p => P (p.parts.toFinset ∩ S10)).card =
      ∑ A ∈ S10.powerset.filter P, G_S (n - A.sum id) := by
  unfold G_S
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun p hp =>
      let A := p.parts.toFinset ∩ S10
      let hnod : p.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      ⟨A, {
        parts := p.parts.filter (· ∉ S10)
        parts_pos := fun {x} hx => p.parts_pos (Multiset.mem_of_mem_filter hx)
        parts_sum := by
          have hsplit : p.parts = p.parts.filter (· ∈ S10) + p.parts.filter (· ∉ S10) :=
            (Multiset.filter_add_not (· ∈ S10) p.parts).symm
          have hsum := congrArg Multiset.sum hsplit
          rw [p.parts_sum, Multiset.sum_add] at hsum
          have hA_eq : A.val = p.parts.filter (· ∈ S10) := inter_S10_val_eq_filter hnod
          have hAsum : A.sum id = (p.parts.filter (· ∈ S10)).sum := by
            change (A.val.map id).sum = _
            rw [Multiset.map_id, hA_eq]
          omega
      }⟩)
    ?_ ?_ ?_
  · intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hnod : p.parts.Nodup := (Finset.mem_filter.mp hp1.1).2
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hp1.2⟩, ?_⟩
    simp only [distAvoidS10, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hnod.filter _, fun x hx => (Multiset.mem_filter.mp hx).2⟩
  · intro p hp q hq heq
    have hnodp : p.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hnodq : q.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hA : p.parts.toFinset ∩ S10 = q.parts.toFinset ∩ S10 := congrArg Sigma.fst heq
    have hfilt_in : p.parts.filter (· ∈ S10) = q.parts.filter (· ∈ S10) := by
      rw [← inter_S10_val_eq_filter hnodp, ← inter_S10_val_eq_filter hnodq, hA]
    have hfilt_out : p.parts.filter (· ∉ S10) = q.parts.filter (· ∉ S10) := by
      have hsnd_parts : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {p₁ : Nat.Partition m₁} {p₂ : Nat.Partition m₂},
          HEq p₁ p₂ → p₁.parts = p₂.parts := by
        rintro m _ rfl p₁ p₂ h
        exact congrArg Nat.Partition.parts (eq_of_heq h)
      exact hsnd_parts (congrArg (fun X : Finset ℕ => n - X.sum id) hA) (Sigma.mk.inj heq).2
    ext x
    have hsp := (Multiset.filter_add_not (· ∈ S10) p.parts).symm
    have hsq := (Multiset.filter_add_not (· ∈ S10) q.parts).symm
    have : p.parts = q.parts := by rw [hsp, hsq, hfilt_in, hfilt_out]
    rw [this]
  · intro ⟨A, r⟩ hAr
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hAr
    rcases hAr with ⟨⟨hAS, hPA⟩, hr⟩
    rw [distAvoidS10, Finset.mem_filter, Nat.Partition.distincts, Finset.mem_filter] at hr
    rcases hr with ⟨⟨_, hnodr⟩, hravoid⟩
    have hAsum_le : A.sum id ≤ n := le_trans (sum_le_60_of_subset_S10 hAS) hn
    let p : Nat.Partition n := {
      parts := A.val + r.parts
      parts_pos := fun {x} hx => by
        rw [Multiset.mem_add] at hx
        rcases hx with hxA | hxr
        · exact pos_of_mem_S10 (hAS (Finset.mem_val.mp hxA))
        · exact r.parts_pos hxr
      parts_sum := by
        rw [Multiset.sum_add]
        have hAsum : A.val.sum = A.sum id := by
          change A.val.sum = (A.val.map id).sum; rw [Multiset.map_id]
        rw [hAsum, r.parts_sum]
        omega
    }
    have hnodp : p.parts.Nodup := by
      rw [Multiset.nodup_add]
      exact ⟨A.nodup, hnodr, Multiset.disjoint_left.mpr fun hxA hxr =>
        hravoid _ hxr (hAS (Finset.mem_val.mp hxA))⟩
    have hinter : p.parts.toFinset ∩ S10 = A := by
      ext x
      simp only [p, Finset.mem_inter, Multiset.mem_toFinset, Multiset.mem_add, Finset.mem_val]
      constructor
      · rintro ⟨hxA | hxr, hxS⟩
        · exact hxA
        · exact absurd hxS (hravoid x hxr)
      · intro hxA
        exact ⟨Or.inl hxA, hAS hxA⟩
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter, Nat.Partition.distincts, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hnodp⟩, hinter ▸ hPA⟩
    · refine Sigma.ext hinter ?_
      have hout : p.parts.filter (· ∉ S10) = r.parts := by
        simp only [p, Multiset.filter_add]
        have h1 : A.val.filter (· ∉ S10) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro x hx
          exact not_not.mpr (hAS (Finset.mem_val.mp hx))
        have h2 : r.parts.filter (· ∉ S10) = r.parts := by
          rw [Multiset.filter_eq_self]
          exact fun x hx => hravoid x hx
        rw [h1, h2, zero_add]
      -- Show HEq between the constructed partition of `n - (p.parts.toFinset ∩ S10).sum id` and `r`
      have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (p₁ : Nat.Partition m₁) (p₂ : Nat.Partition m₂),
          p₁.parts = p₂.parts → HEq p₁ p₂ := by
        rintro m _ rfl p₁ p₂ hparts
        exact heq_of_eq (Nat.Partition.ext hparts)
      exact hcast _ _ (congrArg (fun X : Finset ℕ => n - X.sum id) hinter) _ _ hout

/-- For `n ≥ 60`, `D n = ∑ A ∈ S10.powerset, G_S (n - A.sum id)`. -/
lemma D_eq_sum_G_S {n : ℕ} (hn : 60 ≤ n) :
    D n = ∑ A ∈ S10.powerset, G_S (n - A.sum id) := by
  have h := card_distincts_filter_inter_S10 hn (fun _ => True)
  simpa [D] using h

/-- For `n ≥ 60`, `R_S n = ∑ A ∈ S10.powerset.filter IsGoodSubset, G_S (n - A.sum id)`. -/
lemma R_S_eq_sum_G_S {n : ℕ} (hn : 60 ≤ n) :
    R_S n = ∑ A ∈ S10.powerset.filter IsGoodSubset, G_S (n - A.sum id) :=
  card_distincts_filter_inter_S10 hn IsGoodSubset

/-- **Monotonicity of `G_S`:** for all `m ≥ 19`, `G_S m ≤ G_S (m + 1)`. -/
lemma G_S_mono_step {m : ℕ} (hm : 19 ≤ m) : G_S m ≤ G_S (m + 1) := by
  unfold G_S
  -- Map `p ∈ distAvoidS10 m` by replacing its maximum part `M` with `M + 1`.
  -- First show every `p ∈ distAvoidS10 m` has a part `≥ 13`.
  have hex_ge13 : ∀ p ∈ distAvoidS10 m, ∃ M ∈ p.parts.toFinset, 13 ≤ M := by
    intro p hp
    rw [distAvoidS10, Finset.mem_filter, Nat.Partition.distincts, Finset.mem_filter] at hp
    rcases hp with ⟨⟨_, hnod⟩, havoid⟩
    by_contra hall
    push Not at hall
    have hsub : p.parts.toFinset ⊆ ({7, 11} : Finset ℕ) := by
      intro x hx
      rw [Multiset.mem_toFinset] at hx
      have hpos : 0 < x := p.parts_pos hx
      have hnotS : x ∉ S10 := havoid x hx
      have hlt13 : x < 13 := hall x (Multiset.mem_toFinset.mpr hx)
      have hcase : ∀ y < 13, 0 < y → y ∉ S10 → y ∈ ({7, 11} : Finset ℕ) := by decide
      exact hcase x hlt13 hpos hnotS
    have hsum_le : p.parts.toFinset.sum id ≤ 18 := by
      calc p.parts.toFinset.sum id ≤ ({7, 11} : Finset ℕ).sum id := Finset.sum_le_sum_of_subset hsub
        _ = 18 := by decide
    have hpsum : p.parts.toFinset.sum id = m := by
      change (p.parts.toFinset.val.map id).sum = m
      rw [Multiset.map_id, Multiset.toFinset_val, hnod.dedup]
      exact p.parts_sum
    omega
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
            rw [Multiset.sum_cons]
            omega }
      else Nat.Partition.indiscrete (m + 1))
    ?_ ?_
  · intro p hp
    rw [Finset.mem_coe] at hp ⊢
    obtain ⟨M0, hM0, hM0_ge13⟩ := hex_ge13 p hp
    have hne : p.parts.toFinset.Nonempty := ⟨M0, hM0⟩
    simp only [hne, ↓reduceDIte]
    set M := p.parts.toFinset.max' hne
    have hM_ge13 : 13 ≤ M := le_trans hM0_ge13 (Finset.le_max' _ M0 hM0)
    have hnod : p.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have havoid : ∀ x ∈ p.parts, x ∉ S10 := (Finset.mem_filter.mp hp).2
    simp only [distAvoidS10, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [Multiset.nodup_cons]
      refine ⟨fun hmem => ?_, hnod.erase M⟩
      have hle : M + 1 ≤ M := Finset.le_max' _ (M + 1)
        (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hmem))
      omega
    · intro x hx
      rw [Multiset.mem_cons] at hx
      rcases hx with rfl | hx'
      · intro hS
        have hle12 : ∀ y ∈ S10, y ≤ 12 := by decide
        have := hle12 (M + 1) hS
        omega
      · exact havoid x (Multiset.mem_of_mem_erase hx')
  · intro p hp q hq heq
    rw [Finset.mem_coe] at hp hq
    obtain ⟨Mp0, hMp0, _⟩ := hex_ge13 p hp
    obtain ⟨Mq0, hMq0, _⟩ := hex_ge13 q hq
    have hnep : p.parts.toFinset.Nonempty := ⟨Mp0, hMp0⟩
    have hneq : q.parts.toFinset.Nonempty := ⟨Mq0, hMq0⟩
    simp only [hnep, hneq, ↓reduceDIte] at heq
    set Mp := p.parts.toFinset.max' hnep
    set Mq := q.parts.toFinset.max' hneq
    have hparts : (Mp + 1) ::ₘ p.parts.erase Mp = (Mq + 1) ::ₘ q.parts.erase Mq :=
      congrArg Nat.Partition.parts heq
    -- Both sides have unique max element `Mp + 1` and `Mq + 1`!
    have hMp_le_Mq : Mp + 1 ≤ Mq + 1 := by
      have hmem : Mp + 1 ∈ (Mq + 1) ::ₘ q.parts.erase Mq := hparts ▸ Multiset.mem_cons_self _ _
      rw [Multiset.mem_cons] at hmem
      rcases hmem with h | h
      · omega
      · have := Finset.le_max' _ (Mp + 1) (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h))
        omega
    have hMq_le_Mp : Mq + 1 ≤ Mp + 1 := by
      have hmem : Mq + 1 ∈ (Mp + 1) ::ₘ p.parts.erase Mp := hparts.symm ▸ Multiset.mem_cons_self _ _
      rw [Multiset.mem_cons] at hmem
      rcases hmem with h | h
      · omega
      · have := Finset.le_max' _ (Mq + 1) (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h))
        omega
    have hM_eq : Mp = Mq := by omega
    rw [hM_eq] at hparts
    have herase : p.parts.erase Mq = q.parts.erase Mq := Multiset.cons_inj_right (Mq + 1) |>.mp hparts
    have hMp_mem : Mq ∈ p.parts := hM_eq ▸ Multiset.mem_toFinset.mp (Finset.max'_mem _ hnep)
    have hMq_mem : Mq ∈ q.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hneq)
    exact Nat.Partition.ext (by rw [← Multiset.cons_erase hMp_mem, herase, Multiset.cons_erase hMq_mem])

/-- `G_S m ≤ G_S k` for `19 ≤ m ≤ k`. -/
lemma G_S_mono_of_ge19 {m k : ℕ} (hm : 19 ≤ m) (hmk : m ≤ k) : G_S m ≤ G_S k := by
  induction hmk with
  | refl => exact le_rfl
  | step h ih => exact le_trans ih (G_S_mono_step (le_trans hm h))

/-- `G_S k ≤ 2` for all `k ≤ 19`. -/
lemma G_S_le_two_of_le19 {k : ℕ} (hk : k ≤ 19) : G_S k ≤ 2 := by
  let U19 : Finset ℕ := {7, 11, 13, 14, 15, 16, 17, 18, 19}
  have hcard_le : ∀ j ∈ Finset.range 20, (U19.powerset.filter fun A => A.sum id = j).card ≤ 2 := by
    decide +kernel
  have hinj : (distAvoidS10 k).card ≤ (U19.powerset.filter fun A => A.sum id = k).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.parts.toFinset) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      rw [distAvoidS10, Finset.mem_filter, Nat.Partition.distincts, Finset.mem_filter] at hp
      rcases hp with ⟨⟨_, hnod⟩, havoid⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Multiset.mem_toFinset] at hx
        have hpos : 0 < x := p.parts_pos hx
        have hle_k : x ≤ k := by
          have := Multiset.le_sum_of_mem hx
          rw [p.parts_sum] at this; exact this
        have hnotS : x ∉ S10 := havoid x hx
        have hcheck : ∀ y ≤ 19, 0 < y → y ∉ S10 → y ∈ U19 := by decide
        exact hcheck x (le_trans hle_k hk) hpos hnotS
      · change (p.parts.toFinset.val.map id).sum = k
        rw [Multiset.map_id, Multiset.toFinset_val, hnod.dedup]
        exact p.parts_sum
    · intro p hp q hq heq
      rw [Finset.mem_coe] at hp hq
      dsimp only at heq
      have hnodp : p.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hnodq : q.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      apply Nat.Partition.ext
      rw [← hnodp.dedup, ← hnodq.dedup, ← Multiset.toFinset_val, ← Multiset.toFinset_val, heq]
  exact le_trans hinj (hcard_le k (Finset.mem_range.mpr (by omega)))

/-- `2 ≤ G_S 20` (witnessed by `{20}` and `{7, 13}`). -/
lemma two_le_G_S_20 : 2 ≤ G_S 20 := by
  let p1 : Nat.Partition 20 := {
    parts := {20}
    parts_pos := by simp
    parts_sum := by simp
  }
  let p2 : Nat.Partition 20 := {
    parts := 7 ::ₘ 13 ::ₘ 0
    parts_pos := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
    parts_sum := by simp
  }
  have hp1 : p1 ∈ distAvoidS10 20 := by
    rw [distAvoidS10, Finset.mem_filter, Nat.Partition.distincts, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, by simp [p1]⟩, ?_⟩
    intro x hx; simp [p1] at hx; subst hx; decide
  have hp2 : p2 ∈ distAvoidS10 20 := by
    rw [distAvoidS10, Finset.mem_filter, Nat.Partition.distincts, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, by simp [p2]⟩, ?_⟩
    intro x hx; simp [p2] at hx; rcases hx with rfl | rfl <;> decide
  have hne : p1 ≠ p2 := by
    intro h
    have hcard := congrArg (fun p : Nat.Partition 20 => p.parts.card) h
    simp [p1, p2] at hcard
  have hsub : ({p1, p2} : Finset (Nat.Partition 20)) ⊆ distAvoidS10 20 := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  calc 2 = ({p1, p2} : Finset (Nat.Partition 20)).card := by simp [hne]
    _ ≤ (distAvoidS10 20).card := Finset.card_le_card hsub

/-- **Global monotonicity:** for all `m ≥ 20` and `k ≤ m`, `G_S k ≤ G_S m`. -/
lemma G_S_le_of_le {k m : ℕ} (hm : 20 ≤ m) (hkm : k ≤ m) : G_S k ≤ G_S m := by
  by_cases hk : k ≤ 19
  · exact le_trans (G_S_le_two_of_le19 hk) (le_trans two_le_G_S_20 (G_S_mono_of_ge19 (by norm_num) hm))
  · exact G_S_mono_of_ge19 (by omega) hkm

/-- Direct Abel summation identity on `0..N`. -/
lemma abel_sum_eq (N : ℕ) (c : ℕ → ℤ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (N + 1), c k * f k =
      (∑ k ∈ Finset.range (N + 1), c k) * f N +
        ∑ j ∈ Finset.range N, (∑ k ∈ Finset.range (j + 1), c k) * (f j - f (j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => _ * _)]
    rw [Finset.sum_range_succ c (N + 1)]
    ring

/-- **Abel summation for non-negativity:**
if `f : ℕ → ℕ` is antitone on `0..N` and all prefix sums of `c : ℕ → ℤ` on `0..N` are `≥ 0`,
then `0 ≤ ∑ k ∈ range (N + 1), c k * f k`. -/
lemma abel_sum_nonneg (N : ℕ) (c : ℕ → ℤ) (f : ℕ → ℕ)
    (hanti : ∀ j < N, f (j + 1) ≤ f j)
    (hpref : ∀ j ≤ N, 0 ≤ ∑ k ∈ Finset.range (j + 1), c k) :
    0 ≤ ∑ k ∈ Finset.range (N + 1), c k * (f k : ℤ) := by
  rw [abel_sum_eq N c (fun k => (f k : ℤ))]
  apply add_nonneg
  · exact mul_nonneg (hpref N le_rfl) (Nat.cast_nonneg _)
  · apply Finset.sum_nonneg
    intro j hj
    have hjlt : j < N := Finset.mem_range.mp hj
    have hdiff : 0 ≤ (f j : ℤ) - (f (j + 1) : ℤ) := by
      have := hanti j hjlt; omega
    exact mul_nonneg (hpref j (le_of_lt hjlt)) hdiff

/-- The 17 forbidden 4-tuples `(a, b, c, d)` inside `S10` with `a * d = b * c`. -/
def badQuads : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 2, 3, 6), (1, 2, 4, 8), (1, 2, 5, 10), (1, 2, 6, 12), (1, 3, 4, 12),
   (2, 3, 4, 6), (2, 3, 6, 9), (2, 3, 8, 12), (2, 4, 5, 10), (2, 4, 6, 12),
   (3, 4, 6, 8), (3, 4, 9, 12), (3, 5, 6, 10), (4, 5, 8, 10), (4, 6, 8, 12),
   (5, 6, 10, 12), (6, 8, 9, 12)]

/-- Fast decidable necessary condition for `IsGoodSubset A` on `A ⊆ S10`. -/
def avoidsBadQuads (A : Finset ℕ) : Bool :=
  badQuads.all fun ⟨a, b, c, d⟩ => !(a ∈ A && b ∈ A && c ∈ A && d ∈ A)

lemma avoidsBadQuads_of_isGoodSubset {A : Finset ℕ} (h : IsGoodSubset A) :
    avoidsBadQuads A = true := by
  have hvalid : badQuads.all (fun ⟨a, b, c, d⟩ =>
      a != b && a != c && a != d && b != c && b != d && c != d && a * d == b * c) = true := by
    decide
  rw [avoidsBadQuads, List.all_eq_true]
  intro ⟨a, b, c, d⟩ hmem
  have hv := List.all_eq_true.mp hvalid (a, b, c, d) hmem
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hv
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  exact h a ha d hd b hb c hc hv.1.1.1.1.2 hv.1.1.1.1.1.1 hv.1.1.1.1.1.2
    (Ne.symm hv.1.1.2) (Ne.symm hv.1.2) hv.1.1.1.2 hv.2

/-- Fast histogram over all 1024 subsets of `S10` by sum. -/
def s10AllCnt (k : ℕ) : ℕ :=
  (S10.powerset.filter fun A => A.sum id = k).card

/-- Fast histogram over subsets of `S10` avoiding `badQuads` by sum. -/
def s10GoodCnt (k : ℕ) : ℕ :=
  (S10.powerset.filter fun A => avoidsBadQuads A = true ∧ A.sum id = k).card

/-- Grouping `D n` by sum `k ∈ 0..60`. -/
lemma D_eq_sum_s10AllCnt {n : ℕ} (hn : 60 ≤ n) :
    D n = ∑ k ∈ Finset.range 61, s10AllCnt k * G_S (n - k) := by
  rw [D_eq_sum_G_S hn]
  have hmap : ∀ A ∈ S10.powerset, A.sum id ∈ Finset.range 61 := fun A hA =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (sum_le_60_of_subset_S10 (Finset.mem_powerset.mp hA)))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]]
  rw [Finset.sum_const, smul_eq_mul, s10AllCnt]

/-- Upper bound on `R_S n` grouped by sum `k ∈ 0..60`. -/
lemma R_S_le_sum_s10GoodCnt {n : ℕ} (hn : 60 ≤ n) :
    R_S n ≤ ∑ k ∈ Finset.range 61, s10GoodCnt k * G_S (n - k) := by
  rw [R_S_eq_sum_G_S hn]
  have hsub : S10.powerset.filter IsGoodSubset ⊆
      S10.powerset.filter (fun A => avoidsBadQuads A = true) := by
    intro A hA
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, avoidsBadQuads_of_isGoodSubset hA.2⟩
  calc ∑ A ∈ S10.powerset.filter IsGoodSubset, G_S (n - A.sum id)
      ≤ ∑ A ∈ S10.powerset.filter (fun A => avoidsBadQuads A = true), G_S (n - A.sum id) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ k ∈ Finset.range 61, s10GoodCnt k * G_S (n - k) := by
        have hmap : ∀ A ∈ S10.powerset.filter (fun A => avoidsBadQuads A = true),
            A.sum id ∈ Finset.range 61 := fun A hA =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le
            (sum_le_60_of_subset_S10 (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)))
        rw [← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hf : (S10.powerset.filter (fun A => avoidsBadQuads A = true)).filter
            (fun A => A.sum id = k) =
            S10.powerset.filter (fun A => avoidsBadQuads A = true ∧ A.sum id = k) := by
          ext A; simp [and_assoc]
        rw [hf, Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2.2]]
        rw [Finset.sum_const, smul_eq_mul, s10GoodCnt]

/-- Prefix-sum check for the Abel summation weights on `0..62`. -/
def abelWeight (k : ℕ) : ℤ :=
  (if 2 ≤ k then (s10AllCnt (k - 2) : ℤ) else 0)
    - (if k ≤ 60 then (s10GoodCnt k : ℤ) else 0)
    + (if k = 0 then 38 else 0)
    - (if k = 50 then 430 else 0)

lemma abelWeight_pref_nonneg :
    ∀ j ∈ Finset.range 63, 0 ≤ ∑ k ∈ Finset.range (j + 1), abelWeight k := by
  decide +kernel

/-- **Lemma 3 (Part A):** For all `n ≥ 82`, `R_S n + 430 * G_S (n - 50) ≤ D (n - 2) + 38 * G_S n`. -/
lemma RS_add_430_le_D_add_38 {n : ℕ} (hn : 82 ≤ n) :
    R_S n + 430 * G_S (n - 50) ≤ D (n - 2) + 38 * G_S n := by
  have habel := abel_sum_nonneg 62 abelWeight (fun k => G_S (n - k))
    (fun j hj => G_S_le_of_le (by omega) (by omega))
    (fun j hj => abelWeight_pref_nonneg j (Finset.mem_range.mpr (by omega)))
  -- Expand `∑ k ∈ range 63, abelWeight k * G_S (n - k)` into the 4 sums!
  have hexp : ∑ k ∈ Finset.range 63, abelWeight k * (G_S (n - k) : ℤ) =
      (D (n - 2) : ℤ) - (∑ k ∈ Finset.range 61, (s10GoodCnt k : ℤ) * (G_S (n - k) : ℤ))
        + 38 * (G_S n : ℤ) - 430 * (G_S (n - 50) : ℤ) := by
    have hD : (D (n - 2) : ℤ) =
        ∑ k ∈ Finset.range 63, (if 2 ≤ k then (s10AllCnt (k - 2) : ℤ) else 0) * (G_S (n - k) : ℤ) := by
      rw [D_eq_sum_s10AllCnt (by omega)]
      push_cast
      rw [show (63 : ℕ) = 2 + 61 from rfl, Finset.sum_range_add]
      have h01 : ∑ k ∈ Finset.range 2,
          (if 2 ≤ k then (s10AllCnt (k - 2) : ℤ) else 0) * (G_S (n - k) : ℤ) = 0 := by
        simp [Finset.sum_range_succ]
      rw [h01, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hge : 2 ≤ 2 + k := by omega
      have hsub1 : 2 + k - 2 = k := by omega
      have hsub2 : n - (2 + k) = n - 2 - k := by omega
      simp [hge, hsub1, hsub2]
    have hG : ∑ k ∈ Finset.range 63,
        (if k ≤ 60 then (s10GoodCnt k : ℤ) else 0) * (G_S (n - k) : ℤ) =
        ∑ k ∈ Finset.range 61, (s10GoodCnt k : ℤ) * (G_S (n - k) : ℤ) := by
      rw [show (63 : ℕ) = 61 + 2 from rfl, Finset.sum_range_add]
      have htail : ∑ k ∈ Finset.range 2,
          (if 61 + k ≤ 60 then (s10GoodCnt (61 + k) : ℤ) else 0) * (G_S (n - (61 + k)) : ℤ) = 0 := by
        simp [Finset.sum_range_succ]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ 60 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [hle]
    have h38 : ∑ k ∈ Finset.range 63, (if k = 0 then (38 : ℤ) else 0) * (G_S (n - k) : ℤ) =
        38 * (G_S n : ℤ) := by
      simp [Finset.sum_ite_eq']
    have h430 : ∑ k ∈ Finset.range 63, (if k = 50 then (430 : ℤ) else 0) * (G_S (n - k) : ℤ) =
        430 * (G_S (n - 50) : ℤ) := by
      simp [Finset.sum_ite_eq']
    simp only [abelWeight, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← hD, hG, h38, h430]
  rw [hexp] at habel
  have hRS : (R_S n : ℤ) ≤ ∑ k ∈ Finset.range 61, (s10GoodCnt k : ℤ) * (G_S (n - k) : ℤ) := by
    have := R_S_le_sum_s10GoodCnt (by omega : 60 ≤ n)
    exact_mod_cast this
  omega

/-- `D (n - 50) ≤ 1024 * G_S (n - 50)` for `n ≥ 110`. -/
lemma D_le_1024_G_S {m : ℕ} (hm : 60 ≤ m) : D m ≤ 1024 * G_S m := by
  rw [D_eq_sum_G_S hm]
  calc ∑ A ∈ S10.powerset, G_S (m - A.sum id)
      ≤ ∑ _A ∈ S10.powerset, G_S m :=
        Finset.sum_le_sum fun A _ => G_S_le_of_le (by omega) (Nat.sub_le m _)
    _ = S10.powerset.card * G_S m := by rw [Finset.sum_const, smul_eq_mul]
    _ = 1024 * G_S m := by
        have hcard : S10.powerset.card = 1024 := by
          rw [Finset.card_powerset]
          have : S10.card = 10 := by decide
          rw [this]; norm_num
        rw [hcard]

/-- `887 * G_S n ≤ D (n + 42)` for `n ≥ 20`. -/
lemma mul_887_G_S_le_D {n : ℕ} (hn : 20 ≤ n) : 887 * G_S n ≤ D (n + 42) := by
  rw [D_eq_sum_G_S (by omega)]
  have hsub : S10.powerset.filter (fun A => A.sum id ≤ 42) ⊆ S10.powerset := Finset.filter_subset _ _
  have hcard : (S10.powerset.filter (fun A => A.sum id ≤ 42)).card = 887 := by decide +kernel
  calc 887 * G_S n
      = (S10.powerset.filter (fun A => A.sum id ≤ 42)).card * G_S n := by rw [hcard]
    _ = ∑ _A ∈ S10.powerset.filter (fun A => A.sum id ≤ 42), G_S n := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ A ∈ S10.powerset.filter (fun A => A.sum id ≤ 42), G_S (n + 42 - A.sum id) :=
        Finset.sum_le_sum fun A hA => by
          have hle : A.sum id ≤ 42 := (Finset.mem_filter.mp hA).2
          exact G_S_le_of_le (by omega) (by omega)
    _ ≤ ∑ A ∈ S10.powerset, G_S (n + 42 - A.sum id) := Finset.sum_le_sum_of_subset hsub

/-- **Lemma 3 (Main):** For all `n ≥ 110`,
`1024 * 887 * R_S n + 430 * 887 * D (n - 50) ≤ 1024 * 887 * D (n - 2) + 38 * 1024 * D (n + 42)`
Wait: careful with sign! From `R_S n + 430 * G_S (n - 50) ≤ D (n - 2) + 38 * G_S n`,
multiplying by `1024 * 887`:
`1024 * 887 * R_S n + 430 * 887 * D (n - 50) ≤ 1024 * 887 * R_S n + 430 * 887 * (1024 * G_S (n - 50))`
`≤ 1024 * 887 * D (n - 2) + 38 * 1024 * (887 * G_S n) ≤ 1024 * 887 * D (n - 2) + 38 * 1024 * D (n + 42)`. -/
theorem lemma3_main {n : ℕ} (hn : 110 ≤ n) :
    1024 * 887 * R_S n + 430 * 887 * D (n - 50) ≤
      1024 * 887 * D (n - 2) + 38 * 1024 * D (n + 42) := by
  have h1 := RS_add_430_le_D_add_38 (by omega : 82 ≤ n)
  have h2 := D_le_1024_G_S (by omega : 60 ≤ n - 50)
  have h3 := mul_887_G_S_le_D (by omega : 20 ≤ n)
  nlinarith

end Arxiv.«2408.13346»

