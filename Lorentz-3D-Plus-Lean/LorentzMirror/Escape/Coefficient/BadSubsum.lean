import LorentzMirror.Escape.Coefficient.RawBridgeLaw

open Finset

namespace LorentzMirror.Escape.Coefficient

noncomputable section

private abbrev SplitClosed {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) :=
  {v : Fin n → ℤ // wordTotal (leftWord e v) = 0 ∧ wordTotal (rightWord e v) = 0}

private def splitClosedEquiv {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) :
    {v : ClosedRunWord n // wordTotal (leftWord e v.val) = 0} ≃ SplitClosed e where
  toFun u := ⟨u.val.val,u.property,by
    have h := wordTotal_split e u.val.val
    rw [u.val.property,u.property,zero_add] at h
    exact h.symm⟩
  invFun u := ⟨⟨u.val,by rw [wordTotal_split e,u.property.1,u.property.2,zero_add]⟩,u.property.1⟩
  left_inv u := Subtype.ext (Subtype.ext rfl)
  right_inv u := Subtype.ext rfl

/-- Mass of a closed word whose restriction to a nonempty mask also closes.
Its nonempty complement supplies the second atom factor. -/
theorem closedWord_badMask_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {n : ℕ}
    (P : Finset (Fin n)) (hP : 0 < P.card) (hPc : 0 < Pᶜ.card) :
    (∑' v : ClosedRunWord n,
      if wordTotal (leftWord (maskIndexEquiv P) v.val) = 0 then wordMass t v.val else 0) ≤
      (t/2)^2 := by
  classical
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero hPc.ne'
  let e : Fin (a+1) ⊕ Fin (b+1) ≃ Fin n :=
    (Equiv.sumCongr (finCongr ha.symm) (finCongr hb.symm)).trans (maskIndexEquiv P)
  have he (v : Fin n → ℤ) : wordTotal (leftWord e v) = wordTotal (leftWord (maskIndexEquiv P) v) := by
    exact Equiv.sum_comp (finCongr ha.symm) (leftWord (maskIndexEquiv P) v)
  simp_rw [← he]
  let S := {v : ClosedRunWord n | wordTotal (leftWord e v.val) = 0}
  have hh : (∑' v : ClosedRunWord n,
      if wordTotal (leftWord e v.val) = 0 then wordMass t v.val else 0) =
      ∑' u : SplitClosed e, wordMass t u.val := by
    calc
      _ = ∑' v : S, wordMass t v.val.val := by
        simpa only [S,Set.indicator,Set.mem_setOf_eq] using
          (tsum_subtype S (fun v => wordMass t v.val)).symm
      _ = _ := (splitClosedEquiv e).tsum_eq (fun u => wordMass t u.val)
  rw [hh]
  exact closedWord_separateMass_le ht ht1 e

private theorem split_offset_eq {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {a b n : ℕ}
    (e : Fin (a+1) ⊕ Fin b ≃ Fin (n+2)) :
    (∑' v : OffsetRunWord (n+1),
      if wordTotal (leftWord e v.1.val) = 0 then wordMass t v.1.val else 0) =
    ∑' u : SplitClosed e,
      ∑ _ : Fin (if 0 < u.val 0 then (u.val 0).natAbs else 0), wordMass t u.val := by
  classical
  let S := {u : ClosedRunWord (n+2) | wordTotal (leftWord e u.val) = 0}
  let G := fun u : ClosedRunWord (n+2) => ∑ _ : Fin (OffsetCount u), wordMass t u.val
  let F := fun v : OffsetRunWord (n+1) =>
    if wordTotal (leftWord e v.1.val) = 0 then wordMass t v.1.val else 0
  have hs : Summable F := Summable.of_nonneg_of_le
    (fun x => by dsimp [F]; split; exact wordMass_nonneg ht.le ht1 _; exact le_rfl)
    (fun x => by dsimp [F]; split; exact le_rfl; exact wordMass_nonneg ht.le ht1 _)
    (offsetRunWord_mass_hasSum ht ht1 n).summable
  change (∑' v, F v) = _
  rw [hs.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  calc
    _ = ∑' u : ClosedRunWord (n+2), S.indicator G u := by
      apply tsum_congr
      intro u
      by_cases h : wordTotal (leftWord e u.val) = 0
      · simp [F,G,S,tsum_fintype,Set.indicator,h]
      · simp [F,G,S,tsum_fintype,Set.indicator,h]
    _ = ∑' u : S, G u.val := (tsum_subtype S G).symm
    _ = _ := (splitClosedEquiv e).tsum_eq (fun z => ∑ _ : Fin (if 0 < z.val 0 then (z.val 0).natAbs else 0),
      wordMass t z.val)

/-- With the first run inside the mask, use its offset moment in that
block and an independent atom for the complementary block. -/
theorem offsetRunWord_badMask_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {n : ℕ}
    (P : Finset (Fin (n+2))) (h0 : 0 ∈ P) (hPc : 0 < Pᶜ.card) :
    (∑' v : OffsetRunWord (n+1),
      if wordTotal (leftWord (maskIndexEquiv P) v.1.val) = 0 then wordMass t v.1.val else 0) ≤
      t/8 := by
  classical
  have hP : 0 < P.card := card_pos.mpr ⟨0,h0⟩
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero hPc.ne'
  let j := (P.orderIsoOfFin ha).symm ⟨0,h0⟩
  let hL : Fin (a+1) ≃ Fin P.card := (Equiv.swap 0 j).trans (finCongr ha.symm)
  let e : Fin (a+1) ⊕ Fin (b+1) ≃ Fin (n+2) :=
    (Equiv.sumCongr hL (finCongr hb.symm)).trans (maskIndexEquiv P)
  have h0' : e (.inl 0) = 0 := by
    change maskIndexEquiv P (.inl (finCongr ha.symm (Equiv.swap 0 j 0))) = 0
    rw [Equiv.swap_apply_left,maskIndex_left]
    have he := congrArg Subtype.val ((P.orderIsoOfFin ha).apply_symm_apply ⟨0,h0⟩)
    have he' : (P.orderIsoOfFin rfl (finCongr ha.symm j)).val = (P.orderIsoOfFin ha j).val := by
      rfl
    exact he'.trans he
  have he (v : Fin (n+2) → ℤ) : wordTotal (leftWord e v) = wordTotal (leftWord (maskIndexEquiv P) v) :=
    Equiv.sum_comp hL (leftWord (maskIndexEquiv P) v)
  simp_rw [← he]
  rw [split_offset_eq ht ht1 e]
  cases a with
  | zero =>
    have hz (u : SplitClosed e) : u.val 0 = 0 := by
      have he := u.property.1
      simpa [wordTotal,leftWord,h0'] using he
    have hzero (u : SplitClosed e) :
        (∑ _ : Fin (if 0 < u.val 0 then (u.val 0).natAbs else 0), wordMass t u.val) = 0 := by
      have h : (if 0 < u.val 0 then (u.val 0).natAbs else 0) = 0 := by rw [hz]; simp
      rw [h]
      simp
    simp_rw [hzero,tsum_zero]
    positivity
  | succ a => exact closedWord_separateOffsetMass_le ht ht1 e h0'

theorem left_right_word_mask {n : ℕ} (P : Finset (Fin n)) (u : Fin n → ℤ) :
    wordTotal (leftWord (maskIndexEquiv Pᶜ) u) =
      wordTotal (rightWord (maskIndexEquiv P) u) := by
  rw [leftWord_mask_total]
  have h := wordTotal_split (maskIndexEquiv P) u
  rw [leftWord_mask_total] at h
  have he : wordTotal u = (∑ i ∈ P, u i) + ∑ i ∈ Pᶜ, u i := by
    rw [sum_add_sum_compl]
    rfl
  omega

/-- The bound applies even when the marked first run belongs to the
complementary mask. -/
theorem offsetRunWord_badMask_le_any {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {n : ℕ}
    (P : Finset (Fin (n+2))) (hP : 0 < P.card) (hPc : 0 < Pᶜ.card) :
    (∑' v : OffsetRunWord (n+1),
      if wordTotal (leftWord (maskIndexEquiv P) v.1.val) = 0 then wordMass t v.1.val else 0) ≤
      t/8 := by
  classical
  by_cases h0 : 0 ∈ P
  · exact offsetRunWord_badMask_le ht ht1 P h0 hPc
  · have he (u : ClosedRunWord (n+2)) :
        wordTotal (leftWord (maskIndexEquiv P) u.val) = 0 ↔
          wordTotal (leftWord (maskIndexEquiv Pᶜ) u.val) = 0 := by
      have h := wordTotal_split (maskIndexEquiv P) u.val
      rw [u.property,← left_right_word_mask] at h
      omega
    simp_rw [he]
    exact offsetRunWord_badMask_le ht ht1 Pᶜ (mem_compl.mpr h0) (by simpa using hP)

end

end LorentzMirror.Escape.Coefficient
