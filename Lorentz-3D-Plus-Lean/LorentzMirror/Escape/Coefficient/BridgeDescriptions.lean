import LorentzMirror.Escape.Coefficient.SignedCompositions
import LorentzMirror.Escape.Coefficient.RawBridgeLaw

open Finset

namespace LorentzMirror.Escape.Coefficient

noncomputable section

abbrev NonzeroClosed (n : ℕ) := {u : Fin n → ℤ // wordTotal u = 0 ∧ ∀ j, u j ≠ 0}

def signMask {n : ℕ} (u : Fin n → ℤ) : Finset (Fin n) :=
  univ.filter fun j => 0 < u j

private theorem signMask_mem {n : ℕ} (u : Fin n → ℤ) (j : Fin n) :
    j ∈ signMask u ↔ 0 < u j := by simp [signMask]

abbrev MaskData (n : ℕ) := Σ P : Finset (Fin n), Σ m : ℕ, SignedFiber (maskIndexEquiv P) (m+1)

private theorem signedFiber_signMask {n m : ℕ} (P : Finset (Fin n))
    (u : SignedFiber (maskIndexEquiv P) m) : signMask u.val = P := by
  ext a
  rw [signMask_mem]
  obtain ⟨j,rfl⟩ := (maskIndexEquiv P).surjective a
  cases j with
  | inl j => exact iff_of_true (u.property.2.2.1 j) (maskIndex_left_mem P j)
  | inr j => exact iff_of_false (not_lt_of_ge (u.property.2.2.2 j).le) (maskIndex_right_notMem P j)

private def maskToWord {n : ℕ} (b : MaskData n) : NonzeroClosed n :=
  ⟨b.2.2.val,by
    have u := b.2.2.property
    rw [wordTotal_split (maskIndexEquiv b.1),u.1,u.2.1,add_neg_cancel],by
    intro a
    obtain ⟨j,rfl⟩ := (maskIndexEquiv b.1).surjective a
    cases j with
    | inl j => exact (b.2.2.property.2.2.1 j).ne'
    | inr j => exact (b.2.2.property.2.2.2 j).ne⟩

@[simp] private theorem maskToWord_val {n : ℕ} (b : MaskData n) :
    (maskToWord b).val = b.2.2.val := rfl

private theorem maskToWord_inj (n : ℕ) : Function.Injective (maskToWord (n := n)) := by
  rintro ⟨P,m,u⟩ ⟨Q,k,v⟩ h
  have he : u.val = v.val := congrArg Subtype.val h
  have hPQ : P = Q := (signedFiber_signMask P u).symm.trans
    ((congrArg signMask he).trans (signedFiber_signMask Q v))
  subst Q
  have hm := u.property.1
  rw [he,v.property.1] at hm
  have hmk : m = k := by exact_mod_cast Nat.succ_inj.mp (by exact_mod_cast hm : k+1 = m+1) |>.symm
  subst k
  have huv : u = v := Subtype.ext he
  subst v
  rfl

private theorem maskToWord_surj (n : ℕ) : Function.Surjective (maskToWord (n := n+2)) := by
  intro u
  let P := signMask u.val
  let e := maskIndexEquiv P
  have hl (j : Fin P.card) : 0 < leftWord e u.val j :=
    (signMask_mem u.val _).mp (maskIndex_left_mem P j)
  have hr (j : Fin Pᶜ.card) : rightWord e u.val j < 0 := by
    have hm := maskIndex_right_notMem P j
    have he : ¬0 < rightWord e u.val j :=
      fun h => hm ((signMask_mem u.val _).mpr h)
    exact lt_of_le_of_ne (le_of_not_gt he) (u.property.2 _)
  have hP : 0 < P.card := by
    by_contra! hc
    have hneg (j : Fin (n+2)) : u.val j < 0 := by
      have hh : 0 < u.val j → False := by
        intro h
        have := card_pos.mpr ⟨j,(signMask_mem u.val j).mpr h⟩
        change 0 < P.card at this
        omega
      exact lt_of_le_of_ne (le_of_not_gt hh) (u.property.2 j)
    have hsum : (∑ j : Fin (n+2), u.val j) < ∑ _ : Fin (n+2), (0:ℤ) :=
      sum_lt_sum (fun j _ => (hneg j).le) ⟨0,mem_univ _,hneg 0⟩
    change wordTotal u.val < _ at hsum
    simp [u.property.1] at hsum
  let S := wordTotal (leftWord e u.val)
  have hS : 0 < S := by
    change 0 < ∑ j : Fin P.card, leftWord e u.val j
    exact sum_pos (fun j _ => hl j) ⟨⟨0,hP⟩,mem_univ _⟩
  let m := S.toNat-1
  have hm : (m+1 : ℕ) = S.toNat := by
    have hc := Int.toNat_of_nonneg hS.le
    omega
  have hmc : ((m+1 : ℕ) : ℤ) = S := by rw [hm,Int.toNat_of_nonneg hS.le]
  have hrw : wordTotal (rightWord e u.val) = -S := by
    have h := wordTotal_split e u.val
    rw [u.property.1] at h
    change 0 = S + _ at h
    omega
  let hf : SignedFiber (maskIndexEquiv P) (m+1) := ⟨u.val,by
    change S = ((m+1 : ℕ) : ℤ) ∧ wordTotal (rightWord e u.val) = -((m+1 : ℕ) : ℤ) ∧ _
    exact ⟨hmc.symm,hmc.symm ▸ hrw,hl,hr⟩⟩
  exact ⟨⟨P,m,hf⟩,Subtype.ext (by rw [maskToWord_val])⟩

/-- Exact partition of nonzero closing signed words by the sign mask and
their positive composition total. -/
def signedWordMaskEquiv (n : ℕ) : MaskData (n+2) ≃ NonzeroClosed (n+2) :=
  Equiv.ofBijective maskToWord ⟨maskToWord_inj _,maskToWord_surj n⟩

theorem signedWordMaskEquiv_val (n : ℕ) (b : MaskData (n+2)) :
    (signedWordMaskEquiv n b).val = b.2.2.val := maskToWord_val b


private theorem sum_card_mask (l : ℕ) (f : ℕ → ℝ) :
    (∑ P : Finset (Fin l), f P.card) =
      ∑ k ∈ range (l+1), ((l.choose k : ℕ) : ℝ) * f k := by
  classical
  rw [← sum_fiberwise_of_maps_to' (s := (univ : Finset (Finset (Fin l)))) (t := range (l+1))
    (g := Finset.card) (fun P _ => mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using card_le_card (subset_univ P)))) f]
  apply sum_congr rfl
  intro k hk
  have he : ((univ : Finset (Finset (Fin l))).filter fun P => P.card = k) =
      (univ : Finset (Fin l)).powersetCard k := by
    ext P
    simp [mem_powersetCard]
  simp [he,nsmul_eq_mul]

private theorem wordMass_zero_if {n : ℕ} (t : ℝ) (u : Fin n → ℤ) (h : ∃ j, u j = 0) :
    wordMass t u = 0 := by
  obtain ⟨j,hj⟩ := h
  apply prod_eq_zero (mem_univ j)
  simp [signedMass,hj]

set_option maxHeartbeats 600000 in
/-- Repartition a length-weighted closing mass by the sign count and common
positive and negative composition total. -/
theorem bridge_lengthWeight_eq_descriptionSum (t : ℝ) (n : ℕ) (w : ℕ → ℝ)
    (hw : Summable (fun u : ClosedRunWord (n+2) => w (∑ i, (u.val i).natAbs) * wordMass t u.val)) :
    (∑' u : ClosedRunWord (n+2), w (∑ i, (u.val i).natAbs) * wordMass t u.val) =
      ∑ k ∈ range (n+1), ∑' m : ℕ, w (2*(m+1)) *
        ∑ d ∈ closingDescriptions (k+1) (n-k+1) (m+1),
          ((d.2.1.map (fun len => t/2*(1-t)^(len-1))).prod *
            (d.2.2.map (fun len => t/2*(1-t)^(len-1))).prod) := by
  classical
  let F := fun u : NonzeroClosed (n+2) => w (∑ i, (u.val i).natAbs) * wordMass t u.val
  let G := fun b : MaskData (n+2) => w (∑ i, (b.2.2.val i).natAbs) * wordMass t b.2.2.val
  let e₀ (u : NonzeroClosed (n+2)) : ClosedRunWord (n+2) := ⟨u.val,u.property.1⟩
  have hei : Function.Injective e₀ := fun u v h => Subtype.ext (congrArg (fun x : ClosedRunWord (n+2) => x.val) h)
  have hF := hw.comp_injective hei
  change Summable F at hF
  have hG := (signedWordMaskEquiv n).summable_iff.mpr hF
  change Summable G at hG
  have he : (∑' u : ClosedRunWord (n+2), w (∑ i, (u.val i).natAbs) * wordMass t u.val) = ∑' u, F u := by
    let P := {u : ClosedRunWord (n+2) | ∀ j, u.val j ≠ 0}
    let e : {u : ClosedRunWord (n+2) // u ∈ P} ≃ NonzeroClosed (n+2) :=
      { toFun := fun u => ⟨u.val.val,u.val.property,u.property⟩
        invFun := fun u => ⟨⟨u.val,u.property.1⟩,u.property.2⟩ }
    rw [← e.tsum_eq]
    change _ = ∑' u : ↑P, w (∑ i, (u.val.val i).natAbs) * wordMass t u.val.val
    rw [tsum_subtype P (f := fun u : ClosedRunWord (n+2) =>
      w (∑ i, (u.val i).natAbs) * wordMass t u.val)]
    apply tsum_congr
    intro u
    by_cases h : u ∈ P
    · simp [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      rw [wordMass_zero_if t _ (by simpa [P] using h),mul_zero]
  have hs (P : Finset (Fin (n+2))) :
      Summable (fun b : Σ m : ℕ, SignedFiber (maskIndexEquiv P) (m+1) => G ⟨P,b⟩) :=
    hG.comp_injective (fun _ _ he => by cases he; rfl)
  rw [he,← (signedWordMaskEquiv n).tsum_eq F]
  change (∑' b, G b) = _
  rw [hG.tsum_sigma' hs,tsum_fintype]
  have hrow (P : Finset (Fin (n+2))) :
      (∑' b : Σ m : ℕ, SignedFiber (maskIndexEquiv P) (m+1), G ⟨P,b⟩) =
      ∑' m : ℕ, w (2*(m+1)) * (compositionMass t P.card (m+1) * compositionMass t (n+2-P.card) (m+1)) := by
    rw [(hs P).tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    apply tsum_congr
    intro m
    rw [tsum_fintype]
    change (∑ v : SignedFiber (maskIndexEquiv P) (m+1),
      w (∑ j, (v.val j).natAbs) * wordMass t v.val) = _
    simp_rw [signedFiber_abs_total (maskIndexEquiv P) (m+1),← mul_sum,signedFiber_mass_sum]
    have hcard : Pᶜ.card = n+2-P.card := by simp [card_compl]
    rw [hcard]
  simp_rw [hrow]
  rw [sum_card_mask (n+2) (fun k => ∑' m : ℕ,
    w (2*(m+1)) * (compositionMass t k (m+1) * compositionMass t (n+2-k) (m+1)))]
  have hzero : (∑' m : ℕ, w (2*(m+1)) * (compositionMass t 0 (m+1) * compositionMass t (n+2-0) (m+1))) = 0 := by
    simp [compositionMass_zero]
  have hlast : (∑' m : ℕ, w (2*(m+1)) * (compositionMass t (n+2) (m+1) *
      compositionMass t (n+2-(n+2)) (m+1))) = 0 := by simp [compositionMass_zero]
  rw [sum_range_succ,sum_range_succ',hzero,hlast,mul_zero,mul_zero,add_zero,add_zero]
  apply sum_congr rfl
  intro k hk
  have he : n+2-(k+1) = n-k+1 := by have := mem_range.mp hk; omega
  have he' : (k+1)+(n-k+1) = n+2 := by have := mem_range.mp hk; omega
  simp_rw [descriptionMass_finset_eq,he',he,← tsum_mul_left]
  apply tsum_congr
  intro m
  ring

theorem bridgeMass_eq_descriptionMass {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    bridgeMass t n = descriptionMass t n := by
  have hs := closedRunWord_mass_hasSum ht ht1 n
  rw [← hs.tsum_eq]
  simpa [descriptionMass] using bridge_lengthWeight_eq_descriptionSum t n (fun _ => 1)
    (by simpa using hs.summable)

theorem bridgeMoment_eq_descriptionLengthMass {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    bridgeMoment t n = descriptionLengthMass t n := by
  have hs := closedWord_meanLength_hasSum ht ht1 n
  rw [← hs.tsum_eq]
  simpa [descriptionLengthMass,Nat.cast_mul,Nat.cast_add] using
    bridge_lengthWeight_eq_descriptionSum t n (fun m => (m : ℝ)/(n+2)) hs.summable

end

end LorentzMirror.Escape.Coefficient
