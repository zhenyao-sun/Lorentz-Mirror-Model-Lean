module

public import Lorentz.LowerUTemplate
public import Lorentz.ExposureSwitchCap

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery Lorentz.LocalCounts Lorentz.Adaptive
open scoped ENNReal BigOperators

private theorem lowerU_switch_extendFilling {inside : Finset Vertex} (f : inside → Pairing)
    (a b : Vertex) (ha : a ∈ inside) (hb : b ∈ inside) (p₁ p₂ : Pairing) :
    let out := switch (switch (extendFilling inside f) a p₁) b p₂
    extendFilling inside (fun v : inside ↦ out v) = out := by
  intro out
  funext v
  by_cases h : v ∈ inside
  · exact extendFilling_apply _ ⟨v,h⟩
  · change extendFilling inside (fun t : inside ↦ out t) v =
      switch (switch (extendFilling inside f) a p₁) b p₂ v
    have hnb : v ≠ b := fun he ↦ h (he.symm ▸ hb)
    have hna : v ≠ a := fun he ↦ h (he.symm ▸ ha)
    rw [switch_eq_of_ne _ _ _ _ hnb, switch_eq_of_ne _ _ _ _ hna]
    simp [extendFilling,h]

/-- The capped two-leftover count for actual lower U-route switches, summed
against finite field weights. The input labels consist of the three physical
starts and the filling, so output fibers have at most four members. -/
theorem lowerU_weighted_count {ι : Type*} (near : Vertex) (m : ℕ) (hm : 0 < m)
    (inside : Finset Vertex)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (inputs : Finset ι) (F : inputs → inside → Pairing)
    (A : ∀ r : inputs,
      LowerUCrossings (supportingTangentIndex near.1 (16*m) * (16*m : ℕ))
        (lowerSupportRow near.2 (16*m)) m (extendFilling inside (F r)))
    (hlabels : Function.Injective (fun r : inputs ↦ (F r,(A r).left,(A r).center,(A r).right)))
    (hsub : lowerUCut (supportingTangentIndex near.1 (16*m) * (16*m : ℕ))
      (lowerSupportRow near.2 (16*m)) m ⊆ inside)
    (hline : ∀ z ∈ inside, lowerSupportRow near.2 (16*m) < z.2)
    (cap : ℕ) (hcap : ∀ r : inputs, longCount
      (lowerUCut (supportingTangentIndex near.1 (16*m) * (16*m : ℕ)) (lowerSupportRow near.2 (16*m)) m)
        Set.univ m (extendFilling inside (F r)) ≤ cap) :
    ∑ r : inputs, iidLaw q hq (patternCylinder inside (extendFilling inside (F r))) ≤
      4 * finiteEnergy q ^ 2 * ((2 * (cap + 4) : ℕ) : ℝ≥0∞)^2 *
        ∑ f : inside → Pairing, ((lowerReturnStarts inside near (16*m) (extendFilling inside f)).card : ℝ≥0∞) *
          iidLaw q hq (patternCylinder inside (extendFilling inside f)) := by
  classical
  let U := lowerUCut (supportingTangentIndex near.1 (16*m) * (16*m : ℕ)) (lowerSupportRow near.2 (16*m)) m
  let old (r : inputs) := extendFilling inside (F r)
  let J (r : inputs) := (A r).contact (show (0 : ℤ) < m by exact_mod_cast hm)
  have hex (r : inputs) := lowerU_switch near m hm (A r) hsub hline
  choose x hx y hy p₁ p₂ hout hInv hCSpan hRSpan using hex
  let changed (r : inputs) := switch (switch (old r) (x r) (p₁ r)) (y r) (p₂ r)
  choose ret hRet hRetDart using hout
  let filling (r : inputs) (v : inside) := changed r v
  have hExt (r : inputs) : extendFilling inside (filling r) = changed r :=
    lowerU_switch_extendFilling (F r) (x r) (y r) (hx r) (hy r) (p₁ r) (p₂ r)
  let Label := (inside → Pairing) × CutStub inside × CutStub U × CutStub U
  let O (r : inputs) : Label := (filling r, ret r, (J r).center, (J r).right)
  let out := (Finset.univ : Finset inputs).image O
  let mass (f : inside → Pairing) := iidLaw q hq (patternCylinder inside (extendFilling inside f))
  let first (r : inputs) := (J r).left
  have first_dart (r : inputs) : (first r).dart = (ret r).dart := (J r).firstDart.trans (hRetDart r).symm
  have hFiber (o : Label) (ho : o ∈ out) :
      ((Finset.univ : Finset inputs).filter fun r ↦ O r = o).card ≤ 4 := by
    obtain ⟨r₀,_,rfl⟩ := Finset.mem_image.mp ho
    let pre := threeStripCandidates (first r₀) (J r₀).center (J r₀).right (changed r₀)
    have hmap : Set.MapsTo old (↑((Finset.univ : Finset inputs).filter fun r ↦ O r = O r₀)) ↑pre := by
      intro r hr
      have he := (Finset.mem_filter.mp hr).2
      have hf : filling r = filling r₀ := congrArg Prod.fst he
      have hs : ret r = ret r₀ := congrArg (fun o : Label ↦ o.2.1) he
      have hc : (J r).center = (J r₀).center := congrArg (fun o : Label ↦ o.2.2.1) he
      have ht : (J r).right = (J r₀).right := congrArg (fun o : Label ↦ o.2.2.2) he
      have hd : first r = first r₀ := LocalCounts.stub_eq_of_dart_eq
        ((first_dart r).trans (hs ▸ (first_dart r₀).symm))
      have hnew : changed r = changed r₀ := by rw [← hExt r, ← hExt r₀, hf]
      change old r ∈ threeStripCandidates (first r₀) (J r₀).center (J r₀).right (changed r₀)
      rw [← hd, ← hc, ← ht, ← hnew]
      exact hInv r
    have hinj : Set.InjOn old (↑((Finset.univ : Finset inputs).filter fun r ↦ O r = O r₀)) := by
      intro r hr t ht he
      have hl := ((Finset.mem_filter.mp hr).2).trans ((Finset.mem_filter.mp ht).2).symm
      apply hlabels
      have hf : F r = F t := by
        funext z
        simpa [old] using congrFun he z.val
      have hs : (A r).left = (A t).left := LocalCounts.stub_eq_of_dart_eq
        ((hRetDart r).symm.trans ((congrArg (fun o : Label ↦ o.2.1.dart) hl).trans (hRetDart t)))
      have hc : (A r).center = (A t).center := LocalCounts.stub_eq_of_dart_eq
        ((J r).centerDart.symm.trans ((congrArg (fun o : Label ↦ o.2.2.1.dart) hl).trans (J t).centerDart))
      have hd : (A r).right = (A t).right := LocalCounts.stub_eq_of_dart_eq
        ((J r).lastDart.symm.trans ((congrArg (fun o : Label ↦ o.2.2.2.dart) hl).trans (J t).lastDart))
      exact Prod.ext hf (Prod.ext hs (Prod.ext hc hd))
    exact (Finset.card_le_card_of_injOn old hmap hinj).trans (threeStripCandidates_card_le _ _ _ _)
  have hw₁ := sum_patternCylinder_le_of_bounded_preimages q hq inside
    (fun r : inputs ↦ {x r,y r}) Finset.univ out O old
    (fun o ↦ extendFilling inside o.1) 2 4
    (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r))
    (fun r _ z hz ↦ by
      rcases Finset.mem_insert.mp hz with h | h
      · exact h.symm ▸ hx r
      · exact (Finset.mem_singleton.mp h).symm ▸ hy r)
    (fun r _ ↦ (Finset.card_insert_le _ _).trans (by simp))
    (fun r _ z hz ↦ by
      change old r z = extendFilling inside (filling r) z
      rw [hExt]
      change old r z = switch (switch (old r) (x r) (p₁ r)) (y r) (p₂ r) z
      rw [switch_eq_of_ne _ _ _ _ (fun he ↦ hz (by simp [he])),
        switch_eq_of_ne _ _ _ _ (fun he ↦ hz (by simp [he]))]) hFiber
  let returnLabels := (Finset.univ : Finset ((inside → Pairing) × CutStub inside)).filter
    fun o ↦ o.2 ∈ lowerReturnStarts inside near (16*m) (extendFilling inside o.1)
  let forget (o : Label) : (inside → Pairing) × CutStub inside := (o.1,o.2.1)
  let long (f : inside → Pairing) := (Finset.univ : Finset (CutStub U)).filter
    fun l ↦ spanTest Set.univ (m : ℝ) (l.trace (extendFilling inside f))
  have hMem (o : Label) (ho : o ∈ out) :
      forget o ∈ returnLabels ∧ o.2.2.1 ∈ long o.1 ∧ o.2.2.2 ∈ long o.1 ∧
        (long o.1).card ≤ 2*(cap+4) := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ho
    have hchange := Exposure.longCount_twoUpdates_le_add_four U Set.univ (m:ℝ) (old r) (x r) (y r) (p₁ r) (p₂ r)
    have hchange' : longCount U Set.univ (m : ℝ) (changed r) ≤ cap+4 :=
      hchange.trans (Nat.add_le_add_right (hcap r) 4)
    change _ ∧ _ ∧ _ ∧ (long (filling r)).card ≤ _
    have hl : (long (filling r)).card = 2 * longCount U Set.univ (m:ℝ) (changed r) := by
      unfold long
      rw [hExt]
      exact orientedLongCount_eq _ _ _ _
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hl ▸ ?_⟩
    · dsimp [O,forget]; rw [hExt]; exact hRet r
    · change spanTest Set.univ (m : ℝ) ((J r).center.trace (extendFilling inside (filling r)))
      rw [hExt]
      exact hCSpan r
    · change spanTest Set.univ (m : ℝ) ((J r).right.trace (extendFilling inside (filling r)))
      rw [hExt]
      exact hRSpan r
    · exact Nat.mul_le_mul_left 2 hchange'
  have hcapFiber (z : (inside → Pairing) × CutStub inside) (_ : z ∈ returnLabels) :
      (out.filter fun o ↦ forget o = z).card ≤ (2*(cap+4))^2 := by
    by_cases h : (out.filter fun o ↦ forget o = z).Nonempty
    · obtain ⟨o,ho⟩ := h
      have hc := (hMem o (Finset.mem_filter.mp ho).1).2.2.2
      have he : o.1 = z.1 := congrArg Prod.fst (Finset.mem_filter.mp ho).2
      rw [he] at hc
      have hMaps : Set.MapsTo (fun a : Label ↦ a.2.2) (↑(out.filter fun o ↦ forget o = z))
          ↑(long z.1 ×ˢ long z.1) := by
        intro a ha
        have hab : a.1 = z.1 := congrArg Prod.fst (Finset.mem_filter.mp ha).2
        obtain ⟨_,h₁,h₂,_⟩ := hMem a (Finset.mem_filter.mp ha).1
        exact Finset.mem_product.mpr ⟨hab ▸ h₁,hab ▸ h₂⟩
      have hi : Set.InjOn (fun a : Label ↦ a.2.2) (↑(out.filter fun o ↦ forget o = z)) := by
        intro a ha b hb hrest
        have he := ((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm
        have h₁ : (forget a).1 = (forget b).1 := congrArg Prod.fst he
        have h₂ : (forget a).2 = (forget b).2 := congrArg Prod.snd he
        exact Prod.ext h₁ (Prod.ext h₂ hrest)
      exact (Finset.card_le_card_of_injOn _ hMaps hi).trans (by
        rw [Finset.card_product, pow_two]; exact Nat.mul_le_mul hc hc)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  have hw₂ := sum_le_of_bounded_preimages out returnLabels forget
    (fun o ↦ mass o.1) (fun z ↦ mass z.1) 1 ((2*(cap+4))^2)
    (fun o ho ↦ (hMem o ho).1) (by intro; simp [forget]) hcapFiber
  have hSum : ∑ z ∈ returnLabels, mass z.1 =
      ∑ f : inside → Pairing, ((lowerReturnStarts inside near (16*m) (extendFilling inside f)).card : ℝ≥0∞) * mass f := by
    have he : (Finset.univ : Finset ((inside → Pairing) × CutStub inside)) = Finset.univ ×ˢ Finset.univ := by simp
    simp only [returnLabels, he, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hSum] at hw₂
  refine hw₁.trans ?_
  simpa only [Nat.cast_ofNat, Nat.cast_pow, mul_one, mul_assoc, mass] using
    (mul_le_mul_of_nonneg_left hw₂ (show 0 ≤ (4 : ℝ≥0∞) * finiteEnergy q ^ 2 by positivity))

end Lorentz.Geometry
