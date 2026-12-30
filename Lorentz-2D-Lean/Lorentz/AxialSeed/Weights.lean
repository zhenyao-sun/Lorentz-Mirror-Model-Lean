module

public import Lorentz.AxialSeed.SurgeryData
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Classical Function MeasureTheory Lorentz.LocalCounts Lorentz.Surgery
open scoped ENNReal BigOperators

abbrev SeedStub (s : ℤ) := CutStub (steepCut s)
abbrev SeedFilling (s : ℤ) := steepCut s → Pairing

noncomputable def sideStarts (s : ℤ) (m : ℝ) (side : Approach) (ω : Config) :
    Finset (SeedStub s) :=
  Finset.univ.filter (sideTop s m side ω)

noncomputable def axialStarts {inside : Finset Vertex} (s : ℤ) (ω : Config) :
    Finset (CutStub inside) :=
  Finset.univ.filter (axialCrossing s ω)

noncomputable def returnStarts (s : ℤ) (ω : Config) : Finset (SeedStub s) :=
  Finset.univ.filter (topReturn ω)

theorem returnStarts_card_le {s : ℤ} (hs : 0 ≤ s) (ω : Config) :
    (returnStarts s ω).card ≤ 2 * longCount (steepCut s) (steepRegion s) s ω := by
  rw [← orientedLongCount_eq]
  change (returnStarts s ω).card ≤
    (Finset.univ.filter fun a : SeedStub s ↦ spanTest (steepRegion s) s (a.trace ω)).card
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, topReturn_long hs (Finset.mem_filter.mp ha).2⟩

noncomputable def fill (s : ℤ) (f : SeedFilling s) : Config := Adaptive.extendFilling _ f

theorem fill_injective (s : ℤ) : Injective (fill s) := by
  intro f g h
  funext v
  simpa [fill] using congrFun h v.val

theorem fill_switch {s : ℤ} (f : SeedFilling s) (x : Vertex) (p : Pairing)
    (hx : x ∈ steepCut s) :
    fill s (fun v ↦ switch (fill s f) x p v.val) = switch (fill s f) x p := by
  funext v
  by_cases hv : v ∈ steepCut s
  · exact Adaptive.extendFilling_apply _ ⟨v,hv⟩
  · have hne : v ≠ x := fun h ↦ hv (h ▸ hx)
    rw [switch_eq_of_ne _ _ _ _ hne]
    simp [fill, Adaptive.extendFilling, hv]

private theorem switch_count_cap {s : ℤ} (ω : Config) (a b : SeedStub s)
    (cert : AxialSwitch ω a b) (U : ℕ)
    (hold : longCount (steepCut s) (steepRegion s) (s : ℝ) ω ≤ U) :
    longCount (steepCut s) (steepRegion s) (s : ℝ) (switch ω cert.site cert.pairing) ≤ U+2 :=
  (Exposure.longCount_update_le_add_two _ _ _ _ _ _).trans (Nat.add_le_add_right hold 2)

noncomputable def cylinderWeight (s : ℤ) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (f : SeedFilling s) : ℝ≥0∞ :=
  iidLaw q hq (patternCylinder (steepCut s) (fill s f))

/-- The output records retain the actual inlet and actual top return.
Each record has at most two inverse fields and each axial inlet has at
most twice the physical long-path cap many return records. -/
theorem steep_pairs_weighted {s : ℤ} (hs : 0 ≤ s) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (U : ℕ) (inputs : Finset (SeedFilling s × SeedStub s × SeedStub s))
    (cert : ∀ i : inputs, AxialSwitch (fill s i.val.1) i.val.2.1 i.val.2.2)
    (hcount : ∀ i ∈ inputs, longCount (steepCut s) (steepRegion s) s (fill s i.1) ≤ U) :
    (∑ i ∈ inputs, cylinderWeight s q hq i.1) ≤
      (2 : ℝ≥0∞) * finiteEnergy q * (2*(U+2) : ℕ) *
        ∑ f : SeedFilling s, ((axialStarts (inside := steepCut s) s (fill s f)).card : ℝ≥0∞) *
          cylinderWeight s q hq f := by
  let dest (i : inputs) : SeedFilling s := fun v ↦
    switch (fill s i.val.1) (cert i).site (cert i).pairing v.val
  let record (i : inputs) : SeedFilling s × SeedStub s × SeedStub s :=
    (dest i, i.val.2.1, otherEnd i.val.2.2 (fill s i.val.1))
  let outputs := (Finset.univ : Finset inputs).image record
  have hd (i : inputs) : fill s (dest i) = switch (fill s i.val.1) (cert i).site (cert i).pairing :=
    fill_switch _ _ _ (cert i).site_inside
  have hInv (o : SeedFilling s × SeedStub s × SeedStub s) :
      ((Finset.univ : Finset inputs).filter fun i ↦ record i = o).card ≤ 2 := by
    let B := oneSwitchCandidates o.2.1 (fill s o.1) (terminalSites o.2.2 (fill s o.1))
    refine (Finset.card_le_card_of_injOn (fun i : inputs ↦ fill s i.val.1) (t := B) ?_ ?_).trans
      (oneSwitchCandidates_card_le _ _ _)
    · intro i hi
      have he := (Finset.mem_filter.mp hi).2
      change fill s i.val.1 ∈ oneSwitchCandidates o.2.1 (fill s o.1)
        (terminalSites o.2.2 (fill s o.1))
      rw [← he]
      simpa only [record, hd] using (cert i).inverse
    · intro i hi j hj h
      have hfield := fill_injective s h
      have he := (Finset.mem_filter.mp hi).2.trans ((Finset.mem_filter.mp hj).2.symm)
      have hl : i.val.2.1 = j.val.2.1 := congrArg (fun r ↦ r.2.1) he
      have hr : otherEnd i.val.2.2 (fill s i.val.1) = otherEnd j.val.2.2 (fill s j.val.1) :=
        congrArg (fun r ↦ r.2.2) he
      change fill s i.val.1 = fill s j.val.1 at h
      rw [h] at hr
      have hb : i.val.2.2 = j.val.2.2 := by
        simpa using congrArg (fun a ↦ otherEnd a (fill s j.val.1)) hr
      exact Subtype.ext (Prod.ext hfield (Prod.ext hl hb))
  have hweighted := sum_patternCylinder_le_of_bounded_preimages q hq (steepCut s)
    (fun i : inputs ↦ {(cert i).site}) Finset.univ outputs record
    (fun i ↦ fill s i.val.1) (fun o ↦ fill s o.1) 1 2
    (fun i hi ↦ Finset.mem_image_of_mem record hi)
    (fun i _ x hx ↦ Finset.mem_singleton.mp hx ▸ (cert i).site_inside)
    (fun _ _ ↦ (Finset.card_singleton _).le)
    (fun i _ x hx ↦ by
      change fill s i.val.1 x = fill s (dest i) x
      rw [hd, switch_eq_of_ne _ _ _ _ (fun he ↦ hx (Finset.mem_singleton.mpr he))])
    (fun o _ ↦ hInv o)
  change (∑ i : inputs, cylinderWeight s q hq i.val.1) ≤
    (2 : ℝ≥0∞) * finiteEnergy q ^ 1 * ∑ o ∈ outputs, cylinderWeight s q hq o.1 at hweighted
  rw [Finset.sum_coe_sort inputs
    (fun i : SeedFilling s × SeedStub s × SeedStub s ↦ cylinderWeight s q hq i.1),
    pow_one] at hweighted
  let records := (Finset.univ : Finset (SeedFilling s × SeedStub s)).filter fun t ↦
    t.2 ∈ (axialStarts (inside := steepCut s) s (fill s t.1))
  let project (o : SeedFilling s × SeedStub s × SeedStub s) : SeedFilling s × SeedStub s :=
    (o.1, o.2.1)
  have hout (o) (ho : o ∈ outputs) : project o ∈ records := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [project, record, hd] using (cert i).crossing⟩⟩
  have hRet (o) (ho : o ∈ outputs) :
      o.2.2 ∈ returnStarts s (fill s o.1) ∧
      longCount (steepCut s) (steepRegion s) s (fill s o.1) ≤ U+2 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ho
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa only [record, hd] using (cert i).returnPath⟩,
      by simpa only [record, hd] using
        switch_count_cap _ _ _ (cert i) U (hcount _ i.property)⟩
  have hRetCap (t : SeedFilling s × SeedStub s) :
      (outputs.filter fun o ↦ project o = t).card ≤ 2*(U+2) := by
    let F := outputs.filter fun o ↦ project o = t
    by_cases hF : F.Nonempty
    · obtain ⟨o₀, ho₀⟩ := hF
      obtain ⟨ho₀, he₀⟩ := Finset.mem_filter.mp ho₀
      have hc : longCount (steepCut s) (steepRegion s) s (fill s t.1) ≤ U+2 :=
        congrArg Prod.fst he₀ ▸ (hRet _ ho₀).2
      calc
        F.card ≤ (returnStarts s (fill s t.1)).card := by
          apply Finset.card_le_card_of_injOn (fun o ↦ o.2.2)
          · intro o ho
            obtain ⟨ho, he⟩ := Finset.mem_filter.mp ho
            exact congrArg Prod.fst he ▸ (hRet _ ho).1
          · intro o ho p hp he
            have h := (Finset.mem_filter.mp ho).2.trans ((Finset.mem_filter.mp hp).2.symm)
            exact Prod.ext (congrArg (fun t : SeedFilling s × SeedStub s ↦ t.1) h)
              (Prod.ext (congrArg (fun t : SeedFilling s × SeedStub s ↦ t.2) h) he)
        _ ≤ 2 * longCount (steepCut s) (steepRegion s) s (fill s t.1) :=
          returnStarts_card_le hs _
        _ ≤ 2*(U+2) := Nat.mul_le_mul_left 2 hc
    · simp [F, Finset.not_nonempty_iff_eq_empty.mp hF]
  have hw := sum_le_of_bounded_preimages outputs records project
    (fun o ↦ cylinderWeight s q hq o.1) (fun t ↦ cylinderWeight s q hq t.1)
    1 (2*(U+2)) hout (fun _ _ ↦ by simp [project]) (fun t _ ↦ hRetCap t)
  have hEq : ∑ t ∈ records, cylinderWeight s q hq t.1 =
      ∑ f : SeedFilling s, ((axialStarts (inside := steepCut s) s (fill s f)).card : ℝ≥0∞) *
        cylinderWeight s q hq f := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun t (_ : t ∈ records) ↦
      Finset.mem_univ t.1) (fun t ↦ cylinderWeight s q hq t.1)]
    apply Finset.sum_congr rfl
    intro f _
    have he : records.filter (fun t ↦ t.1 = f) =
        (axialStarts (inside := steepCut s) s (fill s f)).image (Prod.mk f) := by
      ext ⟨g,a⟩
      simp only [records, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨ha,rfl⟩
        exact ⟨a,ha,rfl,rfl⟩
      · rintro ⟨b,hb,rfl,rfl⟩
        exact ⟨hb,rfl⟩
    rw [he, Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
    simp
  rw [mul_one, hEq] at hw
  exact hweighted.trans (by rw [mul_assoc (2 * finiteEnergy q)]; exact mul_le_mul' le_rfl hw)

end Lorentz.AxialSeed
