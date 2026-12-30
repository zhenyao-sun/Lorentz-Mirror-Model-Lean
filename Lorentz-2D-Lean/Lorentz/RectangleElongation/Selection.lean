module

public import Lorentz.RectangleElongation.Mean
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function MeasureTheory Lorentz.LocalCounts Lorentz.Surgery

/-- The selected local stubs enter across a side shared by both cuts.
Each has a unique full-rectangle inlet with the same dart. -/
noncomputable def liftedStarts {small whole : Finset Vertex} (hsub : small ⊆ whole)
    (selected : Finset (CutStub small))
    (hOutside : ∀ a ∈ selected, a.dart.tail ∉ whole) : Finset (CutStub whole) :=
  selected.attach.image (fun a ↦ liftInlet hsub a.val (hOutside a.val a.property))

theorem liftedStarts_card {small whole : Finset Vertex} (hsub : small ⊆ whole)
    (selected : Finset (CutStub small)) (hOutside : ∀ a ∈ selected, a.dart.tail ∉ whole) :
    (liftedStarts hsub selected hOutside).card = selected.card := by
  unfold liftedStarts
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro a b h
  exact Subtype.ext (stub_eq_of_dart_eq (congrArg (fun a : CutStub whole ↦ a.dart) h))

theorem mem_liftedStarts {small whole : Finset Vertex} (hsub : small ⊆ whole)
    (selected : Finset (CutStub small)) (hOutside : ∀ a ∈ selected, a.dart.tail ∉ whole)
    {a : CutStub whole} (ha : a ∈ liftedStarts hsub selected hOutside) (ω : Config) :
    ∃ b ∈ selected, b.dart = a.dart ∧ (b.trace ω).IsPrefix (a.trace ω) := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨b.val,b.property,rfl,liftInlet_trace_prefix hsub b.val (hOutside _ b.property) ω⟩

/-- Removing starts which already cross the full rectangle costs at most
the actual full crossing count. -/
theorem retained_left_card {whole : Finset Vertex} (left right : Set Vertex)
    (ω : Config) (A : Finset (CutStub whole)) (k : ℕ)
    (ha : 2*k ≤ A.card) (hFull : (crossingStarts whole left right ω).card ≤ k) :
    k ≤ (A \ crossingStarts whole left right ω).card := by
  have hcap : (A ∩ crossingStarts whole left right ω).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_right).trans hFull
  have hpart := Finset.card_sdiff_add_card_inter A (crossingStarts whole left right ω)
  omega

/-- The shared-case alternative at the level of the actual iid laws.
Original left choices that already cross are deleted field by field;
a field in which this deletion is too large contributes directly to the
full crossing mean. -/
theorem rectangle_mean_with_shared_case (whole left right : Finset Vertex)
    (hL : left ⊆ whole) (hR : right ⊆ whole) (leftPorts rightPorts : Set Vertex)
    (span q : ℝ) (hq : 0 < q ∧ q < 1) (kL kR kV U : ℕ)
    (leftChoices rightChoices transverseChoices : Filling whole → Finset (CutStub whole))
    (ErrL ErrR ErrV ErrU : ℝ)
    (hErr : ErrL+ErrR+ErrV+ErrU ≤ 1/4)
    (hLbad : (iidLaw q hq).real ((fun (ω : Config) (v : whole) ↦ ω v.val) ⁻¹'
      {f | (leftChoices f).card < 2*kL}) ≤ ErrL)
    (hRbad : (iidLaw q hq).real ((fun (ω : Config) (v : whole) ↦ ω v.val) ⁻¹'
      {f | (rightChoices f).card < kR}) ≤ ErrR)
    (hVbad : (iidLaw q hq).real ((fun (ω : Config) (v : whole) ↦ ω v.val) ⁻¹'
      {f | (transverseChoices f).card < kV}) ≤ ErrV)
    (hUbad : (iidLaw q hq).real {ω | U < longCount whole Set.univ span ω} ≤ ErrU)
    (hLeftPort : ∀ f, ∀ a ∈ leftChoices f, a.dart.tail ∈ leftPorts)
    (hRightPort : ∀ f, ∀ b ∈ rightChoices f, b.dart.tail ∈ rightPorts)
    (hJoin : ∀ f, ∀ a ∈ leftChoices f,
      ¬ FullCrossing leftPorts rightPorts a (Adaptive.extendFilling whole f) →
      ∀ b ∈ rightChoices f, ∀ v ∈ transverseChoices f,
        Nonempty (RectangleJoin hL hR (Adaptive.extendFilling whole f) v a b span)) :
    min ((kL : ℝ)/4)
      ((kL : ℝ)*kR*kV / (16 * (finiteEnergy q).toReal^2 * (2*((U : ℝ)+4))^2)) ≤
    ∫ ω, ((crossingStarts whole leftPorts rightPorts ω).card : ℝ) ∂iidLaw q hq := by
  let μ := iidLaw q hq
  let restrict (ω : Config) (v : whole) := ω v.val
  let fill := Adaptive.extendFilling whole
  let full (ω : Config) := crossingStarts whole leftPorts rightPorts ω
  let big : Set Config := {ω | kL < (full ω).card}
  have hSame (ω : Config) (x : Vertex) (hx : x ∈ whole) : fill (restrict ω) x = ω x :=
    Adaptive.extendFilling_apply _ ⟨x,hx⟩
  have hFullSame (ω : Config) : full (fill (restrict ω)) = full ω :=
    crossingStarts_congr (hSame ω)
  have hLongSame (ω : Config) :
      longCount whole Set.univ span (fill (restrict ω)) = longCount whole Set.univ span ω :=
    AxialSeed.longCount_congr _ _ (hSame ω)
  have hI : Integrable (fun ω ↦ ((full ω).card : ℝ)) μ := by
    let f (p : Filling whole) := ((full (fill p)).card : ℝ)
    have hm : Measurable restrict := .of_eval fun v ↦ measurable_pi_apply v.val
    have hf : Integrable f (μ.map restrict) := Integrable.of_finite
    refine (hf.comp_aemeasurable hm.aemeasurable).congr (ae_of_all _ fun ω ↦ ?_)
    change ((full (fill (restrict ω))).card : ℝ) = _
    rw [hFullSame]
  by_cases hh : 1/4 ≤ μ.real big
  · refine (min_le_left _ _).trans ?_
    have hSub : big ⊆ {ω | (kL : ℝ) ≤ ((full ω).card : ℝ)} := by
      intro ω h
      change kL < (full ω).card at h
      exact Set.mem_ofPred_eq.mpr (Nat.cast_le.mpr h.le)
    have hProb := (hh.trans (measureReal_mono hSub (measure_ne_top μ _)))
    have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) hI (kL : ℝ)
    simpa only [div_eq_mul_inv,one_mul] using
      (mul_le_mul_of_nonneg_left hProb (Nat.cast_nonneg _)).trans hMarkov
  let good : Finset (Filling whole) := Finset.univ.filter fun f ↦
    2*kL ≤ (leftChoices f).card ∧ kR ≤ (rightChoices f).card ∧ kV ≤ (transverseChoices f).card ∧
      longCount whole Set.univ span (fill f) ≤ U ∧ (full (fill f)).card ≤ kL
  let retained (f : Filling whole) := leftChoices f \ full (fill f)
  let badL : Set Config := restrict ⁻¹' {f | (leftChoices f).card < 2*kL}
  let badR : Set Config := restrict ⁻¹' {f | (rightChoices f).card < kR}
  let badV : Set Config := restrict ⁻¹' {f | (transverseChoices f).card < kV}
  let badU : Set Config := {ω | U < longCount whole Set.univ span ω}
  let E : Set Config := restrict ⁻¹' (good : Set (Filling whole))
  have hpart : Set.univ ⊆ E ∪ ((((badL ∪ badR) ∪ badV) ∪ badU) ∪ big) := by
    intro ω _
    by_contra h
    have he : ω ∉ ((((badL ∪ badR) ∪ badV) ∪ badU) ∪ big) := fun hb ↦ h (Or.inr hb)
    have hL : 2*kL ≤ (leftChoices (restrict ω)).card := le_of_not_gt (fun h ↦ he (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    have hR : kR ≤ (rightChoices (restrict ω)).card := le_of_not_gt (fun h ↦ he (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    have hV : kV ≤ (transverseChoices (restrict ω)).card := le_of_not_gt (fun h ↦ he (Or.inl (Or.inl (Or.inr h))))
    have hU : longCount whole Set.univ span ω ≤ U := le_of_not_gt (fun h ↦ he (Or.inl (Or.inr h)))
    have hF : (full ω).card ≤ kL := le_of_not_gt (fun h ↦ he (Or.inr h))
    apply h ∘ Or.inl
    change restrict ω ∈ good
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hL,hR,hV, (hLongSame ω).symm ▸ hU,(hFullSame ω).symm ▸ hF⟩
  have hMass : 1/2 ≤ μ.real E := by
    have hm := measureReal_mono (μ := μ) hpart (measure_ne_top μ _)
    rw [probReal_univ] at hm
    have h₁ := measureReal_union_le (μ := μ) E ((((badL ∪ badR) ∪ badV) ∪ badU) ∪ big)
    have h₂ := measureReal_union_le (μ := μ) (((badL ∪ badR) ∪ badV) ∪ badU) big
    have h₃ := measureReal_union_le (μ := μ) ((badL ∪ badR) ∪ badV) badU
    have h₄ := measureReal_union_le (μ := μ) (badL ∪ badR) badV
    have h₅ := measureReal_union_le (μ := μ) badL badR
    change μ.real badL ≤ ErrL at hLbad
    change μ.real badR ≤ ErrR at hRbad
    change μ.real badV ≤ ErrV at hVbad
    change μ.real badU ≤ ErrU at hUbad
    linarith
  have hgood (f : Filling whole) (hf : f ∈ good) :
      2*kL ≤ (leftChoices f).card ∧ kR ≤ (rightChoices f).card ∧
        kV ≤ (transverseChoices f).card ∧ longCount whole Set.univ span (fill f) ≤ U ∧
          (full (fill f)).card ≤ kL := (Finset.mem_filter.mp hf).2
  have hMean := mean_from_rectangle_choices whole left right hL hR leftPorts rightPorts
    span q hq kL kR kV U good retained rightChoices transverseChoices
    (fun f hf ↦ retained_left_card _ _ _ _ _ (hgood f hf).1 (hgood f hf).2.2.2.2)
    (fun f hf ↦ (hgood f hf).2.1)
    (fun f hf ↦ (hgood f hf).2.2.1)
    (fun f _ a ha ↦ hLeftPort _ _ (Finset.mem_sdiff.mp ha).1)
    (fun f _ b hb ↦ hRightPort _ _ hb)
    (fun f hf ↦ (hgood f hf).2.2.2.1)
    (fun f _ a ha b hb v hv ↦ hJoin f a (Finset.mem_sdiff.mp ha).1
      (fun h ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) b hb v hv)
  have hFE : 0 < (finiteEnergy q).toReal := by
    unfold finiteEnergy
    have hp := lt_min (sub_pos.mpr hq.2) (half_pos hq.1)
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le]
    exact inv_pos.mpr hp
  have hCoeff : 0 < (16 * (finiteEnergy q).toReal^2 * (2*((U : ℝ)+4))^2) := by positivity
  refine (min_le_right _ _).trans ((div_le_iff₀ hCoeff).mpr ?_)
  change (kL : ℝ)*kR*kV * μ.real E ≤ _ at hMean
  have hm' := (mul_le_mul_of_nonneg_left hMass
    (show 0 ≤ (kL : ℝ)*kR*kV by positivity)).trans hMean
  linarith only [hm']

end Lorentz.RectangleElongation
