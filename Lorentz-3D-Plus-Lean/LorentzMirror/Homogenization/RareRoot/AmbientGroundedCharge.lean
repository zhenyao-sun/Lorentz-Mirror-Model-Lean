import LorentzMirror.Homogenization.RareRoot.GroundedWindowShift
import LorentzMirror.Homogenization.CellRootNormalization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- The capped charge on a fixed physical slot transports after
integrating the original independent fair signs, with the same frozen
matching and the same original physical cuts. -/
theorem finiteGroundedChargeAt_rebase_integral_signs
    (V : CutVolume d) (x : Site d) (ω : Environment d) (C : Finset (Site d))
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (f g : State d → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hphase : ∀ t, g (shiftState x t) = ζ * f t)
    (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) (r : PositiveRootSlot d) (R H : ℕ) :
    (∫ bits, finiteGroundedChargeAt (rebaseVolume V x) (translate x ω) (rebaseBox C x)
      (sharedPhysicalPathSigns (rebaseVolume V x) (translate x ω) rank hr bits) f r R H
      ∂commonSignLaw d) =
    ∫ bits, finiteGroundedChargeAt V ω C (sharedPhysicalPathSigns V ω rank hr bits)
      g (x+r.1,r.2) R H ∂commonSignLaw d := by
  let U := rebaseVolume V x
  let η := translate x ω
  let E := pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω)
  let F (s : V.PathSigns ω) := finiteGroundedChargeAt V ω C s g (x+r.1,r.2) R H
  let S₁ := E ∘ sharedPhysicalPathSigns U η rank hr
  let S₂ := sharedPhysicalPathSigns V ω rank hr
  have hm (W : CutVolume d) (α : Environment d) :
      Measurable (sharedPhysicalPathSigns W α rank hr) :=
    measurable_to_countable' (measurableSet_sharedPhysicalPathSigns W α rank hr)
  have h₁ : Measurable S₁ := (measurable_of_countable E).comp (hm U η)
  have h₂ : Measurable S₂ := hm V ω
  have hF : Measurable F := measurable_of_countable _
  have he : (commonSignLaw d).map S₁ = (commonSignLaw d).map S₂ :=
    commonSignLaw_pathSignsTransport (rebaseFullJumpEquiv V x ω)
      (rebaseFullJumpEquiv_reverse V x ω) rank rank hr hr
  calc
    _ = ∫ bits, F (S₁ bits) ∂commonSignLaw d :=
      integral_congr_ae (ae_of_all _ fun bits =>
        finiteGroundedChargeAt_rebase V x ω C _ f g ζ hζ hphase hf hg r R H)
    _ = ∫ s, F s ∂(commonSignLaw d).map S₁ :=
      (integral_map h₁.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ s, F s ∂(commonSignLaw d).map S₂ := by rw [he]
    _ = _ := integral_map h₂.aemeasurable hF.aestronglyMeasurable

/-- For a frozen finite cube, averaging one fixed physical slot
over all recentered ambient cells costs exactly one injective
subcollection of the original capped root charges. -/
theorem ambientFixedSlot_groundedCharge_integral_signs_le
    (V : CutVolume d) {B m : ℕ} (hB : 0 < B) (hv : V.sites = cube d (B*m))
    (ω : Environment d) (C : Finset (Site d)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (f : State d → ℂ) (phase : Site d → ℂ) (hphase₁ : ∀ x, ‖phase x‖ = 1)
    (hphase : ∀ x t, f (shiftState x t) = phase x * f t)
    (hf : ∀ t, ‖f t‖ ≤ 1) (r : PositiveRootSlot d) (hrCell : r.1 ∈ cellSites 0 B)
    (R H : ℕ) :
    (∑ c : AmbientCell d m,
      let x := ambientCellCorner B c
      let U := rebaseVolume V x
      ∫ bits, finiteGroundedChargeAt U (translate x ω) (rebaseBox C x)
        (sharedPhysicalPathSigns U (translate x ω) rank hr bits) f r R H ∂commonSignLaw d) ≤
    (∫ bits, ∑ a ∈ positiveRootSlots V,
      finiteGroundedChargeAt V ω C (sharedPhysicalPathSigns V ω rank hr bits) f a R H
        ∂commonSignLaw d) := by
  let obs (c : AmbientCell d m) : PositiveRootSlot d := (ambientCellCorner B c + r.1,r.2)
  have hinj : Function.Injective obs := by
    intro c c' he
    exact ambientCellOffset_injective hB r.1 (congrArg Prod.fst he)
  have hsub : Finset.univ.image obs ⊆ positiveRootSlots V := by
    intro a ha
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rw [hv]
    apply ambientCell_subset_cube B m c
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hrCell
    apply Finset.mem_image.mpr
    refine ⟨q,hq,?_⟩
    change (fun i => ambientCellCorner B c i+(q i).val) = ambientCellCorner B c+r.1
    rw [← he]
    funext i
    simp
  let μ := commonSignLaw d
  let _ : IsProbabilityMeasure μ := by unfold μ commonSignLaw; infer_instance
  let S := sharedPhysicalPathSigns V ω rank hr
  let F (a : PositiveRootSlot d) (sgn : V.PathSigns ω) := finiteGroundedChargeAt V ω C sgn f a R H
  let _ : IsFiniteMeasure (μ.map S) := μ.isFiniteMeasure_map S
  have hm : Measurable S := measurable_to_countable' (measurableSet_sharedPhysicalPathSigns V ω rank hr)
  have hi (a : PositiveRootSlot d) : Integrable (fun bits => F a (S bits)) μ := by
    have ha := (SimpleFunc.ofFinite (F a)).integrable_of_isFiniteMeasure (μ := μ.map S)
    exact (integrable_map_measure (measurable_of_countable (F a)).aestronglyMeasurable
      hm.aemeasurable).mp ha
  have he (c : AmbientCell d m) :=
    finiteGroundedChargeAt_rebase_integral_signs V (ambientCellCorner B c) ω C rank hr f f
      (phase (ambientCellCorner B c)) (hphase₁ _) (hphase _) hf hf r R H
  simp_rw [he]
  change (∑ c, ∫ bits, F (obs c) (S bits) ∂μ) ≤ ∫ bits, ∑ a ∈ positiveRootSlots V, F a (S bits) ∂μ
  rw [← integral_finsetSum _ (fun c _ => hi (obs c))]
  refine integral_mono (integrable_finsetSum _ (fun c _ => hi (obs c)))
    (integrable_finsetSum _ (fun a _ => hi a)) fun bits => ?_
  have hh : (∑ a ∈ Finset.univ.image obs, F a (S bits)) = ∑ c, F (obs c) (S bits) :=
    Finset.sum_image fun a _ b _ e => hinj e
  rw [← hh]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ =>
    finiteGroundedChargeAt_nonneg V ω C (S bits) f a R H)

end LorentzMirror.Homogenization
