import LorentzMirror.Affine.FaceSignedScores
import LorentzMirror.Affine.MarkedBulkError

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

theorem memLp_four_of_integrable_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (h₄ : Integrable (fun z => (f z)^4) μ) :
    MemLp f 4 μ := by
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable (by norm_num) (by norm_num)).mp
  have he : (fun x => ‖f x‖ ^ (4 : ℝ≥0∞).toReal) = fun x => (f x)^4 := by
    funext z
    rw [ENNReal.toReal_ofNat,Real.norm_eq_abs, ← Nat.cast_ofNat (R := ℝ) (n := 4),Real.rpow_natCast]
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]
  rw [he]
  exact h₄

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)} {R : Type*}
variable [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- The physical pair error on a fixed section of the uniform
two-bond sampler. Its fourth payoffs come from the original cut and
mark law, and the independent ideal pairs are centered exactly. -/
theorem physicalFace_pair_section_error (hd : 0 < d) (p rate : I) (hp : 0 < (p : ℝ))
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)
    (cells : Finset (Site d)) (root : R → sites) (normal axis : Fin d) (cutoff n K k : ℕ)
    (hc : 1 < cutoff) (hn : cutoff * (4 * searchBudget d K) ≤ n) (hk : k ≤ K) (hK : 0 < K)
    (rt : R × R)
    (hcover : ∀ x ∈ faceInspectionRegion (fun j => (root j).val) ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (rank : StagePort (initial (root rt.1).val (root rt.2).val normal K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (bad : Set (FaceExperiment sites × (R × R))) (hb : MeasurableSet bad)
    (hb' : faceReplayFailure corners inside cells root normal cutoff K hc ⊆ bad) :
    let η := (faceExperimentLaw sites p rate).real ((fun z => (z,rt)) ⁻¹' bad)
    let ν := facePhysicalCoinsLaw sites p rate
    let X (r : R) (z : FacePhysicalCoins sites) :=
      physicalFaceScore corners inside embed axis normal (p : ℝ) k (root r) z - idealFaceMean p axis normal k
    let C := 32 * (4 : ℝ)^4 * ((k : ℝ)^4+1)*5^5
    |∫ z, X rt.1 z * X rt.2 z ∂ν| ≤
      √η * √((∫ z, (X rt.1 z)^4 ∂ν) + (∫ z, (X rt.2 z)^4 ∂ν) + 2*C) := by
  intro η ν X C
  let s := initial (root rt.1).val (root rt.2).val normal K
  let Ω := SignedStageSection sites s K
  let μ := signedStageSectionLaw sites s K p rate
  let P (z : Ω) := faceSignedFiniteProject z
  let T (z : Ω) := faceSignedForest cutoff n rank embed z
  let would (t : DecoratedStageForest s K) (b : Bool) :=
    idealFaceMidpointScore p axis normal K k (by omega)
      (t (midpointRootSlot (root rt.1).val (root rt.2).val normal K b false))
      (t (midpointRootSlot (root rt.1).val (root rt.2).val normal K b true)) - idealFaceMean p axis normal k
  let Y (b : Bool) (z : Ω) := would (T z) b
  let A : Set Ω := (fun z : Ω => (signedStageBase z,rt)) ⁻¹' bad
  have hP := faceSignedFiniteProject_measurePreserving (sites := sites) s K p rate
  have hBase := measurePreserving_fst.comp
    (signedStageBase_withCoins_measurePreserving (sites := sites) s K p rate)
  have hA : MeasurableSet A := (hBase.measurable.prodMk measurable_const) hb
  have hAM : μ.real A = η := by
    have h : MeasurePreserving (signedStageBase : Ω → _) μ (faceExperimentLaw sites p rate) := hBase
    exact h.measureReal_preimage (((measurable_id.prodMk measurable_const) hb).nullMeasurableSet)
  have hXi (r : R) : Measurable (X r) ∧ Integrable (fun z => (X r z)^4) ν := by
    exact ⟨(physicalFaceScore_payoff corners inside embed axis normal p rate k (root r) (root r)
      (fun z => z.1 - idealFaceMean p axis normal k)).1,
      (physicalFaceScore_payoff corners inside embed axis normal p rate k (root r) (root r)
        (fun z => (z.1 - idealFaceMean p axis normal k)^4)).2⟩
  have hXp (r : R) : MemLp (fun z : Ω => X r (P z)) 4 μ :=
    (memLp_four_of_integrable_power (hXi r).1 (hXi r).2).comp_measurePreserving hP
  let H := idealFaceHalfLaw d p K
  let J := (H.prod H).prod (H.prod H)
  let U (z : IdealFaceHalf d K × IdealFaceHalf d K) :=
    idealFaceMidpointScore p axis normal K k (by omega) z.1 z.2 - idealFaceMean p axis normal k
  have hPair := (midpointForest_pairs_measurePreserving (root rt.1).val (root rt.2).val normal K K p).comp
    (faceSignedForest_measurePreserving (root rt.1).val (root rt.2).val normal K cutoff n p rate
      (fun h => hp.ne' (congrArg Subtype.val h)) rank embed)
  have hHalf (b : Bool) : ∃ q : Ω → IdealFaceHalf d K × IdealFaceHalf d K,
      MeasurePreserving q μ (H.prod H) ∧ Y b = U ∘ q := by
    cases b
    · exact ⟨_,measurePreserving_fst.comp hPair,rfl⟩
    · exact ⟨_,measurePreserving_snd.comp hPair,rfl⟩
  have hI := idealFaceMidpointScore_centered_fourth hd hp axis normal K k (by omega)
  have hYp (b : Bool) : MemLp (Y b) 4 μ := by
    obtain ⟨q,hq,he⟩ := hHalf b
    rw [he]
    exact (memLp_four_of_integrable_power (measurable_of_countable U) hI.1).comp_measurePreserving hq
  have hY₄ (b : Bool) : (∫ z, (Y b z)^4 ∂μ) ≤ C := by
    obtain ⟨q,hq,he⟩ := hHalf b
    rw [he]
    calc
      _ = ∫ z, (U z)^4 ∂H.prod H := by
        rw [← hq.map_eq, integral_map hq.measurable.aemeasurable
          (measurable_of_countable (fun z => (U z)^4)).aestronglyMeasurable]
        rfl
      _ ≤ _ := hI.2
  have hX₄ (r : R) : (∫ z, (X r (P z))^4 ∂μ) = ∫ z, (X r z)^4 ∂ν := by
    have h : MeasurePreserving P μ ν := hP
    rw [← h.map_eq,integral_map h.measurable.aemeasurable ((hXi r).1.pow_const 4).aestronglyMeasurable]
  have hPhys := physicalFaceScore_payoff corners inside embed axis normal p rate k (root rt.1) (root rt.2)
    (fun z => (z.1-idealFaceMean p axis normal k)*(z.2-idealFaceMean p axis normal k))
  have hIphys : Integrable (fun z => X rt.1 z * X rt.2 z) ν := hPhys.2
  have hPhysμ : Integrable (fun z => X rt.1 (P z) * X rt.2 (P z)) μ :=
    (hP.integrable_comp hIphys.aestronglyMeasurable).2 hIphys
  have hYint : Integrable (fun z => Y false z * Y true z) μ := by
    have hYprod := (hYp false).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    have hYprod' := (hYp true).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    exact hYprod.integrable_mul hYprod'
  have hzero : (∫ z, Y false z * Y true z ∂μ) = 0 :=
    faceSigned_centered_product_zero (root rt.1).val (root rt.2).val axis normal K cutoff n k
      (by omega) p rate hp rank embed
  have hagree (z : Ω) (hz : z ∉ A) : X rt.1 (P z) * X rt.2 (P z) = Y false z * Y true z := by
    have hgood : (signedStageBase z,rt) ∉ faceReplayFailure corners inside cells root normal cutoff K hc :=
      fun hh => hz (hb' hh)
    have he (b : Bool) : X (if b then rt.2 else rt.1) (P z) = Y b z := by
      cases b
      · exact congrArg (· - idealFaceMean p axis normal k)
          (physicalFaceScore_signed_match corners inside cells root normal axis cutoff n K k hc hn hk hK
            p rt hcover rank embed z hgood false)
      · exact congrArg (· - idealFaceMean p axis normal k)
          (physicalFaceScore_signed_match corners inside cells root normal axis cutoff n K k hc hn hk hK
            p rt hcover rank embed z hgood true)
    exact congrArg₂ (· * ·) (he false) (he true)
  have herr := affine_score_coupling_error (fun z => X rt.1 (P z) * X rt.2 (P z))
    (fun z => Y false z * Y true z) A hA hPhysμ hYint
    (annealed_face_product_L2 (hXp rt.1) (hXp rt.2) (hYp false) (hYp true)) (ae_of_all _ hagree)
  rw [hzero,sub_zero,hAM,← integral_map hP.measurable.aemeasurable hPhys.1.aestronglyMeasurable,hP.map_eq] at herr
  apply herr.trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _)
  have hq := annealed_face_product_discrepancy_le (hXp rt.1) (hXp rt.2) (hYp false) (hYp true)
  rw [hX₄ rt.1,hX₄ rt.2] at hq
  exact hq.trans (by linarith only [hY₄ false,hY₄ true])

end
end LorentzMirror.Affine.Raw
