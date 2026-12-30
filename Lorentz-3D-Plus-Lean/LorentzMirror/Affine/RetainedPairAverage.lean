import LorentzMirror.Affine.RetainedPairReport
import LorentzMirror.Moments.FairExposureBridge
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention

variable {d : ℕ} (V : CutVolume d)

private theorem fairProfileProbability (p : ℝ) :
    IsProbabilityMeasure (fairProfileLaw V.sites V.cuts p) := ⟨by
  have h := congrArg (fun ν : Measure (MarkedProfile V.sites d) => ν Set.univ)
    (fairProfileLaw_map_fst V.sites V.cuts p)
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ] at h
  exact h.trans measure_univ⟩

noncomputable def profilePairCount (keep : RetainedCoreRule V) (region : Finset (Site d))
    (a : RetainedBoxSample V) : ℝ :=
  (selectedSamePathPairs V (profileEnvironment V.sites a.1) (retainedProfileCore V keep a) region).card

/-- The count is unsigned, and the core rule uses the active mask.
Its fair-profile average is the exact original marked-box average. -/
theorem integral_profilePairCount_original (keep : RetainedCoreRule V)
    (region : Finset (Site d)) (p : ℝ) :
    let F (w : MarkedProfile V.sites d) : ℝ :=
      let ω := profileEnvironment V.sites w
      (selectedSamePathPairs V ω
        (keep (fun x => (w x).1) (fun x => x.1 ∈ V.sites ∧ Active ω (keptBonds V.sites V.cuts) x))
        region).card
    (∫ a, profilePairCount V keep region a ∂fairProfileLaw V.sites V.cuts p) =
      ∫ w, F w ∂markedProfileLaw V.sites d p := by
  intro F
  have hF : Measurable F := measurable_of_countable _
  have hm : Measurable (Sigma.fst : RetainedBoxSample V → MarkedProfile V.sites d) := measurable_of_countable _
  rw [← fairProfileLaw_map_fst V.sites V.cuts p, integral_map hm.aemeasurable hF.aestronglyMeasurable]
  rfl

/-- Every compatible orientation and matching in the actual report
uses the same retained core when evaluating the count. -/
theorem profilePairCount_eq_reportCore (keep : RetainedCoreRule V) (region : Finset (Site d))
    (a : RetainedBoxSample V) (W : Nonempty ((retainedProfileBox V a).ActiveCompletions
      (retainedProfileFlags V a) (V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a)))) :
    let B := retainedProfileBox V a
    let f := retainedProfileFlags V a
    let known := V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a)
    let C := B.physicalCompression f known W
    ∀ z : C.graph.AcyclicAssignments × B.InactiveCompletions f known,
      let t := B.compressedFairProfile f known W z
      profilePairCount V keep region t =
        (selectedSamePathPairs V (profileEnvironment V.sites t.1) (retainedProfileCore V keep a) region).card := by
  intro B f known C z t
  have hmem : t ∈ Finset.univ.map (B.compressedFairProfile f known W) :=
    Finset.mem_map.mpr ⟨z,Finset.mem_univ _,rfl⟩
  have ho := ((B.mem_compressedFairProfile_iff f known W t).mp hmem).1
  have hblank (x : V.sites) (hx : retainedProfileFlags V t x = false) :
      profileEnvironment V.sites t.1 x.val = Matching.straight d := by
    have he : f x = false := (ho.1 x).1.symm.trans hx
    simpa [profileEnvironment,x.property] using (ho.1 x).2 he
  have hc := profileCore_congr_of_report V ((mem_retainedPairReport_iff V keep a t hblank W).mp hmem)
  unfold profilePairCount
  rw [hc]

set_option maxHeartbeats 600000 in
/-- Turn the pointwise chosen fibre's factor-four bound into an
unconditional finite weighted sum on any collection of whole
retained reports. This keeps each report's original mass. -/
theorem sum_goodRetainedPairReports_le (keep : RetainedCoreRule V) (region : Finset (Site d))
    (p : ℝ) (S : Finset (RetainedBoxSample V)) (D : ℝ) (hD : 0 ≤ D)
    (hvalid : ∀ a ∈ S, ∀ x, retainedProfileFlags V a x = false →
      profileEnvironment V.sites a.1 x.val = Matching.straight d)
    (hsaturated : ∀ a ∈ S, ∀ b : RetainedBoxSample V,
      (∀ x, retainedProfileFlags V b x = false → profileEnvironment V.sites b.1 x.val = Matching.straight d) →
      retainedPairReport V keep a = retainedPairReport V keep b → b ∈ S)
    (hbound : ∀ a ∈ S, ∀ (W : Nonempty ((retainedProfileBox V a).ActiveCompletions
      (retainedProfileFlags V a) (V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a)))),
      let B := retainedProfileBox V a
      let f := retainedProfileFlags V a
      let known := V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a)
      let C := B.physicalCompression f known W
      fairProfileLaw V.sites V.cuts p (Finset.univ.map (B.compressedFairProfile f known W)) ≠ 0 →
      (∑ X : C.graph.AcyclicAssignments × B.InactiveCompletions f known,
        (B.fairJointAtom f known W p X).toReal *
          profilePairCount V keep region (B.compressedFairProfile f known W X)) ≤ D) :
    (∑ a ∈ S, (fairProfileLaw V.sites V.cuts p).real {a} * profilePairCount V keep region a) ≤
      D * ∑ a ∈ S, (fairProfileLaw V.sites V.cuts p).real {a} := by
  let μ := fairProfileLaw V.sites V.cuts p
  let : IsProbabilityMeasure μ := fairProfileProbability V p
  let report := retainedPairReport V keep
  let T := S.image report
  have hmaps : ∀ a ∈ S, report a ∈ T := fun _ => Finset.mem_image_of_mem report
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps (fun a => μ.real {a}),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
  let B := retainedProfileBox V a
  let f := retainedProfileFlags V a
  let known := V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a)
  have W : Nonempty (B.ActiveCompletions f known) := by
    dsimp [B,f,known]
    rw [profileBox_is_exposure V a]
    exact V.exposure_feasible _ _ _ _ (hvalid a ha)
  let image := B.compressedFairProfile f known W
  let F := Finset.univ.map image
  have hF : S.filter (fun b => report b = report a) = F := by
    ext b
    constructor
    · intro hb
      obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
      exact (mem_retainedPairReport_iff V keep a b (hvalid b hb) W).mpr he.symm
    · intro hb
      have ho := ((B.mem_compressedFairProfile_iff f known W b).mp hb).1
      have hblank (x : V.sites) (hx : retainedProfileFlags V b x = false) :
          profileEnvironment V.sites b.1 x.val = Matching.straight d := by
        have he : f x = false := (ho.1 x).1.symm.trans hx
        simpa [profileEnvironment,x.property] using (ho.1 x).2 he
      have he := (mem_retainedPairReport_iff V keep a b hblank W).mp hb
      exact Finset.mem_filter.mpr ⟨hsaturated a ha b hblank he,he.symm⟩
  change (∑ b ∈ S with report b = report a, μ.real {b} * profilePairCount V keep region b) ≤
    D * ∑ b ∈ S with report b = report a, μ.real {b}
  rw [hF]
  have hMass : ∑ b ∈ F, μ.real {b} = μ.real F := by
    exact sum_measureReal_singleton F
  rw [hMass]
  by_cases hpos : μ F = 0
  · have hzero (b : RetainedBoxSample V) (hb : b ∈ F) : μ.real {b} = 0 := by
      have hh := measure_mono (μ := μ) (Set.singleton_subset_iff.mpr (show b ∈ (F : Set _) from hb))
      rw [hpos, nonpos_iff_eq_zero] at hh
      simp [measureReal_def,hh]
    rw [Finset.sum_eq_zero (fun b hb => by rw [hzero b hb,zero_mul])]
    exact mul_nonneg hD ENNReal.toReal_nonneg
  have hatom (z) : μ.real {image z} = μ.real F * (B.fairJointAtom f known W p z).toReal := by
    have hz : image z ∈ F := Finset.mem_map.mpr ⟨z,Finset.mem_univ _,rfl⟩
    have he : (↑F : Set (RetainedBoxSample V)) ∩ {image z} = {image z} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hz)
    have hh := cond_mul_eq_inter (s := (↑F : Set (RetainedBoxSample V))) F.finite_toSet.measurableSet {image z} μ
    rw [he] at hh
    have hat : B.fairJointAtom f known W p z = μ[{image z} | (↑F : Set (RetainedBoxSample V))] := by
      unfold BoxOrientation.fairJointAtom
      rw [Finset.map_singleton, Finset.coe_singleton]
    rw [hat, measureReal_def, measureReal_def, mul_comm, ← ENNReal.toReal_mul, hh]
  rw [Finset.sum_map]
  simp_rw [hatom,mul_assoc]
  rw [← Finset.mul_sum, mul_comm D]
  exact mul_le_mul_of_nonneg_left (hbound a ha W hpos) ENNReal.toReal_nonneg

/-- On an actual retained report the finite count upper bound is
preserved by integration. This form can be used directly with the
annealed window comparison. -/
theorem integral_goodRetainedPairReports_le (keep : RetainedCoreRule V) (region : Finset (Site d))
    (p : ℝ) (S : Finset (RetainedBoxSample V)) (D : ℝ) (hD : 0 ≤ D)
    (hvalid : ∀ a ∈ S, ∀ x, retainedProfileFlags V a x = false →
      profileEnvironment V.sites a.1 x.val = Matching.straight d)
    (hsaturated : ∀ a ∈ S, ∀ b : RetainedBoxSample V,
      (∀ x, retainedProfileFlags V b x = false → profileEnvironment V.sites b.1 x.val = Matching.straight d) →
      retainedPairReport V keep a = retainedPairReport V keep b → b ∈ S)
    (hbound : ∀ a ∈ S, ∀ (W : Nonempty ((retainedProfileBox V a).ActiveCompletions
      (retainedProfileFlags V a) (V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a)))),
      let B := retainedProfileBox V a
      let f := retainedProfileFlags V a
      let known := V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a)
      let C := B.physicalCompression f known W
      fairProfileLaw V.sites V.cuts p (Finset.univ.map (B.compressedFairProfile f known W)) ≠ 0 →
      (∑ z : C.graph.AcyclicAssignments × B.InactiveCompletions f known,
        (B.fairJointAtom f known W p z).toReal *
          profilePairCount V keep region (B.compressedFairProfile f known W z)) ≤ D) :
    let μ := fairProfileLaw V.sites V.cuts p
    (∫ a in (S : Set (RetainedBoxSample V)), profilePairCount V keep region a ∂μ) ≤ D * μ.real S := by
  intro μ
  let : IsProbabilityMeasure μ := fairProfileProbability V p
  have hi : Integrable (profilePairCount V keep region) μ := Integrable.of_finite
  rw [setIntegral_finset S hi.integrableOn, ← sum_measureReal_singleton S]
  exact sum_goodRetainedPairReports_le V keep region p S D hD hvalid hsaturated hbound

/-- The projection is a restriction of the original marked field.
Thus the exact annealed count can be evaluated using the same
original field as the adaptive inspection. -/
theorem integral_profilePairCount_markedEnvironment (keep : RetainedCoreRule V)
    (region : Finset (Site d)) (p : ℝ) :
    let F (η : Site d → Bool × Matching d) : ℝ :=
      let w := V.sites.restrict η
      let ω := profileEnvironment V.sites w
      (selectedSamePathPairs V ω
        (keep (fun x => (w x).1) (fun x => x.1 ∈ V.sites ∧ Active ω (keptBonds V.sites V.cuts) x))
        region).card
    (∫ a, profilePairCount V keep region a ∂fairProfileLaw V.sites V.cuts p) =
      ∫ η, F η ∂markedEnvironmentLaw d p := by
  intro F
  rw [integral_profilePairCount_original, ← markedEnvironmentLaw_map_profile p V.sites]
  have hm : Measurable (fun η : Site d → Bool × Matching d => V.sites.restrict η) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply x.val
  rw [integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

end LorentzMirror.Affine.Raw
