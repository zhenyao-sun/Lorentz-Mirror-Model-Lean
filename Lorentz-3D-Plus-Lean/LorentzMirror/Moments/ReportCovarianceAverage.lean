import LorentzMirror.Moments.ReportCovarianceTransport
import LorentzMirror.Moments.ReportJumpTransfer

namespace LorentzMirror.Moments.CutVolume
open Affine.Raw MeasureTheory ProbabilityTheory Retention Homogenization DirectedNetwork
open scoped BigOperators Matrix Classical

variable {d : ℕ} (V : CutVolume d)
  (select : BoxFlags V → BoxBits V → Finset (Site d))

/-- The unsigned report key includes the selected core and excludes
invalid blank profiles. Core selection uses exactly the flags and
unsigned activity, so each genuine atom is the checked unsigned fibre. -/
noncomputable def selectedUnsignedKey (u : VolumeFairProfile V) :
    Option (BoxFlags V × BoxKnown V × BoxBits V) :=
  let core := select (fairProfileFlags V u) (observedActiveBits V u)
  if RealizedBlank V u then some (fairProfileFlags V u,
    V.exposureKnown (profileEnvironment V.sites u.1) core, observedActiveBits V u) else none

private theorem observedActiveBits_eq_iff {a b : VolumeFairProfile V} :
    observedActiveBits V a = observedActiveBits V b ↔ (profileBox V a).active = (profileBox V b).active := by
  have he (u : VolumeFairProfile V) : profileBox V u = u.2.boxOrientation := by
    unfold profileBox exposureBoxOrientation
    dsimp only
    rw [V.physicalHalfSigns_pathSignsOfHalfSigns]
  rw [he,he]
  constructor
  · intro h
    funext q
    by_cases hq : q.1 ∈ V.sites
    · exact propext (decide_eq_decide.mp (congrFun (congrFun h ⟨q.1,hq⟩) q.2))
    · exact propext ⟨fun hp => (hq hp.1).elim, fun hp => (hq hp.1).elim⟩
  · intro h
    unfold observedActiveBits
    rw [h]

theorem selectedUnsignedKey_fibre (a : VolumeFairProfile V) (ha : RealizedBlank V a) :
    selectedUnsignedKey V select ⁻¹' {selectedUnsignedKey V select a} =
      (unsignedFibre V (select (fairProfileFlags V a) (observedActiveBits V a)) a : Set _) := by
  ext u
  let c := select (fairProfileFlags V a) (observedActiveBits V a)
  change selectedUnsignedKey V select u = selectedUnsignedKey V select a ↔
    u ∈ unsignedFibre V c a
  simp only [selectedUnsignedKey, ite_eq_left ha, unsignedFibre,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hu : RealizedBlank V u
  · rw [ite_eq_left hu,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq]
    simp only [hu,true_and,unsignedReport,Prod.mk.injEq]
    constructor
    · rintro ⟨hf,hk,hA⟩
      refine ⟨hf,?_,(observedActiveBits_eq_iff V).mp hA⟩
      rwa [hf,hA] at hk
    · rintro ⟨hf,hk,hA⟩
      have hbits := (observedActiveBits_eq_iff V).mpr hA
      refine ⟨hf,?_,hbits⟩
      rw [hf,hbits]
      exact hk
  · simp [hu]

/-- Average the physical conditional heat-energy estimate with the
original fair law, on the genuine unsigned report atoms. -/
theorem integral_fairProfile_heatCovariance_of_fibres (p : ℝ)
    (i : Fin d) {t M : ℝ} (ht : 0 < t)
    (bound : ∀ a : VolumeFairProfile V, RealizedBlank V a →
      let core := select (fairProfileFlags V a) (observedActiveBits V a)
      let S : Set (VolumeFairProfile V) := unsignedFibre V core a
      fairProfileLaw V.sites V.cuts p S ≠ 0 →
      (∫ u, physicalFairHeatEnergy V core i t u ∂cond (fairProfileLaw V.sites V.cuts p) S) ≤
        t⁻¹ * V.fairProfileVarianceTrace select i t M a) :
    (∫ u, V.fairProfileHeatCurrent select i t u ∂fairProfileLaw V.sites V.cuts p) ≤
      t⁻¹ * ∫ u, V.fairProfileVarianceTrace select i t M u ∂fairProfileLaw V.sites V.cuts p := by
  let μ := fairProfileLaw V.sites V.cuts p
  let key := selectedUnsignedKey V select
  let F := V.fairProfileHeatCurrent select i t
  let H := V.fairProfileVarianceTrace select i t M
  have hvalid : ∀ᵐ a ∂μ, RealizedBlank V a := V.validMarkedProfile_ae p
  letI : MeasurableSpace (Option (BoxFlags V × BoxKnown V × BoxBits V)) := ⊤
  letI : DiscreteMeasurableSpace (Option (BoxFlags V × BoxKnown V × BoxBits V)) := ⟨fun _ => trivial⟩
  have hpart := sum_meas_smul_cond_fiber (show Measurable key from Measurable.of_discrete) μ
  let S (b : _) : Set (VolumeFairProfile V) := key ⁻¹' {b}
  change (∑ b, μ (S b) • cond μ (S b)) = μ at hpart
  change ∫ u, F u ∂μ ≤ t⁻¹ * ∫ u, H u ∂μ
  rw [← integral_const_mul, ← hpart]
  have ints (g : VolumeFairProfile V → ℝ) (b : _) :
      Integrable g (μ (S b) • cond μ (S b)) :=
    (Integrable.of_finite (μ := cond μ (S b)) (f := g)).smul_measure (measure_ne_top _ _)
  rw [integral_finsetSum_measure (fun b _ => ints F b), integral_finsetSum_measure (fun b _ => ints (fun a => t⁻¹ * H a) b)]
  apply Finset.sum_le_sum
  intro b _
  rw [integral_smul_measure, integral_smul_measure]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases hpos : μ (S b) = 0
  · rw [cond_eq_zero_of_meas_eq_zero hpos, integral_zero_measure, integral_zero_measure]
  · haveI : IsProbabilityMeasure (cond μ (S b)) := cond_isProbabilityMeasure hpos
    have hf : ∀ᵐ a ∂cond μ (S b), a ∈ S b := ae_cond_mem (Set.toFinite (S b)).measurableSet
    have hv : ∀ᵐ a ∂cond μ (S b), RealizedBlank V a :=
      (cond_absolutelyContinuous (μ := μ) (s := S b)).ae_le hvalid
    have hpoint : ∀ᵐ a ∂cond μ (S b), (∫ u, F u ∂cond μ (S b)) ≤ t⁻¹ * H a := by
      filter_upwards [hf,hv] with a ha hv
      have he : S b = (unsignedFibre V (select (fairProfileFlags V a) (observedActiveBits V a)) a : Set _) := by
        change key a = b at ha
        rw [← ha]
        exact selectedUnsignedKey_fibre V select a hv
      have hj := bound a hv (he ▸ hpos)
      rw [← he] at hj
      refine (le_of_eq (integral_congr_ae ?_)).trans hj
      filter_upwards [hf] with u hu
      have hmem : u ∈ unsignedFibre V (select (fairProfileFlags V a) (observedActiveBits V a)) a := by
        change u ∈ (unsignedFibre V (select (fairProfileFlags V a) (observedActiveBits V a)) a : Set _)
        rwa [← he]
      have hr := (Finset.mem_filter.mp hmem).2.2
      have hcore : select (fairProfileFlags V u) (observedActiveBits V u) =
          select (fairProfileFlags V a) (observedActiveBits V a) :=
        congrArg₂ select (congrArg Prod.fst hr)
          ((observedActiveBits_eq_iff V).mpr (congrArg (fun z => z.2.2) hr))
      exact congrArg (fun k => physicalFairHeatEnergy V k i t u) hcore
    have hle := integral_mono_ae (integrable_const _) Integrable.of_finite hpoint
    simpa only [integral_const,probReal_univ,one_smul] using hle

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments.PositiveMomentReport
open MeasureTheory ProbabilityTheory CutVolume DirectedNetwork
  LorentzMirror.Affine.Raw LorentzMirror.Homogenization LorentzMirror.Retention
open scoped Classical BigOperators Matrix ENNReal unitInterval

variable {d : ℕ} (sites : Finset (Site d)) (p : ℝ) (rate : I)
    (select : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
      BoxBits (sampleVolume sites c) → Finset (Site d))

/-- The conditional physical covariance estimate on each actual unsigned
fibre supplies the normalized inequality on the same signed reports
that appear in the stopped-walk moment. -/
theorem normalized_heatCovariance_of_fibres (i : Fin d) {t M : ℝ} (ht : 0 < t)
    (bound : ∀ (c : CutSample sites) (a : VolumeFairProfile (sampleVolume sites c)),
      let V := sampleVolume sites c
      RealizedBlank V a →
      let core := select c (fairProfileFlags V a) (observedActiveBits V a)
      let S : Set (VolumeFairProfile V) := unsignedFibre V core a
      momentReportLaw sites p c S ≠ 0 →
      (∫ u, physicalFairHeatEnergy V core i t u ∂cond (momentReportLaw sites p c) S) ≤
        t⁻¹ * V.fairProfileVarianceTrace (select c) i t M a) :
    (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
      ∑ e, |z.heatGradient i t e|^2) ≤
    t⁻¹ * ∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
      ∑ x, z.graph.incidenceVariance M (z.displacement i) x * z.graph.groundedHeat t x x := by
  let f (c : CutSample sites) := (sampleVolume sites c).fairProfileHeatCurrent (select c) i t
  let g (c : CutSample sites) := (sampleVolume sites c).fairProfileVarianceTrace (select c) i t M
  have hdisp (z : PositiveMomentReport sites p select) :
      z.displacement i = z.volume.displacement z.environment z.core z.orientation i := by
    unfold displacement
    rw [coord_eq_physical]
    rfl
  have hf (z : PositiveMomentReport sites p select) :
      (∑ e, |z.heatGradient i t e|^2) = f z.cut z.sample := by
    change _ = z.graph.energy (z.graph.groundedHeat t *ᵥ z.graph.incidence
      (z.volume.displacement z.environment z.core z.orientation i))
    simp only [sq_abs]
    rw [← hdisp]
    simp only [energy,energyPair,heatGradient,pow_two]
  have hg (z : PositiveMomentReport sites p select) :
      (∑ x, z.graph.incidenceVariance M (z.displacement i) x * z.graph.groundedHeat t x x) =
        g z.cut z.sample := by
    change _ = ∑ x, z.graph.incidenceVariance M
      (z.volume.displacement z.environment z.core z.orientation i) x * z.graph.groundedHeat t x x
    rw [hdisp]
  simp_rw [hf,hg,normalizedMass,div_mul_eq_mul_div,← Finset.sum_div]
  rw [annealed_observable_eq_fairProfile sites p rate select f
      (fun c _ _ ha hb he => ((sampleVolume sites c).fairProfileHeatCovariance_eq_of_report
        (select c) i t M ha hb he).1),
    annealed_observable_eq_fairProfile sites p rate select g
      (fun c _ _ ha hb he => ((sampleVolume sites c).fairProfileHeatCovariance_eq_of_report
        (select c) i t M ha hb he).2), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← integral_const_mul]
  exact integral_mono Integrable.of_finite Integrable.of_finite (fun c =>
    (sampleVolume sites c).integral_fairProfile_heatCovariance_of_fibres (select c) p i ht (bound c))

end LorentzMirror.Moments.PositiveMomentReport
