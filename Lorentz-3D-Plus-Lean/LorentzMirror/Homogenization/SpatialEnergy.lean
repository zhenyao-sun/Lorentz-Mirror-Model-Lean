import LorentzMirror.Homogenization.SpatialStationarity
import LorentzMirror.Homogenization.PhysicalPalm
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- Evaluate the coordinate energy of a site port in the finite sample. -/
noncomputable def finiteCoordinateAt (i : Fin d) (V : Finset (Site d))
    (x : Site d) (v : Port d) (z : FiniteSample V) : ℝ :=
  let a := reverseState (x, v)
  readoutCoordinateEnergy i a
    (terminalReadout (extendSample V z.1) (keptBonds V (sampleVolume V z.2).cuts) a)

theorem finiteCoordinateAt_restrict (i : Fin d) (V : Finset (Site d))
    {x : Site d} (hx : x ∈ V) (v : Port d) (z : CutSampleSpace d) :
    finiteCoordinateAt i V x v (restrictCutSample V z) = boxCoordinateAt i V x v z := by
  unfold finiteCoordinateAt boxCoordinateAt
  dsimp only
  rw [keptBonds_restrictCutSample]
  have hω (y : Site d) (hy : y ∈ V) :
      z.1 y = extendSample V (restrictCutSample V z).1 y := by
    simp [extendSample, hy, restrictCutSample]
  rw [terminalReadout_agrees_on_box hω (by rwa [reverseState_reverseState])]

theorem boxCoordinateAt_integrable (p : ℝ) (rate : I) (i : Fin d)
    (V : Finset (Site d)) {x : Site d} (hx : x ∈ V) (v : Port d) :
    Integrable (boxCoordinateAt i V x v) (cutSampleLaw d p rate) := by
  have h : Integrable (finiteCoordinateAt i V x v) (finiteLaw V p rate) :=
    (SimpleFunc.ofFinite (finiteCoordinateAt i V x v)).integrable_of_isFiniteMeasure
  rw [← restrictCutSample_map] at h
  have hm := h.comp_aemeasurable (measurable_restrictCutSample V).aemeasurable
  exact hm.congr (ae_of_all _ fun z => finiteCoordinateAt_restrict i V hx v z)

/-- Each actual labelled terminal contributes its coordinate displacement.
A kept port has no terminal readout and contributes zero. -/
theorem finiteCoordinateAt_sum (i : Fin d) (V : Finset (Site d)) (z : FiniteSample V) :
    (∑ t : (sampleVolume V z.2).Terminal,
      ((sampleVolume V z.2).terminalDisplacement (extendSample V z.1) t i) ^ 2) =
    ∑ x : V, ∑ v : Port d, finiteCoordinateAt i V x v z := by
  classical
  let W := sampleVolume V z.2
  let ω := extendSample V z.1
  change (∑ t : W.Terminal, (W.terminalDisplacement ω t i) ^ 2) = _
  simp_rw [← readoutCoordinateEnergy_cutVolume]
  change (∑ t : W.Terminal, finiteCoordinateAt i V t.val.1.val t.val.2 z) = _
  rw [← Fintype.sum_prod_type' (fun (x : V) (v : Port d) => finiteCoordinateAt i V x.val v z)]
  rw [← Finset.sum_subtype (p := W.IsTerminated)
    (Finset.univ.filter W.IsTerminated) (by simp)
    (fun a : W.PortAt => finiteCoordinateAt i V a.1.val a.2 z)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with h
  · rfl
  · have hk : physicalBond (reverseState a.state) ∈ keptBonds V W.cuts := by
      rw [physicalBond_reverseState]
      exact not_not.mp ((not_congr (W.terminated_iff_not_kept a)).mp h)
    have he : terminalReadout ω (keptBonds V W.cuts) (reverseState a.state) = none := by
      rcases hh : terminalReadout ω (keptBonds V W.cuts) (reverseState a.state) with
        _ | ⟨n, b⟩
      · rfl
      · exact False.elim ((terminalReadout_eq_some_iff.mp hh).1.entry hk)
    change 0 = readoutCoordinateEnergy i _ (terminalReadout ω (keptBonds V W.cuts)
      (reverseState a.state))
    rw [he]
    rfl

/-- Exact before taking any limit: the coordinate energy uses both labelled
starts and divides by two. Absolute site locations are retained. -/
theorem coordinateEnergy_eq_box_average {p : ℝ} (hp : 0 < p) (side : ℕ)
    (rate : I) (i : Fin d) :
    coordinateEnergy p side rate i =
      (p / 2) * ((∑ x : cube d side, ∑ v : Port d, ∫ z,
        boxCoordinateAt i (cube d side) x.val v z ∂cutSampleLaw d p rate) /
        (cube d side).card) := by
  classical
  let V := cube d side
  let f (z : FiniteSample V) := ∑ x : V, ∑ v : Port d, finiteCoordinateAt i V x v z
  have henergy (z : FiniteSample V) :
      (∑ t : (sampleVolume V z.2).Terminal,
        (p * ((sampleVolume V z.2).terminalDisplacement (extendSample V z.1) t i)) ^ 2) / 2 =
        (p ^ 2 / 2) * f z := by
    simp only [mul_pow, ← Finset.mul_sum, finiteCoordinateAt_sum, f]
    ring
  unfold coordinateEnergy
  dsimp only
  have heq : (∫ z : FiniteSample V,
      (∑ t : (sampleVolume V z.2).Terminal,
        (p * ((sampleVolume V z.2).terminalDisplacement (extendSample V z.1) t i)) ^ 2) / 2
        ∂finiteLaw V p rate) = (p ^ 2 / 2) * ∫ z, f z ∂finiteLaw V p rate := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ henergy)
  change (∫ z : FiniteSample V,
    (∑ t : (sampleVolume V z.2).Terminal,
      (p * ((sampleVolume V z.2).terminalDisplacement (extendSample V z.1) t i)) ^ 2) / 2
    ∂finiteLaw V p rate) / (p * V.card) = _
  rw [heq]
  have hsum : ∫ z, f z ∂finiteLaw V p rate =
      ∑ x : V, ∑ v : Port d, ∫ z, boxCoordinateAt i V x.val v z ∂cutSampleLaw d p rate := by
    unfold f
    have hi (x : V) (v : Port d) :
        Integrable (finiteCoordinateAt i V x.val v) (finiteLaw V p rate) :=
      (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
    rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun v _ => hi x v)]
    apply Finset.sum_congr rfl
    intro x _
    rw [integral_finset_sum _ (fun v _ => hi x v)]
    apply Finset.sum_congr rfl
    intro v _
    rw [← restrictCutSample_map, integral_map (measurable_restrictCutSample V).aemeasurable
      (measurable_of_countable (finiteCoordinateAt i V x.val v)).aestronglyMeasurable]
    simp_rw [finiteCoordinateAt_restrict i V x.property v]
  rw [hsum]
  rw [div_mul_eq_div_div]
  have he : p ^ 2 / 2 / p = p / 2 := by
    field_simp [hp.ne']
  rw [mul_comm (p ^ 2 / 2), mul_div_assoc, he]
  ring

end LorentzMirror.Homogenization
