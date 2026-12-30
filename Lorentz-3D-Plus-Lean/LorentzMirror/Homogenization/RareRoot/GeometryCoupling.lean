import LorentzMirror.Homogenization.RareRoot.CutCap
import LorentzMirror.Homogenization.RootedActivity
import LorentzMirror.Homogenization.RootedVanishingCuts

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

/-- The whole geometry of the escaping two-source Palm sample is the
original matching restricted to escape times the original cuts with one
specified physical bond forced cut. -/
theorem escapingDoubleSource_geometry_map (p : ℝ) (a : State d) (rate : I)
    (hr : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0) :
    ((doubleSourceSampleLaw d p rate)[|escapingDoubleSource a rank]).map
        (Prod.fst : DoubleSourceSample d → CutSampleSpace d) =
      ((environmentLaw d p)[|{ω | Nonreturning ω a}]).prod
        ((latticeCutLaw d rate).map (forceRootCut (physicalBond a))) := by
  let S : Set (Environment d) := {ω | Nonreturning ω a}
  let T : Set (PhysicalBond d → Bool) := {cut | cut (physicalBond a) = true}
  let E := environmentLaw d p
  let L := latticeCutLaw d rate
  have hS : MeasurableSet S := measurableSet_nonreturning a
  have hT : MeasurableSet T :=
    (measurable_pi_apply (physicalBond a) : Measurable fun cut : PhysicalBond d → Bool =>
      cut (physicalBond a)) (measurableSet_singleton true)
  have hL : L T ≠ 0 := by
    rw [show L T = ENNReal.ofReal (rate : ℝ) from latticeCutLaw_root a rate]
    exact (ENNReal.ofReal_pos.mpr hr).ne'
  apply Measure.ext_prod
  intro F P hF hP
  rw [Measure.map_apply measurable_fst (hF.prod hP),
    escapingDoubleSource_cond_geometry p a rate hr rank hp (hF.prod hP),
    Measure.prod_prod,Measure.map_apply (measurable_forceRootCut _) hP,
    ← latticeCutLaw_cond_root (physicalBond a) rate hr hP,
    cond_apply hS,cond_apply hT,cond_apply (measurableSet_escapingCutRoot a)]
  have hSP : escapingCutRoot a ∩ (F ×ˢ P) = (S ∩ F) ×ˢ (T ∩ P) := by
    ext z
    change ((z.1 ∈ S ∧ z.2 ∈ T) ∧ z.1 ∈ F ∧ z.2 ∈ P) ↔
      ((z.1 ∈ S ∧ z.1 ∈ F) ∧ z.2 ∈ T ∧ z.2 ∈ P)
    tauto
  rw [hSP,escapingCutRoot_weight,cutSampleLaw,Measure.prod_prod,
    ← latticeCutLaw_root a rate]
  change (E S * L T)⁻¹ * (E (S ∩ F) * L (T ∩ P)) =
    ((E S)⁻¹ * E (S ∩ F)) * ((L T)⁻¹ * L (T ∩ P))
  rw [ENNReal.mul_inv (Or.inr (measure_ne_top L T)) (Or.inr hL)]
  ac_rfl

/-- A common iid threshold field implements this conditional original
geometry simultaneously at every positive rate. -/
theorem escapingDoubleSource_threshold_geometry
    (p : ℝ) (a : State d) (rate : I) (hr : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0) :
    MeasurePreserving
      (fun z : Environment d × (PhysicalBond d → I) =>
        (z.1,forceRootCut (physicalBond a) (thresholdCuts rate z.2)))
      (((environmentLaw d p)[|{ω | Nonreturning ω a}]).prod (latticeThresholdLaw d))
      (((doubleSourceSampleLaw d p rate)[|escapingDoubleSource a rank]).map Prod.fst) := by
  rw [escapingDoubleSource_geometry_map p a rate hr rank hp]
  exact (MeasurePreserving.id _).prod
    ((⟨measurable_forceRootCut _,rfl⟩ :
        MeasurePreserving (forceRootCut (physicalBond a)) (latticeCutLaw d rate)
          ((latticeCutLaw d rate).map (forceRootCut (physicalBond a)))).comp
      (thresholdCuts_preserves d rate))

/-- Under the common original escaping-root geometry, the planted
cut leaves the local zero-rate activity limit unchanged. -/
theorem escapingDoubleSource_threshold_activity
    (p : ℝ) (root : State d) (rates : ℕ → I)
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    ∀ᵐ z ∂((environmentLaw d p)[|{ω | Nonreturning ω root}]).prod
      (latticeThresholdLaw d), ∀ s, ∀ᶠ n in atTop,
      Active z.1 (keptBonds (boxes n)
        (cutSet (forceRootCut (physicalBond root) (thresholdCuts (rates n) z.2)))) s ↔
      Nonreturning z.1 s := by
  let E := (environmentLaw d p)[|{ω | Nonreturning ω root}]
  have hEsc : ∀ᵐ ω ∂E, Nonreturning ω root := by
    rw [show E = ((environmentLaw d p) {ω | Nonreturning ω root})⁻¹ •
      (environmentLaw d p).restrict {ω | Nonreturning ω root} from rfl]
    exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_nonreturning root)) _
  have hEsc' : ∀ᵐ z ∂E.prod (latticeThresholdLaw d), Nonreturning z.1 root :=
    measurePreserving_fst.quasiMeasurePreserving.ae hEsc
  have hCuts : ∀ᵐ z ∂E.prod (latticeThresholdLaw d),
      ∀ e, ∀ᶠ n in atTop, thresholdCuts (rates n) z.2 e = false :=
    Measure.quasiMeasurePreserving_snd.ae (ae_thresholdCuts_eventually_false d rates hrates)
  filter_upwards [hEsc',hCuts] with z hz hc s
  exact eventually_rooted_boxActivity_iff_nonreturning z.1 root s hz boxes
    (fun n => thresholdCuts (rates n) z.2) hex hc

end LorentzMirror.Homogenization
