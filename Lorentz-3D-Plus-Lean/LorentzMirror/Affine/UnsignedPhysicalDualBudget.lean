import LorentzMirror.Affine.UnsignedProjectedTrace
import LorentzMirror.Affine.PhysicalIncidence

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw
open Moments Retention DirectedNetwork

noncomputable section

variable {d : ℕ} (V : CutVolume d) (core : Finset (Site d))
  (a : VolumeFairProfile V)

set_option quotPrecheck false in
local notation "ω₀" => profileEnvironment V.sites a.1

/-- The four-term affine dual inequality on the actual unsigned
posterior. Each outcome uses its own physical graph for the residual
and flux. Only the trace is evaluated on the common reference graph. -/
theorem unsigned_physical_trial_dual_budget (R : V.Orientation ω₀ core)
    (project : (V.Interior ω₀ core → ℝ) →ₗ[ℝ] (V.Interior ω₀ core → ℝ))
    (p : ℝ) (axis : Fin d) (depth : ℕ) (A C M : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (dev : ∀ t, ∑ x, (t x - project t x)^2 ≤ A * (V.directed ω₀ core R).energy t)
    (mean : ∀ t x, (project t x)^2 ≤ M * (V.directed ω₀ core R).energy t)
    (cov : ∀ w : V.Arrow ω₀ core R → ℝ,
      (∫ u, (∑ e, w e * unsignedReferenceSign V core a R u e)^2
        ∂cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a)) ≤ C * ∑ e, (w e)^2)
    (F : VolumeFairProfile V → ℝ) (hF : ∀ u, 0 ≤ F u) :
    let U := unsignedFibre V core a
    let μ := cond (fairProfileLaw V.sites V.cuts p) (U : Set (VolumeFairProfile V))
    let G := V.directed ω₀ core R
    let η (u : VolumeFairProfile V) := profileEnvironment V.sites u.1
    let s (u : VolumeFairProfile V) := V.pathSignsOfHalfSigns (η u) u.2
    let O (u : VolumeFairProfile V) := V.orientationFromSigns (η u) core (s u)
    let N (u : VolumeFairProfile V) := V.directed (η u) core (O u)
    let k (u : VolumeFairProfile V) := Affine.CutVolume.increment V (η u) core (s u) axis p
    let r (u : VolumeFairProfile V) := remaining (N u) (k u) depth
    let w (u : VolumeFairProfile V) := (N u).fluxWeight (k u) (trial (N u) (k u) depth)
    (∀ (u : VolumeFairProfile V) (hu : u ∈ U),
      let H :=
        unsignedReport_common V core a u (Finset.mem_filter.mp hu).2.2.symm
      ∀ t : V.Interior (η u) core → ℝ,
        let v := project (t ∘ H.interiorEquiv) ∘ H.interiorEquiv.symm
        (∑ e ∈ (N u).regularEdges, w u e *
          (zeroExtend v ((N u).tail e) - zeroExtend v ((N u).head e)))^2 ≤ F u * (N u).energy t) →
    (∫ u, dualEnergy (N u) (V.reachesGround (η u) core (O u)) (r u) ∂μ) ≤
      4 * (A * (∫ u, ∑ x, (r u x)^2 ∂μ) +
        C * M * (∑ e : V.Arrow ω₀ core R, (p * V.displacement ω₀ core R axis e)^2) +
        (2 + 2 * (2*d : ℕ) * A) * (∫ u, ∑ e ∈ (N u).boundaryEdges, (w u e)^2 ∂μ) +
        ∫ u, F u ∂μ) := by
  intro U μ G η s O N k r w routed
  let q := unsignedProjectedCharge V core a R project p axis
  let S (u : VolumeFairProfile V) := dualEnergy G (V.reachesGround ω₀ core R) (q u)
  let D : ℝ := (2*d : ℕ)
  let budget (u : VolumeFairProfile V) := A * (∑ x, (r u x)^2) + S u +
    (2+2*D*A) * (∑ e ∈ (N u).boundaryEdges, (w u e)^2) + F u
  have hpoint (u : VolumeFairProfile V) (hu : u ∈ U) :
      dualEnergy (N u) (V.reachesGround (η u) core (O u)) (r u) ≤ 4 * budget u := by
    let H := unsignedReport_common V core a u (Finset.mem_filter.mp hu).2.2.symm
    let J := H.interiorEquiv
    let P (t : V.Interior (η u) core → ℝ) := project (t ∘ J) ∘ J.symm
    have htest (t : V.Interior (η u) core → ℝ) : (t ∘ J) ∘ J.symm = t := by
      funext x
      simp
    have hE (t : V.Interior (η u) core → ℝ) : (N u).energy t = G.energy (t ∘ J) := by
      have h := H.pull_energy (O u) (t ∘ J)
      rw [htest t] at h
      refine h.trans ?_
      exact Affine.CutVolume.energyPair_eq_of_orientation V ω₀ core (H.pullOrientation (O u)) R _ _
    have hdev (t : V.Interior (η u) core → ℝ) :
        (∑ x, (t x - P t x)^2) ≤ A * (N u).energy t := by
      rw [hE]
      have he := J.sum_comp (fun x => (t x - P t x)^2)
      rw [← he]
      simpa [P, Function.comp_apply] using dev (t ∘ J)
    have hsign (t : V.Interior (η u) core → ℝ) :
        ((∑ e, k u e * (zeroExtend (P t) ((N u).tail e) +
           zeroExtend (P t) ((N u).head e))) / 2)^2 ≤ S u * (N u).energy t := by
      have he := pair_unsignedProjectedCharge V core a R project p axis u hu (t ∘ J)
      change (∑ x, t (J x) * q u x) = ∑ e, k u e *
        (zeroExtend (P t) ((N u).tail e) + zeroExtend (P t) ((N u).head e)) / 2 at he
      rw [Finset.sum_div, ← he, hE]
      have ht := pair_le_dualEnergy G (V.reachesGround ω₀ core R) (q u) (t ∘ J)
      change |∑ x, t (J x) * q u x| ≤ √(S u) * √(G.energy (t ∘ J)) at ht
      have hs : 0 ≤ S u := G.energy_nonneg _
      have hz := pow_le_pow_left₀ (abs_nonneg _) ht 2
      simpa only [sq_abs,mul_pow,Real.sq_sqrt hs, Real.sq_sqrt (G.energy_nonneg _)] using hz
    have hb := V.orientationFromSigns_balanced (η u) core (s u)
    have hg := V.reachesGround (η u) core (O u)
    have hr : (N u).residualCharge (k u) (trial (N u) (k u) depth) = r u :=
      outFlux_sub_dirichlet (N u) ((N u).reachesSink_of_balanced hb hg) _ _
    have hh := (N u).projected_residual_dual_le hg hb (k u) (trial (N u) (k u) depth)
      P A D (S u) (F u) hA (by positivity) (G.energy_nonneg _) (hF u)
      (Affine.CutVolume.totalDegree_le_ports V (η u) core (O u)) hdev hsign (routed u hu)
    rw [hr] at hh
    exact hh
  have hi (f : VolumeFairProfile V → ℝ) : Integrable f μ :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  have hU : ∀ᵐ u ∂μ, u ∈ U := ae_cond_mem (U : Set (VolumeFairProfile V)).toFinite.measurableSet
  change (∫ u, dualEnergy (N u) _ (r u) ∂μ) ≤ _
  apply (integral_mono_ae (hi _) (hi _) (hU.mono hpoint)).trans
  unfold budget
  rw [integral_const_mul,integral_add (hi _) (hi _),integral_add (hi _) (hi _),
    integral_add (hi _) (hi _),integral_const_mul,integral_const_mul]
  have htrace := unsigned_projected_trace_le V core a R project p axis C M hC hM mean cov
  change (∫ u, S u ∂μ) ≤ _ at htrace
  linarith

end
end LorentzMirror.Affine.Raw
