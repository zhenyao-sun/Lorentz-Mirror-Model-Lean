import LorentzMirror.Escape.Retention.PlaneProbeGlobalAtom
import LorentzMirror.Escape.Retention.PlaneProbeSelectedMass
import LorentzMirror.Escape.Retention.ProbePivotCharge

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] [Nonempty I] {d N R B k : ℕ}
variable {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

theorem freshTransverseProb_le_density {p : ℝ} (hd : 2 ≤ d) (hp : 0 ≤ p) :
    freshTransverseProb d p ≤ p := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold freshTransverseProb
  apply (div_le_iff₀ (by linarith : 0 < 2*(d : ℝ)-1)).mpr
  nlinarith only [hp]

/-- The two late first-unsafe costs for the actual early-selected
killed law, retaining the inverse available-box count. -/
theorem selectedBoxMass_late_charges_le
    (origin : I → Site d) (hRB : R ≤ B)
    (hface : ∀ {a y : UnionVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1) (hBp : 1 ≤ (B : ℝ)*p)
    (axis : Fin k ⊕ Bool ≃ Fin d) (initial : I → Port d) (offset : I → Site d)
    (start : I → Fin B × Fin B → UnionVelocity width)
    (hstart : ∀ j x, (start j x).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ j x, unionPhysicalSite (lower := lower) (positive := positive) (start j x).1 =
      offset j + probePlaneFrame axis ((x.1.val : ℤ),(x.2.val : ℤ),0))
    (hport : ∀ j x, (start j x).2 = initial j)
    (old : Finset (Σ j, ClippedGrid (width j))) (T W : ℕ) (hW : ∀ j i, width j i ≤ W) :
    let mass := report.selectedBoxMass p (desiredAxes axis) N R start
    let m := fun n => (propagateMass (report.exteriorLinks.forwardMatrix p))^[n] mass
    let cap := p^(k+2)/(Fintype.card I : ℝ)
    (∑ n ∈ Finset.range T, ∑ x ∈ old, ∑ v : Port d, m n (x,v)) +
      p*(∑ n ∈ Finset.range T, ∑ x ∈ Finset.univ.filter report.transversePivot,
        ∑ v : Port d, m n (x,v))
    ≤ (T : ℝ)*(old.card : ℝ)*(2*d : ℝ)*cap +
      p*((T : ℝ)*((Fintype.card I*(2*d)*W^(d-1) : ℕ) : ℝ)*(2*d : ℝ)*cap) := by
  intro mass m cap
  have ht := (transverseProb_mem hd ⟨hp.1.le,hp.2⟩).1
  have hscale := plane_atom_at_density_scale B k ht (freshTransverseProb_le_density hd hp.1.le) hBp
  have hcap (y : UnionVelocity width) : mass y ≤ cap :=
    (report.selectedArrivalUniformBoxesAtom_le origin hRB hface hd hp axis initial offset
      start hstart hsite hport y).trans (div_le_div_of_nonneg_right hscale (by positivity))
  have hc : 0 ≤ cap := div_nonneg (pow_nonneg hp.1.le _) (by positivity)
  exact add_le_add (report.exteriorLinks.fresh_previous_sites_visit_mass_le
    ⟨hp.1.le,hp.2⟩ old T mass cap hc hcap)
    (report.transversePivot_charge_le W hW ⟨hp.1.le,hp.2⟩ T mass cap hc hcap)

/-- Actual selected survival estimate from the uniform clipped
starting planes, using the normalized atom and total mass directly. -/
theorem selectedBoxMass_survival_le
    (origin : I → Site d) (hRB : R ≤ B)
    (hface : ∀ {a y : UnionVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p κ : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1) (hκ : 0 < κ) (hBp : 1 ≤ (B : ℝ)*p)
    (axis : Fin k ⊕ Bool ≃ Fin d) (initial : I → Port d) (offset : I → Site d)
    (start : I → Fin B × Fin B → UnionVelocity width)
    (hstart : ∀ j x, (start j x).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ j x, unionPhysicalSite (lower := lower) (positive := positive) (start j x).1 =
      offset j + probePlaneFrame axis ((x.1.val : ℤ),(x.2.val : ℤ),0))
    (hport : ∀ j x, (start j x).2 = initial j)
    (hwidth : ∀ j i, 0 < width j i) (hclip : ∀ j i, width j i ≤ 3*B)
    (arm : report.exteriorLinks.UnionArmedRows)
    (harms : ∀ j, κ*(B : ℝ)^(d-1)/((B : ℝ)*p) ≤ (arm.rows j).card) (m blocks : ℕ) :
    let α := (3 : ℝ)^(d-1)/κ
    let C := 2+16*(d : ℝ)^2*(1+2*α)+16*(d : ℝ)*α
    3960*C*(B : ℝ)^3*p^2 ≤ ((m+1 : ℕ) : ℝ) →
    (∑ x, report.selectedBoxMass p (desiredAxes axis) N R start x *
      (report.exteriorLinks.forwardApply p)^[2*m*blocks] (fun _ => 1) x) ≤
      (1/2 : ℝ)^blocks * Real.sqrt (p^(k+2)*((3*B : ℕ) : ℝ)^d*(2*d : ℝ)) := by
  have hB : 0 < B := by
    by_contra! hz
    have : B = 0 := Nat.eq_zero_of_le_zero hz
    simp [this] at hBp
    linarith only [hBp]
  have ht := (transverseProb_mem hd ⟨hp.1.le,hp.2⟩).1
  have hscale := plane_atom_at_density_scale B k ht (freshTransverseProb_le_density hd hp.1.le) hBp
  refine report.exteriorLinks.clippedUnion_survival_of_atom_cap B hwidth hclip hd p κ
    ⟨hp.1.le,hp.2⟩ hκ hBp report.exteriorLinks_internal arm harms m blocks
    (report.selectedBoxMass p (desiredAxes axis) N R start) (p^(k+2)) (pow_nonneg hp.1.le _)
    (report.selectedBoxMass_nonneg ⟨hp.1.le,hp.2⟩ _ _ _ _)
    (report.selectedBoxMass_sum_le_one hB ⟨hp.1.le,hp.2⟩ _ _ _ _) ?_
  intro y
  exact (report.selectedArrivalUniformBoxesAtom_le origin hRB hface hd hp axis initial offset
    start hstart hsite hport y).trans (div_le_div_of_nonneg_right hscale (by positivity))

end LorentzMirror.Retention.ClippedUnionExterior
