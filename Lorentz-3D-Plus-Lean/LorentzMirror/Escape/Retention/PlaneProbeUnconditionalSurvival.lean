import LorentzMirror.Escape.Retention.PlaneProbeSelectedContinuation
import LorentzMirror.Escape.Retention.PlaneProbeKilledSelectionTail

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] [Nonempty I] {d n R B k : ℕ}
variable {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem wordPayoff_le_one_reward {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (reward : UnionVelocity width → ℝ) (hr : ∀ x, reward x ≤ 1)
    (w : List (Port d)) (x : UnionVelocity width) :
    report.exteriorLinks.wordPayoff p reward w x ≤
      report.exteriorLinks.wordPayoff p (fun _ => 1) w x := by
  induction w generalizing x with
  | nil => exact hr _
  | cons b w ih =>
      simp only [wordPayoff]
      apply mul_le_mul_of_nonneg_left _ (freshScatter_nonneg hp _ _)
      cases report.exteriorLinks.move (x.1,b) with
      | none => exact le_rfl
      | some y => exact ih (y.1,y.2.opposite)

/-- Unconditional fresh survival from the uniform physical starting
planes. Rejected words are charged once at R; the passing word mass
continues without any renormalization. -/
theorem freshUniformPlane_survival_le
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
    (∑ j, (1/(Fintype.card I : ℝ)) * ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
      (report.exteriorLinks.forwardApply p)^[R+2*m*blocks] (fun _ => 1) (start j x)) ≤
      (2 : ℝ)^(n+1) * Real.exp (-(freshTransverseProb d p*(R : ℝ))/2) +
      ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^n +
      (1/2 : ℝ)^blocks * Real.sqrt (p^(k+2)*((3*B : ℕ) : ℝ)^d*(2*d : ℝ)) := by
  intro α C hm
  let bound := (2 : ℝ)^(n+1) * Real.exp (-(freshTransverseProb d p*(R : ℝ))/2) +
      ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^n
  let s := 2*m*blocks
  let reward := (report.exteriorLinks.forwardApply p)^[s] (fun _ => 1)
  let desired := desiredAxes axis
  have hp' : p ∈ Set.Icc 0 1 := ⟨hp.1.le,hp.2⟩
  have hB : 0 < (B : ℝ) := by
    by_contra! h
    have hzero : (B : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hzero,zero_mul] at hBp
    norm_num at hBp
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr (y) : reward y ≤ 1 := by
    unfold reward
    rw [report.exteriorLinks.forwardApply_iterate_eq_word_sum]
    exact report.exteriorLinks.wordPayoff_sum_le_one hp' s y
  let mass := report.selectedBoxMass p desired (n+1) R start
  have hstep (j) (x : Fin B × Fin B) :
      (report.exteriorLinks.forwardApply p)^[R+s] (fun _ => 1) (start j x) ≤
        bound + ∑ y, report.selectedArrivalMass p desired (n+1) R (start j x) y * reward y := by
    let a := start j x
    have hfail := report.killedSelectionFailure_le origin B hface hd hp' j a (hstart j x)
      desired n R hRB
    rw [Function.iterate_add_apply,report.exteriorLinks.forwardApply_iterate_eq_word_sum]
    have hsub (w : ProbeWords d R) :
        report.exteriorLinks.wordPayoff p reward w.ports a ≤
          (if ¬ selectedProbeWord a.2 w.ports (n+1) desired then
            report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports a else 0) +
          (if selectedProbeWord a.2 w.ports (n+1) desired then
            report.exteriorLinks.wordPayoff p reward w.ports a else 0) := by
      by_cases hs : selectedProbeWord a.2 w.ports (n+1) desired
      · simp [hs]
      · simpa only [hs,not_false_eq_true,ite_true,ite_false,add_zero] using
          report.wordPayoff_le_one_reward hp' reward hr w.ports a
    refine (Finset.sum_le_sum fun w _ => hsub w).trans ?_
    rw [Finset.sum_add_distrib]
    apply add_le_add hfail
    unfold selectedArrivalMass
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (UnionVelocity width)))]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h : selectedProbeWord a.2 w.ports (n+1) desired
    · simp only [a] at h
      simp only [a,h,ite_true]
      exact (report.exteriorLinks.wordPayoff_eq_sum_endpoints p reward w.ports a).le
    · simp only [a] at h
      simp [a,h]
  change _ ≤ bound + _
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep j x) (by positivity))
      (by positivity)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib]
  have hconst :
      (∑ _ : I, (1/(Fintype.card I : ℝ)) * ∑ _ : Fin B × Fin B, (1/(B : ℝ)^2)*bound) = bound := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    field_simp
  rw [hconst]
  refine add_le_add le_rfl ?_
  have he (j : I) :
      (1/(Fintype.card I : ℝ)) * (∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
        ∑ y, report.selectedArrivalMass p desired (n+1) R (start j x) y * reward y) =
        ∑ y, ((1/(Fintype.card I : ℝ)) * ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
          report.selectedArrivalMass p desired (n+1) R (start j x) y) * reward y := by
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ y, mass y * reward y) ≤ _
  exact report.selectedBoxMass_survival_le origin hRB hface hd hp hκ hBp axis initial offset
    start hstart hsite hport hwidth hclip arm harms m blocks hm

end LorentzMirror.Retention.ClippedUnionExterior
