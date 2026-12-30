import LorentzMirror.Escape.Retention.PlaneProbeScheduleAtom
import LorentzMirror.Escape.Retention.PlaneProbeSelectedLaw

namespace LorentzMirror.Retention

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators

variable {d k N R B : ℕ}

/-- The actual free selected submass from a uniform plane has the
globally normalized deterministic-clock atom cap. -/
theorem selectedFreePlaneAtom_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1)
    (axis : Fin k ⊕ Bool ≃ Fin d) (initial : Port d)
    (relabel : Port d → Port d) (hr : ∀ b, (relabel b).1 = b.1)
    (offset target : Site d) :
    (∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
      ∑ w : ProbeWords d R, if selectedProbeWord initial w.ports N (desiredAxes axis) ∧
        offset + probePlaneFrame axis ((x.1.val : ℤ),(x.2.val : ℤ),0) +
          (w.ports.map fun b => (relabel b).displacement).sum = target
      then freeWordWeight p w.ports initial else 0) ≤
      (1/(B : ℝ)^2)*(freshTransverseProb d p)^k := by
  let Bweight := 1/(B : ℝ)^2
  have hB : 0 ≤ Bweight := by positivity
  have hf (x : Fin B × Fin B) := selected_free_sum_le_schedule_sum (N := N) (R := R)
    hd ⟨hp.1.le,hp.2⟩ initial (desiredAxes axis)
    (fun w => if offset + probePlaneFrame axis ((x.1.val : ℤ),(x.2.val : ℤ),0) +
        (w.map fun b => (relabel b).displacement).sum = target then 1 else 0)
    (fun w => by split <;> norm_num)
  have hx (x : Fin B × Fin B) :
      (1/(B : ℝ)^2) *
      (∑ w : ProbeWords d R, if selectedProbeWord initial w.ports N (desiredAxes axis) ∧
        offset + probePlaneFrame axis ((x.1.val : ℤ),(x.2.val : ℤ),0) +
          (w.ports.map fun b => (relabel b).displacement).sum = target
      then freeWordWeight p w.ports initial else 0) ≤
      ∑ s : PlaneProbeSchedule d N R, atomTerm p axis initial relabel offset target x s := by
    have h := mul_le_mul_of_nonneg_left (hf x) hB
    rw [Finset.mul_sum,Finset.mul_sum] at h
    rw [Finset.mul_sum]
    convert h using 1
    · apply Finset.sum_congr rfl
      intro w _
      by_cases hs : selectedProbeWord initial w.ports N (desiredAxes axis) <;>
        by_cases he : offset + probePlaneFrame axis ((x.1.val : ℤ),(x.2.val : ℤ),0) +
          (w.ports.map fun b => (relabel b).displacement).sum = target <;>
        simp [hs,he,Bweight]
    · apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s.valid (desiredAxes axis) <;>
        by_cases he : endpointSite axis initial relabel offset x s = target <;>
        simp only [endpointSite] at he <;>
        simp [atomTerm,endpointSite,hs,he,Bweight]
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  rw [Finset.sum_comm]
  exact scheduleAtom_le hd hp axis initial relabel hr offset target

namespace ClippedUnionExterior

variable {I : Type*} [Fintype I] {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

/-- Direct cap on the actual surviving selected mass from a single
uniform elementary plane in the early clipped envelope. -/
theorem selectedArrivalPlaneAtom_le
    (report : ClippedUnionExterior (width := width) lower positive)
    (origin : I → Site d) (hRB : R ≤ B)
    (hface : ∀ {a y : UnionVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1)
    (axis : Fin k ⊕ Bool ≃ Fin d) (initial : Port d) (j : I) (offset : Site d)
    (start : Fin B × Fin B → UnionVelocity width)
    (hstart : ∀ x, (start x).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ x, unionPhysicalSite (lower := lower) (positive := positive) (start x).1 =
      offset + probePlaneFrame axis ((x.1.val : ℤ),(x.2.val : ℤ),0))
    (hport : ∀ x, (start x).2 = initial) (y : UnionVelocity width) :
    (∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
      report.selectedArrivalMass p (desiredAxes axis) N R (start x) y) ≤
      (1/(B : ℝ)^2)*(freshTransverseProb d p)^k := by
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (report.selectedArrivalMass_le_free origin B hface (desiredAxes axis) N R hRB
      ⟨hp.1.le,hp.2⟩ j (start x) y (hstart x)) (by positivity)).trans ?_
  simp_rw [hport,hsite]
  exact selectedFreePlaneAtom_le hd hp axis initial (clippedPort (positive j)) (fun _ => rfl) offset _

private theorem wordPayoff_early_other_box
    (report : ClippedUnionExterior (width := width) lower positive)
    (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : UnionVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    (p : ℝ) (j : I) (y : UnionVelocity width) (hy : y.1.1 ≠ j)
    (w : List (Port d)) (m : ℕ) (hm : m + w.length ≤ B)
    (x : UnionVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j m) :
    report.exteriorLinks.wordPayoff p (fun z => if z = y then 1 else 0) w x = 0 := by
  induction w generalizing m x with
  | nil =>
      have hne : x ≠ y := fun h => hy (h ▸ hx.1)
      simp [wordPayoff,hne]
  | cons b w ih =>
      simp only [wordPayoff]
      cases hmove : report.exteriorLinks.move (x.1,b) with
      | none => simp
      | some next =>
          have hlt : m < B := by simp only [List.length_cons] at hm; omega
          have hnext := (report.earlyEnvelope_live_step origin B hface hlt hx hmove).1
          have hnextm : m+1+w.length ≤ B := by simp only [List.length_cons] at hm; omega
          simp only [Option.elim_some]
          rw [ih (m+1) hnextm (next.1,next.2.opposite) hnext,mul_zero]

/-- Actual averaging over the available boxes keeps the inverse box
count. Up to the selection clock each surviving word retains its label. -/
theorem selectedArrivalUniformBoxesAtom_le
    (report : ClippedUnionExterior (width := width) lower positive)
    (origin : I → Site d) (hRB : R ≤ B)
    (hface : ∀ {a y : UnionVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1)
    (axis : Fin k ⊕ Bool ≃ Fin d) (initial : I → Port d) (offset : I → Site d)
    (start : I → Fin B × Fin B → UnionVelocity width)
    (hstart : ∀ j x, (start j x).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ j x, unionPhysicalSite (lower := lower) (positive := positive) (start j x).1 =
      offset j + probePlaneFrame axis ((x.1.val : ℤ),(x.2.val : ℤ),0))
    (hport : ∀ j x, (start j x).2 = initial j) (y : UnionVelocity width) :
    (∑ j, (1/(Fintype.card I : ℝ)) * ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
      report.selectedArrivalMass p (desiredAxes axis) N R (start j x) y) ≤
      ((1/(B : ℝ)^2)*(freshTransverseProb d p)^k)/(Fintype.card I : ℝ) := by
  classical
  refine (Finset.sum_eq_single y.1.1 ?_ (fun hn => (hn (Finset.mem_univ _)).elim)).le.trans ?_
  · intro j _ hj
    have hz (x : Fin B × Fin B) :
        report.selectedArrivalMass p (desiredAxes axis) N R (start j x) y = 0 := by
      unfold selectedArrivalMass
      apply Finset.sum_eq_zero
      intro w _
      split
      · exact wordPayoff_early_other_box report origin B hface p j y (Ne.symm hj) w.ports 0
          (by simpa only [zero_add,ProbeWords.ports_length] using hRB) _ (hstart j x)
      · rfl
    simp [hz]
  · have h := report.selectedArrivalPlaneAtom_le origin hRB hface hd hp axis
      (initial y.1.1) y.1.1 (offset y.1.1) (start y.1.1) (hstart y.1.1)
      (hsite y.1.1) (hport y.1.1) y (N := N)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

end ClippedUnionExterior

end LorentzMirror.Retention
