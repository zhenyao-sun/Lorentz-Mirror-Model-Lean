import LorentzMirror.Escape.RootLate.SeedTrace
import LorentzMirror.Escape.Coefficient.PhysicalRunStarts

open SimpleGraph
open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

/-- Every positive-duration physical flight contributes its axis to the
compressed trace, irrespective of the pattern of other marks. -/
theorem physical_axis_mem_compressed {d N t : ℕ} {s : State d} {η : MarkedEnvironment d}
    (hη : ValidMarks η) (hd : 0 < d) (ht : t < N) :
    (walk s η t).2.1 ∈ axesOf (compressedWalk s η N hη) (compressedGraph_axisAligned hη) hd := by
  obtain ⟨j,hj,hlo,hhi⟩ := compressedTime_covers (s := s) (η := η) ht
  let w := compressedWalk s η N hη
  let hG := compressedGraph_axisAligned (s := s) (N := N) hη
  have hjw : j < w.length := by simpa [w,compressedWalk_length hη] using hj
  rw [compressed_axis_covers hη hj hlo hhi]
  apply Finset.mem_image.mpr
  refine ⟨j,Finset.mem_range.mpr hjw,?_⟩
  by_contra hne
  apply compressedPoint_ne hη hj
  funext i
  by_cases hi : i = compressedAxis s η N j
  · subst i
    have he := walkAxis_off w hG hd hjw (compressedAxis s η N j) (Ne.symm hne)
    rw [show w.getVert (j+1) = compressedPoint s η N (j+1) from
      compressedWalk_getVert hη (Nat.succ_le_of_lt hj),
      show w.getVert j = compressedPoint s η N j from compressedWalk_getVert hη hj.le] at he
    exact he
  · exact compressedPoint_axial hη hj hi

/-- A compressed trace beginning at an actual successful seed contains
all coordinate axes as soon as it has traversed the prescribed flights. -/
theorem successful_trial_axes_all {d N : ℕ} (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (incoming : Port d) (len : Fin d → ℕ)
    (h : ∀ j, 0 < len j) (η : MarkedEnvironment d) (hη : ValidMarks η)
    (htrial : η ∈ trialEvent axis x forward incoming ⟨0,hd⟩ len h)
    (hlength : ∀ j : Fin d, cumulativeLength len j.val < N) :
    let s : State d := (x,trialPort axis forward ⟨0,hd⟩)
    axesOf (compressedWalk s η N hη) (compressedGraph_axisAligned hη) hd = Finset.univ := by
  intro s
  apply Finset.eq_univ_of_forall
  intro i
  obtain ⟨j,rfl⟩ := axis.surjective i
  have hfirst : stateAt (matchingField η) (x - incoming.displacement,incoming) 1 = s := by
    change step (matchingField η) (x - incoming.displacement,incoming) = _
    simp only [step,sub_add_cancel]
    exact Prod.ext rfl htrial.1.2
  have hstate := trial_frozenCorner hd axis x forward incoming len h η htrial
    hη j.val j.isLt
  rw [Retention.stateAt_add,hfirst] at hstate
  have hAxis : (walk s η (cumulativeLength len j.val)).2.1 = axis j :=
    congrArg (fun q : State d => q.2.1) hstate
  rw [← hAxis]
  exact physical_axis_mem_compressed hη hd (hlength j)

end LorentzMirror.Escape.RootLate
