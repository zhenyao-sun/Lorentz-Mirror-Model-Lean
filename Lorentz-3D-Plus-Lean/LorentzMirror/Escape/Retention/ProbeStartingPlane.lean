import LorentzMirror.Escape.Retention.PlaneProbePhysicalClock
import LorentzMirror.Escape.Retention.ProbeLineExclusions

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- Physical coordinate to site for the uniformly sampled starting
plane. Its two coordinates follow the two axes of the plane frame. -/
def probePlaneStart {d k B : ℕ} (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d)
    (u : Fin B × Fin B) : Site d :=
  origin + probePlaneFrame frame ((u.1.val : ℤ),(u.2.val : ℤ),0)

/-- A prescribed parallel row in the initial flight direction can
capture at most `B` of the `B²` uniformly sampled plane points.
The bound holds for either sign of the starting velocity. -/
theorem probePlaneStart_parallel_row_count {d k B : ℕ}
    (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d)
    (row : ProbeLine d) (haxis : row.axis = frame (.inr true)) :
    (Finset.univ.filter (fun u : Fin B × Fin B => row.Contains (probePlaneStart frame origin u))).card
      ≤ B := by
  classical
  let S := Finset.univ.filter
    (fun u : Fin B × Fin B => row.Contains (probePlaneStart frame origin u))
  have hside : frame (.inr false) ≠ row.axis := by
    rw [haxis]
    exact fun h => by cases frame.injective h
  have hfixed (u : ↥S) : origin (frame (.inr false)) + (u.val.2.val : ℤ) =
      row.base (frame (.inr false)) := by
    have h := (Finset.mem_filter.mp u.property).2 _ hside
    simpa [probePlaneStart,probePlaneFrame] using h
  let f (u : ↥S) := u.val.1
  have hinj : Function.Injective f := by
    intro u v huv
    have h2 : u.val.2 = v.val.2 := by
      apply Fin.ext
      have he := (hfixed u).trans (hfixed v).symm
      omega
    exact Subtype.ext (Prod.ext huv h2)
  simpa only [S,Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- Union bound for starting on any prescribed old line. It includes
all starting sites on such lines, so any separately forbidden old
sites on those lines incur no additional charge. -/
theorem probePlaneStart_old_rows_count {d k B : ℕ}
    (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d)
    (listed : Finset (ProbeLine d))
    (haxis : ∀ row ∈ listed, row.axis = frame (.inr true)) :
    (Finset.univ.filter (fun u : Fin B × Fin B =>
      ∃ row ∈ listed, row.Contains (probePlaneStart frame origin u))).card ≤ listed.card*B := by
  classical
  let S (row : ProbeLine d) := Finset.univ.filter (fun u : Fin B × Fin B =>
    row.Contains (probePlaneStart frame origin u))
  have hsub : Finset.univ.filter (fun u : Fin B × Fin B =>
      ∃ row ∈ listed, row.Contains (probePlaneStart frame origin u)) ⊆ listed.biUnion S := by
    intro u hu
    obtain ⟨row,hr,hp⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨row,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  calc
    _ ≤ (listed.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ row ∈ listed, (S row).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ listed, B := Finset.sum_le_sum fun row hrow =>
      probePlaneStart_parallel_row_count frame origin row (haxis row hrow)
    _ = _ := by simp [nsmul_eq_mul]

/-- The normalized initial collision probability is at most the
number of old parallel rows divided by the side of the plane. -/
theorem probePlaneStart_old_rows_mass_le {d k B : ℕ}
    (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d)
    (listed : Finset (ProbeLine d))
    (haxis : ∀ row ∈ listed, row.axis = frame (.inr true)) (hB : 0 < B) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin B × Fin B =>
      ∃ row ∈ listed, row.Contains (probePlaneStart frame origin u)), (1 : ℝ)/(B : ℝ)^2)
      ≤ (listed.card : ℝ)/B := by
  let S := Finset.univ.filter (fun u : Fin B × Fin B =>
    ∃ row ∈ listed, row.Contains (probePlaneStart frame origin u))
  change (∑ _ ∈ S, (1 : ℝ)/(B : ℝ)^2) ≤ _
  have hc : (S.card : ℝ) ≤ (listed.card : ℝ)*B := by
    exact_mod_cast probePlaneStart_old_rows_count (B := B) frame origin listed haxis
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  field_simp

end LorentzMirror.Retention
