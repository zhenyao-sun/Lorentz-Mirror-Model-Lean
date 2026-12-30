import LorentzMirror.Foundation.Model
import Mathlib.Tactic

/-! Coordinate geometry for the ordered seed trial. Indices are trial order;
`axis` transports them to the actual axes of the lattice. -/

namespace LorentzMirror.Escape.RootLate

structure SeedTrial (d : ℕ) where
  axis : Fin d ≃ Fin d
  seed : Site d
  displacement : Fin d → ℤ
  displacement_ne : ∀ j, displacement j ≠ 0

def SeedTrial.corner {d : ℕ} (s : SeedTrial d) (n : ℕ) : Site d :=
  fun i => s.seed i + if (s.axis.symm i).val < n then s.displacement (s.axis.symm i) else 0

def SeedTrial.onSegment {d : ℕ} (s : SeedTrial d) (j : Fin d) (z : ℤ) : Site d :=
  Function.update (s.corner j) (s.axis j) (s.seed (s.axis j) + z)

theorem SeedTrial.corner_axis {d : ℕ} (s : SeedTrial d) (n : ℕ) (i : Fin d) :
    s.corner n (s.axis i) = s.seed (s.axis i) + if i.val < n then s.displacement i else 0 := by
  simp [corner]

theorem SeedTrial.onSegment_axis {d : ℕ} (s : SeedTrial d) (i j : Fin d) (z : ℤ) :
    s.onSegment j z (s.axis i) = s.seed (s.axis i) +
      if i = j then z else if i < j then s.displacement i else 0 := by
  by_cases h : i = j
  · subst i
    simp [onSegment]
  · have hh : s.axis i ≠ s.axis j := fun he => h (s.axis.injective he)
    simp [onSegment, Function.update_of_ne hh, s.corner_axis, h]

theorem SeedTrial.onSegment_zero {d : ℕ} (s : SeedTrial d) (j : Fin d) :
    s.onSegment j 0 = s.corner j := by
  ext i
  obtain ⟨i, rfl⟩ := s.axis.surjective i
  rw [s.onSegment_axis, s.corner_axis]
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

theorem SeedTrial.onSegment_end {d : ℕ} (s : SeedTrial d) (j : Fin d) :
    s.onSegment j (s.displacement j) = s.corner (j.val + 1) := by
  ext i
  obtain ⟨i, rfl⟩ := s.axis.surjective i
  rw [s.onSegment_axis, s.corner_axis]
  by_cases h : i = j
  · subst i
    simp
  · have hval : i.val ≠ j.val := fun he => h (Fin.ext he)
    have he : i.val < j.val + 1 ↔ i < j := by
      change i.val < j.val + 1 ↔ i.val < j.val
      omega
    simp [h, he]

/-- Distinct trial lengths are recoverable from the arrival after the final
turn, even with the fixed outgoing step included. -/
theorem SeedTrial.endpoint_displacement_inj {d : ℕ} (s t : SeedTrial d)
    (ha : s.axis = t.axis) (hs : s.seed = t.seed) (v : Site d)
    (h : s.corner d + v = t.corner d + v) : s.displacement = t.displacement := by
  funext i
  have h₁ := congrFun h (s.axis i)
  change s.corner d (s.axis i) + v (s.axis i) = t.corner d (s.axis i) + v (s.axis i) at h₁
  rw [s.corner_axis, ha, t.corner_axis, hs, if_pos i.isLt] at h₁
  omega

/-- Meeting an earlier segment requires the end of that segment and the
start of the next. Nonadjacent segments are disjoint. -/
theorem SeedTrial.meeting_segments {d : ℕ} (s : SeedTrial d)
    {i j : Fin d} {a b : ℤ} (hij : i < j) (h : s.onSegment i a = s.onSegment j b) :
    j.val = i.val + 1 ∧ a = s.displacement i ∧ b = 0 := by
  have hi := congrFun h (s.axis i)
  have hj := congrFun h (s.axis j)
  have hne : i ≠ j := ne_of_lt hij
  rw [s.onSegment_axis, s.onSegment_axis, if_pos rfl, if_neg hne, if_pos hij] at hi
  rw [s.onSegment_axis, s.onSegment_axis, if_neg hne.symm, if_neg (not_lt_of_ge hij.le), if_pos rfl] at hj
  refine ⟨?_, by omega, by omega⟩
  by_contra! hn
  have hl : i.val + 1 < j.val := by
    change i.val < j.val at hij
    omega
  let k : Fin d := ⟨i.val + 1, hl.trans j.isLt⟩
  have hik : i < k := by change i.val < i.val + 1; omega
  have hkj : k < j := hl
  have hk := congrFun h (s.axis k)
  rw [s.onSegment_axis, s.onSegment_axis, if_neg (ne_of_gt hik), if_neg (not_lt_of_ge hik.le),
    if_neg (ne_of_lt hkj), if_pos hkj] at hk
  exact s.displacement_ne k (by omega)

/-- An axis-parallel line is given by its direction and a site on the line. -/
def onLine {d : ℕ} (i : Fin d) (x y : Site d) : Prop :=
  ∀ k, k ≠ i → y k = x k

theorem SeedTrial.end_avoids_transverse_line {d : ℕ} (s : SeedTrial d) (j : Fin d)
    (c : Fin d) (x : Site d) (h : c ≠ s.axis j)
    (hv : s.seed (s.axis j) + s.displacement j ≠ x (s.axis j)) :
    ¬ onLine c x (s.corner (j.val + 1)) := by
  intro hm
  apply hv
  have hc := hm (s.axis j) (Ne.symm h)
  rw [← s.onSegment_end, s.onSegment_axis, if_pos rfl] at hc
  exact hc

theorem SeedTrial.later_avoids_old_parallel {d : ℕ} (s : SeedTrial d)
    {k j : Fin d} (hkj : k < j) (x : Site d) (z : ℤ)
    (hv : s.seed (s.axis k) + s.displacement k ≠ x (s.axis k)) :
    ¬ onLine (s.axis j) x (s.onSegment j z) := by
  intro hm
  have hne := ne_of_lt hkj
  have he := hm (s.axis k) (fun h => hne (s.axis.injective h))
  rw [s.onSegment_axis, if_neg hne, if_pos hkj] at he
  exact hv he

theorem SeedTrial.later_avoids_old_mark {d : ℕ} (s : SeedTrial d)
    {k j : Fin d} (hkj : k < j) (x : Site d) (z : ℤ)
    (hv : s.seed (s.axis k) + s.displacement k ≠ x (s.axis k)) :
    s.onSegment j z ≠ x := by
  intro h
  apply s.later_avoids_old_parallel hkj x z hv
  simp [onLine, h]

end LorentzMirror.Escape.RootLate
