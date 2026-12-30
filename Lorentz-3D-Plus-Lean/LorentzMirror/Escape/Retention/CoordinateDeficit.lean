import LorentzMirror.Foundation.Model
import Mathlib.Data.Finset.Max

namespace LorentzMirror.Retention

open scoped Classical

/-- The step entering `point (k + 1)` uses a previously listed coordinate on
its axis. The list consists of the initial values and values seen on the trail. -/
def CoordinateCoincidence (point : ℕ → Site d) (axis : ℕ → Fin d)
    (old : Fin d → Set ℤ) (k : ℕ) : Prop :=
  point (k + 1) (axis k) ∈ old (axis k) ∨
    ∃ j ≤ k, point j (axis k) = point (k + 1) (axis k)

/-- A trail ending at old coordinate values has at least one coincidence on
every axis used, if its last arrival is included. Distinct axes charge
separate steps, even for trails with repeated vertices. -/
theorem axes_card_le_coincidences (point : ℕ → Site d) (axis : ℕ → Fin d)
    (old : Fin d → Set ℤ) (n : ℕ)
    (hstep : ∀ k < n, ∀ i ≠ axis k, point (k + 1) i = point k i)
    (hfinal : ∀ i, point n i ∈ old i) :
    ((Finset.range n).image axis).card ≤
      ((Finset.range n).filter (CoordinateCoincidence point axis old)).card := by
  classical
  let coinc := (Finset.range n).filter (CoordinateCoincidence point axis old)
  apply le_trans (Finset.card_le_card (t := coinc.image axis) ?_) Finset.card_image_le
  intro i hi
  obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hi
  let steps := (Finset.range n).filter fun j => axis j = i
  have hs : steps.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hki⟩⟩
  let j := steps.max' hs
  have hj := Finset.mem_filter.mp (Finset.max'_mem steps hs)
  have hlast : ∀ t, j + 1 ≤ t → t ≤ n → point t i = point (j + 1) i := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro hlow hhigh
      by_cases heq : t = j
      · subst t
        rfl
      · have ht : t ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have hne : i ≠ axis t := by
          intro he
          have hbound : t ≤ j := Finset.le_max' steps t (Finset.mem_filter.mpr ⟨ht, he.symm⟩)
          omega
        rw [hstep t (Finset.mem_range.mp ht) i hne, ih (by omega) (by omega)]
  have hknown : point (j + 1) i ∈ old i :=
    hlast n (Finset.mem_range.mp hj.1) le_rfl ▸ hfinal i
  refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj.1, Or.inl ?_⟩, hj.2⟩
  rw [show axis j = i from hj.2]
  exact hknown

/-- Omitting the final arrival loses at most one charge. In particular a trail
using three axes and ending at old values has two internal coincidences. -/
theorem axes_card_le_internal_coincidences_add_one (point : ℕ → Site d)
    (axis : ℕ → Fin d) (old : Fin d → Set ℤ) (n : ℕ)
    (hstep : ∀ k < n + 1, ∀ i ≠ axis k, point (k + 1) i = point k i)
    (hfinal : ∀ i, point (n + 1) i ∈ old i) :
    ((Finset.range (n + 1)).image axis).card ≤
      ((Finset.range n).filter (CoordinateCoincidence point axis old)).card + 1 := by
  classical
  apply (axes_card_le_coincidences point axis old (n + 1) hstep hfinal).trans
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (fun h =>
      (Nat.lt_irrefl n) (Finset.mem_range.mp (Finset.mem_filter.mp h).1))]
  · exact Nat.le_succ _

end LorentzMirror.Retention
