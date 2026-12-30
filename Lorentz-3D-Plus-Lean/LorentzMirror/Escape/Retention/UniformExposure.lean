import LorentzMirror.Escape.Retention.MarkedExposure

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {ι C I : Type*} [Fintype ι] [Fintype C] [Fintype I]

/-- An enumerated finite marked exposure with one inactive completion type
for all active assignments has the uniform conditional law on the active
assignments. The event can specify any further recording of the assignment. -/
theorem markedProfileLaw_cond_product (p : ℝ) {flags : ι → Bool}
    (encode : C × I ↪ MarkedProfile ι d)
    (hflags : ∀ x, RespectsMarks flags (encode x))
    (W : Finset C)
    (hpos : markedProfileLaw ι d p (Finset.univ.map encode) ≠ 0) :
    (markedProfileLaw ι d p)[(↑((W ×ˢ (Finset.univ : Finset I)).map encode) :
      Set (MarkedProfile ι d)) | (↑(Finset.univ.map encode) : Set (MarkedProfile ι d))] =
      (W.card : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) := by
  have hD : (W ×ˢ (Finset.univ : Finset I)).map encode ⊆ Finset.univ.map encode :=
    Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hI : (Fintype.card I : ℝ≥0∞) ≠ 0 := by
    intro hz
    have h0 : Fintype.card I = 0 := by exact_mod_cast hz
    have hi : IsEmpty I := Fintype.card_eq_zero_iff.mp h0
    have hz' : (Finset.univ : Finset (C × I)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun x _ => hi.false x.2
    exact hpos (by simp [hz'])
  rw [markedProfileLaw_cond_of_exposure p _ _ hD (by
    intro w hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hw
    exact hflags x) hpos, Finset.card_map, Finset.card_map, Finset.card_product,
    Finset.card_univ, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_right _ _ hI (ENNReal.natCast_ne_top _)

end LorentzMirror.Retention
