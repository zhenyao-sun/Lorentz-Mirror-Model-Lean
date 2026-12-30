import LorentzMirror.Moments.Energy
import LorentzMirror.Homogenization.FiniteCovariance

open scoped BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments
open Classical

variable {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- The outgoing Laplacian on a complex potential with arbitrary terminal
values. The edge sum includes loops and counts parallel labels separately. -/
def outgoing (f : I ⊕ T → ℂ) (i : I) : ℂ := by
  classical
  exact ∑ e, if G.tail e = .inl i then f (G.tail e) - f (G.head e) else 0

/-- The outgoing equation after a single labelled departure has been used.
This is the equation on the retained interior vertices of the residual graph. -/
def outgoingWithout (e : E) (f : I ⊕ T → ℂ) (i : I) : ℂ := by
  classical
  exact ∑ a ∈ Finset.univ.erase e,
    if G.tail a = .inl i then f (G.tail a) - f (G.head a) else 0

private theorem outgoing_sub (f g : I ⊕ T → ℂ) (i : I) :
    outgoing G (f - g) i = outgoing G f i - outgoing G g i := by
  classical
  unfold outgoing
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split <;> simp only [Pi.sub_apply, sub_zero]
  ring

/-- The change of harmonic potential under removal of a departure is driven
by a point source at its old tail, with strength the new endpoint difference. -/
theorem outgoing_sub_eq_departure (e : E) (x : I) (hx : G.tail e = .inl x)
    (f f' : I ⊕ T → ℂ) (hf : ∀ i, outgoing G f i = 0)
    (hf' : ∀ i, outgoingWithout G e f' i = 0) (i : I) :
    outgoing G (f' - f) i =
      (if i = x then f' (.inl x) - f' (G.head e) else 0) := by
  classical
  rw [outgoing_sub, hf, sub_zero]
  unfold outgoing
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
  unfold outgoingWithout at hf'
  rw [hf', zero_add, hx]
  simp [eq_comm]

/-- The reversed exit probabilities of the two old entrance labels have sum
at most one. This converts the Green column response to the ratio required
by the two-source variance telescope. -/
theorem reveal_proportional {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (D : ℂ) :
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      (b : ℂ) * D = (-(r : ℂ)) * (-((1 - a : ℝ) : ℂ) * D) := by
  by_cases h : a = 1
  · subst a
    have hz : b = 0 := by linarith
    subst b
    exact ⟨0, by simp, by simp⟩
  have hd : 0 < 1 - a := lt_of_le_of_ne (by linarith) (by
    intro he
    apply h
    linarith)
  let r := b / (1 - a)
  have hr : r * (1 - a) = b := div_mul_cancel₀ b hd.ne'
  refine ⟨r, ⟨div_nonneg hb hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
  have hcast := congrArg (fun t : ℝ => (t : ℂ)) hr
  simp only [Complex.ofReal_mul] at hcast
  calc
    _ = (r : ℂ) * ((1 - a : ℝ) : ℂ) * D := by rw [hcast]
    _ = _ := by ring

/-- Combine the Green column formulas at the two entrances, including the
case of distinct source labels at the same interior vertex. -/
theorem entrance_mean_increments {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (oldA oldB newA newB newAtTail : ℂ)
    (hA : newAtTail - oldA = (a : ℂ) * (newAtTail - newA))
    (hB : newB - oldB = (b : ℂ) * (newAtTail - newA)) :
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      newB - oldB = (-(r : ℂ)) * (newA - oldA) := by
  obtain ⟨r, hr, hrel⟩ := reveal_proportional ha hb hab (newAtTail - newA)
  refine ⟨r, hr, ?_⟩
  have hchange : newA - oldA = -((1 - a : ℝ) : ℂ) * (newAtTail - newA) := by
    calc
      _ = newAtTail - oldA - (newAtTail - newA) := by ring
      _ = _ := by rw [hA]; push_cast; ring
  rw [hB, hchange, hrel]

end
end LorentzMirror.Homogenization
