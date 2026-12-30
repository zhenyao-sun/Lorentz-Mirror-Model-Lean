import LorentzMirror.Escape.Retention.Box
import LorentzMirror.Escape.Coefficient.ShortReturn
import Mathlib.Algebra.Order.Group.Abs

namespace LorentzMirror.Escape.RootLate

open Retention

private theorem abs_port_coordinate_le {d : ℕ} (v : Port d) (i : Fin d) :
    |v.displacement i| ≤ 1 := by
  rcases v with ⟨j,b⟩
  by_cases h : i = j <;> cases b <;> simp [Port.displacement,h]

/-- Moving n physical steps changes each coordinate by at most n. This
bound uses the actual rooted trajectory even when its exterior portions
are later compressed into links. -/
theorem physicalSpeed {d : ℕ} (ω : Environment d) (s : State d) (n : ℕ) (i : Fin d) :
    |(stateAt ω s n).1 i - s.1 i| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stateAt_succ]
    change |(stateAt ω s n).1 i + (stateAt ω s n).2.displacement i - s.1 i| ≤ (n+1:ℕ)
    have he : (stateAt ω s n).1 i + (stateAt ω s n).2.displacement i - s.1 i =
        ((stateAt ω s n).1 i - s.1 i) + (stateAt ω s n).2.displacement i := by omega
    rw [he]
    exact (abs_add_le _ _).trans (by
      have hv := abs_port_coordinate_le (stateAt ω s n).2 i
      omega)

theorem returning_position_abs_le {d : ℕ} (hd : 0 < d) (ω : Environment d)
    {N k : ℕ} (hN : stateAt ω (root hd) N = root hd) (hk : k ≤ N) (i : Fin d) :
    |(stateAt ω (root hd) k).1 i| ≤ ((N-k : ℕ) : ℤ) := by
  have he : stateAt ω (stateAt ω (root hd) k) (N-k) = root hd := by
    rw [← stateAt_add, Nat.add_sub_of_le hk, hN]
  have h := physicalSpeed ω (stateAt ω (root hd) k) (N-k) i
  rw [he] at h
  simpa [root] using h

/-- The entire last R decisions of a circuit are actual interior bonds
when the box contains the centred radius-R cube and has no cuts. In
particular no exterior link can interrupt this final physical window. -/
theorem lastWindow_kept {d : ℕ} (hd : 0 < d) (ω : Environment d)
    (region : Finset (Site d)) (R : ℕ)
    (hregion : ∀ x : Site d, (∀ i, |x i| ≤ (R : ℤ)) → x ∈ region)
    {N k : ℕ} (hN : stateAt ω (root hd) N = root hd) (hk : k < N) (hR : N-k ≤ R) :
    physicalBond (stateAt ω (root hd) k) ∈ keptBonds region ∅ := by
  rw [physicalBond_mem_keptBonds]
  refine ⟨Set.notMem_empty _,?_,?_⟩
  · exact hregion _ fun i => (returning_position_abs_le hd ω hN hk.le i).trans (by exact_mod_cast hR)
  · have he : (reverseState (stateAt ω (root hd) k)).1 = (stateAt ω (root hd) (k+1)).1 := by
      rw [stateAt_succ]
      rfl
    rw [he]
    apply hregion
    intro i
    have hR' : N-(k+1) ≤ R := by omega
    exact (returning_position_abs_le hd ω hN (by omega) i).trans (by exact_mod_cast hR')

end LorentzMirror.Escape.RootLate
