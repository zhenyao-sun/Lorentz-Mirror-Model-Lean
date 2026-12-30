import LorentzMirror.Escape.Retention.ExteriorKernel
import LorentzMirror.Escape.Retention.PlaneProbeSmoothing

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- Probability of a transverse turn at a fresh unqueried site. -/
noncomputable def freshTransverseProb (d : ℕ) (p : ℝ) : ℝ :=
  p*(2*(d : ℝ)-2)/(2*(d : ℝ)-1)

theorem freshScatter_forward_eq_flight {d : ℕ} (p : ℝ) (a b : Port d) :
    freshScatter p a.opposite b =
      if b = a then 1-freshTransverseProb d p else
      if b.1 ≠ a.1 then p/(2*(d : ℝ)-1) else 0 := by
  have hc : Fintype.card (Port d) = 2*d := by simp [Port,Fintype.card_prod,Nat.mul_comm]
  have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt a.1.isLt)
  have hden : 2*(d : ℝ)-1 ≠ 0 := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.zero_lt_of_lt a.1.isLt)
    linarith
  rw [freshScatter,Port.opposite_opposite,hc,Nat.cast_mul,Nat.cast_ofNat]
  by_cases he : b = a
  · subst b
    simp only [eq_self,ite_true,ite_eq_left (Port.opposite_ne a).symm,freshTransverseProb]
    field_simp
    ring
  · rw [ite_eq_right he]
    by_cases ha : b.1 = a.1
    · have hb : b = a.opposite := by
        rcases a with ⟨a,s⟩
        rcases b with ⟨b,t⟩
        dsimp at ha
        subst b
        cases s <;> cases t <;> simp_all [Port.opposite]
      rw [ite_eq_right (not_not_intro hb),ite_eq_right he,ite_eq_right (not_not_intro ha),zero_add]
    · have hm : b ≠ a.opposite := by
        intro h
        apply ha
        change b.1 = a.opposite.1
        exact congrArg Prod.fst h
      simp [hm,ha,he]

/-- The conditional sign is fair and the conditional axis is uniform
among the other axes on every fresh transverse turn. -/
theorem freshScatter_transverse_factor {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (a b : Port d) (hab : b.1 ≠ a.1) :
    freshScatter p a.opposite b =
      freshTransverseProb d p * (1/((d : ℝ)-1)) * (1/2) := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (d : ℝ)-1 ≠ 0 := by linarith
  have h₂ : 2*(d : ℝ)-1 ≠ 0 := by linarith
  have hn : b ≠ a := fun h => hab (congrArg Prod.fst h)
  rw [freshScatter_forward_eq_flight,ite_eq_right hn,ite_eq_left hab,freshTransverseProb]
  field_simp <;> ring

/-- Weight of a prescribed run of straight fresh decisions followed
by the specified transverse decision. The same geometric factor is
used for every axis and sign. -/
theorem freshScatter_geometric_run {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (a b : Port d) (hab : b.1 ≠ a.1) (len : ℕ) :
    (freshScatter p a.opposite a)^len * freshScatter p a.opposite b =
      ((1-freshTransverseProb d p)^len*freshTransverseProb d p) *
        (1/((d : ℝ)-1))*(1/2) := by
  rw [freshScatter_transverse_factor hd p a b hab,
    freshScatter_forward_eq_flight,ite_eq_left rfl]
  ring

end LorentzMirror.Retention
