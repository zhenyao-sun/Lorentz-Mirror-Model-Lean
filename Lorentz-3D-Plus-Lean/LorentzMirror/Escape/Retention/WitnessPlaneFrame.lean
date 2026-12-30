import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Basic

namespace LorentzMirror.Retention

/-- Complete a prescribed pair of distinct axes to a canonical
coordinate two-plane frame. Only the chosen ordered axis pair
contributes to the finite plane-specification entropy. -/
noncomputable def witnessPlaneFrame {n : ℕ} (a b : Fin (n+3)) (hab : a ≠ b) :
    {frame : Fin (n+1) ⊕ Bool ≃ Fin (n+3) // frame (.inr false) = a ∧ frame (.inr true) = b} := by
  classical
  let e₀ : Fin (n+1) ⊕ Bool ≃ Fin (n+3) := Fintype.equivOfCardEq (by simp <;> omega)
  let e₁ := e₀.trans (Equiv.swap (e₀ (.inr false)) a)
  have ha : e₁ (.inr false) = a := by simp [e₁]
  have hb : e₁ (.inr true) ≠ a := fun h => by
    have he := e₁.injective (h.trans ha.symm)
    cases he
  let e₂ := e₁.trans (Equiv.swap (e₁ (.inr true)) b)
  exact ⟨e₂,by simp only [e₂,Equiv.trans_apply,ha]; exact Equiv.swap_apply_of_ne_of_ne hb.symm hab,
    by simp [e₂]⟩

end LorentzMirror.Retention
