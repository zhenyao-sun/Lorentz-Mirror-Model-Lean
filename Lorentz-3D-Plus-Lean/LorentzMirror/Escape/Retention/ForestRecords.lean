import LorentzMirror.Escape.Retention.ForestCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

namespace LorentzMirror.Retention

open scoped BigOperators Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → Type*} [∀ x, Fintype (A x)]

/-- A choice of a last arrow at each vertex that forms a forest to the sinks. -/
abbrev ExitForest (target : ∀ x, A x → Option V) :=
  {pick : ∀ x, A x // ∀ x, ReachesSink (fun y => target y (pick y)) x}

/-- A departure record gives the last exits and independently orders the
remaining exits at every vertex. The last exit is appended to that order. -/
abbrev ForestRecords (target : ∀ x, A x → Option V) :=
  Σ forest : ExitForest target, ∀ x,
    Fin (Fintype.card (A x) - 1) ≃ {a : A x // a ≠ forest.val x}

private theorem card_before_last {α : Type*} [Fintype α] (a : α) :
    Fintype.card (Fin (Fintype.card α - 1) ≃ {b : α // b ≠ a}) =
      (Fintype.card α - 1).factorial := by
  classical
  have hcard : Fintype.card {b : α // b ≠ a} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl (· = a), Fintype.card_subtype_eq]
  let e : Fin (Fintype.card α - 1) ≃ {b : α // b ≠ a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  rw [Fintype.card_equiv e, Fintype.card_fin]

/-- Exact enumeration of the departure records by the outgoing Laplacian
and the orders of all arrows other than the chosen last exits. -/
theorem card_forestRecords (target : ∀ x, A x → Option V) :
    (Fintype.card (ForestRecords target) : ℤ) =
      (exitLaplacian target).det * ∏ x, ((Fintype.card (A x) - 1).factorial : ℤ) := by
  classical
  have hcount : (Fintype.card (ExitForest target) : ℤ) = (exitLaplacian target).det := by
    rw [det_exitLaplacian, Fintype.card_subtype]
    norm_cast
    exact (Finset.sum_boole _ _).symm
  rw [Fintype.card_sigma]
  simp only [Fintype.card_pi, card_before_last, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_prod]
  change (Fintype.card (ExitForest target) : ℤ) * _ = _
  rw [hcount]

end LorentzMirror.Retention
