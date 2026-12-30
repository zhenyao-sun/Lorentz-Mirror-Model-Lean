import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

open scoped BigOperators

namespace LorentzMirror.Affine

variable {R J P : Type*} [Fintype R] [Fintype J] [DecidableEq R] [DecidableEq J]

/-- The possible roots that can be witnessed by a selected jump incidence. -/
def rootFiber (touches : R → J → Prop) [DecidableRel touches] (j : J) : Finset R :=
  Finset.univ.filter fun r => touches r j

/-- Ordered pairs of possible roots with a pair of selected jump incidences
on the same terminal path. Diagonal root and jump pairs are included. -/
def linkedRootPairs [DecidableEq P] (path : J → P)
    (touches : R → J → Prop) [DecidableRel touches] : Finset (R × R) :=
  ((Finset.univ : Finset R) ×ˢ Finset.univ).filter
    fun rs => ∃ j k : J, path j = path k ∧ touches rs.1 j ∧ touches rs.2 k

/-- Charge cross-tree identifications to the full ordered same-path pair
count on selected jumps. The witnesses for a bad root pair need not be chosen
independently of the physical paths. A deterministic root multiplicity costs
at most its square. -/
theorem linkedRootPairs_card_le [DecidableEq P] (path : J → P)
    (touches : R → J → Prop) [DecidableRel touches] (M : ℕ)
    (hM : ∀ j, (rootFiber touches j).card ≤ M) :
    (linkedRootPairs path touches).card ≤
      M ^ 2 * (((Finset.univ : Finset J) ×ˢ Finset.univ).filter
        fun jk => path jk.1 = path jk.2).card := by
  let same := ((Finset.univ : Finset J) ×ˢ Finset.univ).filter
    fun jk => path jk.1 = path jk.2
  let cover (jk : J × J) := rootFiber touches jk.1 ×ˢ rootFiber touches jk.2
  have hs : linkedRootPairs path touches ⊆ same.biUnion cover := by
    intro rs hrs
    obtain ⟨j, k, hpath, hj, hk⟩ := (Finset.mem_filter.mp hrs).2
    exact Finset.mem_biUnion.mpr ⟨(j, k), by simp [same, hpath],
      by simp [cover, rootFiber, hj, hk]⟩
  calc
    _ ≤ (same.biUnion cover).card := Finset.card_le_card hs
    _ ≤ ∑ jk ∈ same, (cover jk).card := Finset.card_biUnion_le
    _ ≤ ∑ _jk ∈ same, M ^ 2 := by
      apply Finset.sum_le_sum
      intro jk _
      change (rootFiber touches jk.1 ×ˢ rootFiber touches jk.2).card ≤ M ^ 2
      rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul (hM jk.1) (hM jk.2)
    _ = _ := by simp [same, Nat.mul_comm]

end LorentzMirror.Affine
