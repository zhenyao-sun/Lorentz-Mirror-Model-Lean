import LorentzMirror.Escape.Retention.AssignmentPaths
import LorentzMirror.Escape.Retention.RecordReconstruction
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Preorder.Finite

namespace LorentzMirror.Retention

open ArrowGraph
open scoped Classical

variable {V B : Type*} {A : V → Type*} [Fintype V] [DecidableEq V]
  [∀ v, Fintype (A v)]
variable {sourceHead : B → Option V} {target : ∀ v, A v → Option V}

noncomputable section

variable (T : (recordGraph sourceHead target).CompleteWalk)

def exitTime (v : V) (a : A v) : ℕ := T.time (Sum.inr ⟨v, a⟩)

theorem exitTime_injective (v : V) : Function.Injective (exitTime T v) := by
  intro a b h
  have he := Sum.inr.inj (T.time_injective h)
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

variable (hn : ∀ v, Nonempty (A v))

include hn in
private theorem exists_last (v : V) : ∃ a : A v, ∀ b, exitTime T v b ≤ exitTime T v a := by
  obtain ⟨x⟩ := hn v
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (exitTime T v) ⟨x, Finset.mem_univ x⟩
  exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩

def readLast (v : V) : A v := (exists_last T hn v).choose

theorem exitTime_le_readLast (v : V) (a : A v) :
    exitTime T v a ≤ exitTime T v (readLast T hn v) :=
  (exists_last T hn v).choose_spec a

/-- Reading the latest departure in each queue gives a forest, since each
interior arrival has a later departure along the same chronological walk. -/
theorem readLast_isForest [Fintype B] :
    ∀ v, ReachesSink (fun v => target v (readLast T hn v)) v := by
  refine lastExit_reachesSink target (exitTime T) (readLast T hn) (exitTime_le_readLast T hn) ?_
  intro x a y hy
  let arrived : (recordGraph sourceHead target).Arrival := ⟨Sum.inr ⟨x, a⟩, by
    change target x a ≠ none
    rw [hy]
    exact Option.some_ne_none _⟩
  have htail : (recordGraph sourceHead target).tail (T.following arrived).val = some y :=
    (T.assignment.atVertex arrived).trans hy
  have ht := T.time_following arrived
  cases he : (T.following arrived).val with
  | inl b =>
    rw [he] at htail
    contradiction
  | inr b =>
    obtain ⟨v, b⟩ := b
    rw [he] at htail
    have hv : v = y := Option.some.inj htail
    subst v
    refine ⟨b, ?_⟩
    change T.time (Sum.inr ⟨x, a⟩) < T.time (Sum.inr ⟨y, b⟩)
    rw [he] at ht
    exact ht ▸ Nat.lt_succ_self _

private def earlierIso (v : V) :
    letI : LinearOrder {a : A v // a ≠ readLast T hn v} :=
      LinearOrder.lift' (fun a => exitTime T v a.val)
        (fun _ _ h => Subtype.ext (exitTime_injective T v h))
    Fin (Fintype.card (A v) - 1) ≃o {a : A v // a ≠ readLast T hn v} :=
  letI : LinearOrder {a : A v // a ≠ readLast T hn v} :=
    LinearOrder.lift' (fun a => exitTime T v a.val)
      (fun _ _ h => Subtype.ext (exitTime_injective T v h))
  Fintype.orderIsoFinOfCardEq _ (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq])

/-- Read the actual last-exit forest and chronological departure permutation
from a complete walk. -/
def readForestRecord [Fintype B] : ForestRecords target :=
  ⟨⟨readLast T hn, readLast_isForest T hn⟩, fun v => (earlierIso T hn v).toEquiv⟩

theorem readForestRecord_rank_strict [Fintype B] (sourceRank : B → ℕ) {v : V} {a b : A v}
    (h : exitTime T v a < exitTime T v b) :
    recordRank sourceRank (readForestRecord T hn) (.inr ⟨v,a⟩) <
      recordRank sourceRank (readForestRecord T hn) (.inr ⟨v,b⟩) := by
  by_cases ha : a = readLast T hn v
  · subst a
    exact ((exitTime_le_readLast T hn _ b).not_gt h).elim
  · rw [recordRank_of_ne_last _ _ _ (show a ≠ (readForestRecord T hn).1.val v from ha)]
    by_cases hb : b = readLast T hn v
    · rw [show b = (readForestRecord T hn).1.val v from hb, recordRank_last]
      exact Fin.isLt _
    · rw [recordRank_of_ne_last _ _ _ (show b ≠ (readForestRecord T hn).1.val v from hb)]
      letI : LinearOrder {a : A v // a ≠ readLast T hn v} :=
        LinearOrder.lift' (fun a => exitTime T v a.val)
          (fun _ _ h => Subtype.ext (exitTime_injective T v h))
      exact (earlierIso T hn v).symm.strictMono (show (⟨a, ha⟩ : {a : A v // a ≠ readLast T hn v}) <
        ⟨b, hb⟩ from h)

end

end LorentzMirror.Retention
