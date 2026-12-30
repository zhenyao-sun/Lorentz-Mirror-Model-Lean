import LorentzMirror.Escape.RootLate.LinkedRecord
import LorentzMirror.Escape.Coefficient.CappedExploration
import LorentzMirror.Escape.RootLate.PhysicalRouting

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} (region : Finset (Site d))

/-- Clock correspondence through an uninterrupted interior window.
The links may be computed using any field agreeing on the exterior. -/
theorem linked_interior_window (η : MarkedEnvironment d) (exterior : Environment d)
    (hexterior : ∀ x ∉ region, exterior x = matchingField η x)
    (keep : Set (Site d)) (hkeep : ∀ x ∈ region, x ∈ keep)
    (start : GridState region) (s : State d) (N M : ℕ)
    (hin : ∀ t ≤ M, (nextIncoming (matchingField η) s t).1 ∈ region)
    (hfirst : linkedState (physicalExteriorLinksWithin region exterior keep) start η N =
      some (⟨(nextIncoming (matchingField η) s 0).1,hin 0 (Nat.zero_le _)⟩,
        (nextIncoming (matchingField η) s 0).2)) :
    ∀ t (ht : t ≤ M),
      linkedState (physicalExteriorLinksWithin region exterior keep) start η (N+t) =
        some (⟨(nextIncoming (matchingField η) s t).1,hin t ht⟩,
          (nextIncoming (matchingField η) s t).2) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact hfirst
  | succ t ih =>
    intro ht
    let a : GridState region :=
      (⟨(nextIncoming (matchingField η) s t).1,hin t (by omega)⟩,
        (η (nextIncoming (matchingField η) s t).1).2 (nextIncoming (matchingField η) s t).2)
    have ha : outState region a = stateAt (matchingField η) s (t+1) := by
      rw [stateAt_succ]
      rfl
    have hb : (nextIncoming (matchingField η) (outState region a) 0).1 ∈ region := by
      rw [ha]
      exact hin (t+1) ht
    change linkedState _ _ _ ((N+t)+1) = _
    rw [linkedState,ih (by omega)]
    change physicalRouteWithin region exterior keep a = _
    rw [physicalRouteWithin_congr region exterior keep (matchingField η) (fun x hx => (hexterior x hx).symm),
      physicalRouteWithin_interior region (matchingField η) keep hkeep a hb]
    have hr : nextIncoming (matchingField η) (outState region a) 0 =
        nextIncoming (matchingField η) s (t+1) := by rw [ha]; rfl
    congr 2
    · exact Subtype.ext (congrArg Prod.fst hr)
    · exact congrArg Prod.snd hr


/-- The interior arrival clock aligned with the outgoing physical trace
from the seed. The incoming axis is exactly the preceding physical axis. -/
theorem linked_interior_from_seed (η : MarkedEnvironment d) (exterior : Environment d)
    (hexterior : ∀ x ∉ region, exterior x = matchingField η x)
    (keep : Set (Site d)) (hkeep : ∀ x ∈ region, x ∈ keep)
    (start a : GridState region) (N M : ℕ)
    (hfirst : linkedState (physicalExteriorLinksWithin region exterior keep) start η N = some a)
    (hin : ∀ t ≤ M, (nextIncoming (matchingField η) (reverseState (outState region a)) t).1 ∈ region) :
    let s : State d := (a.1.val,(η a.1.val).2 a.2)
    ∀ t ≤ M, ∃ z,
      linkedState (physicalExteriorLinksWithin region exterior keep) start η (N+t) = some z ∧
        z.1.val = (walk s η t).1 ∧
        ∀ ht : 0 < t, z.2.1 = (walk s η (t-1)).2.1 := by
  intro s t ht
  let pre := reverseState (outState region a)
  have hpre : stateAt (matchingField η) pre 1 = s := by
    change step (matchingField η) pre = s
    have hz : reverseState pre = outState region a := reverseState_reverseState _
    change ((reverseState pre).1,(η (reverseState pre).1).2 (reverseState pre).2) = s
    rw [hz]
    rfl
  have hzero : nextIncoming (matchingField η) pre 0 = outState region a := by
    change reverseState (reverseState (outState region a)) = _
    exact reverseState_reverseState _
  have hform : ∀ k, stateAt (matchingField η) pre (k+1) = walk s η k := by
    intro k
    rw [Nat.add_comm,Retention.stateAt_add,hpre]
    rfl
  have hfirst' : linkedState (physicalExteriorLinksWithin region exterior keep) start η N =
      some (⟨(nextIncoming (matchingField η) pre 0).1,hin 0 (Nat.zero_le _)⟩,
        (nextIncoming (matchingField η) pre 0).2) := by
    rw [hfirst]
    apply congrArg some
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact congrArg Prod.fst hzero.symm
    · exact congrArg (fun q : State d => q.2) hzero.symm
  obtain hstate := linked_interior_window region η exterior hexterior keep hkeep start pre N M
    hin hfirst' t ht
  refine ⟨_,hstate,?_,?_⟩
  · have he := congrArg Prod.fst (hform t)
    rw [stateAt_succ] at he
    exact he
  · intro hpos
    have hf : t-1+1 = t := by omega
    have he := hform (t-1)
    rw [hf] at he
    change (stateAt (matchingField η) pre t).2.1 = _
    rw [he]

end LorentzMirror.Escape.RootLate
