module

public import Lorentz.Transport.ContactResponse
public import Lorentz.Transport.ResponseTraversal
public import Lorentz.Transport.DepthOutput

@[expose] public section

namespace Lorentz.Transport

open Exposure Network Network.ExposedWire
open Network.PhysicalEnergy (Active)
open scoped Classical

variable {inside active : Finset Vertex}

private theorem forward_eq_of_next_hit (ω : Config) (e : Dart) (he : e.head ∈ inside ∩ active)
    (k : ℕ) (hbefore : ∀ j < k, ((successor ω)^[j + 1] e).head ∈ spliceInterior inside active)
    (hn : ((successor ω)^[k + 1] e).head ∈ inside ∩ active) :
    actualForward ω (depthIncomingIncidence ω e he) (completionColors ω (.inl ⟨e.head,he⟩)) =
      depthIncomingIncidence ω ((successor ω)^[k + 1] e) hn := by
  have hstep := depthIncomingIncidence_step_eq_of_next_active ω ω (fun _ _ ↦ rfl)
    e he ∅ (Finset.notMem_empty _) k hbefore hn
  have hf : (portTrace ω).trace.freshHead ⟨depthIncomingIncidence ω e he, ∅⟩ =
      some (.inl ⟨e.head,he⟩) := by
    simp [TraceNetwork.freshHead, portTrace, activeHead, depthIncomingIncidence_arrive ω e he]
  have heq := congrArg TraceNetwork.State.dart hstep
  simp only [TraceNetwork.step, TraceNetwork.advance, chosenColor, hf, Option.elim] at heq
  change actualForward ω (depthIncomingIncidence ω e he) (completionColors ω (.inl ⟨e.head,he⟩)) = _ at heq
  exact heq

private theorem forward_eq_of_last_hit (ω : Config) (e : Dart) (he : e.head ∈ inside ∩ active)
    (right : Incidence (Wires inside active ω))
    (hright : (endEquiv ω right).lastDart ω = (successor ω e).reverse) :
    actualForward ω (depthIncomingIncidence ω e he) (completionColors ω (.inl ⟨e.head,he⟩)) =
      Exterior.reverseDart right := by
  have happ := depthIncomingIncidence_fresh_step ω ω e he ∅ (Finset.notMem_empty _)
  have hf : (portTrace ω).trace.freshHead ⟨depthIncomingIncidence ω e he, ∅⟩ =
      some (.inl ⟨e.head,he⟩) := by
    simp [TraceNetwork.freshHead, portTrace, activeHead, depthIncomingIncidence_arrive ω e he]
  apply (endEquiv ω).injective
  apply WireEnd.dart_injective
  rw [endEquiv_reverse]
  change (endEquiv ω (actualForward ω (depthIncomingIncidence ω e he)
    (completionColors ω (.inl ⟨e.head,he⟩)))).dart = ((endEquiv ω right).lastDart ω).reverse
  rw [hright, Dart.reverse_reverse]
  simp only [TraceNetwork.step, TraceNetwork.advance, chosenColor, hf, Option.elim] at happ
  change (endEquiv ω (actualForward ω (depthIncomingIncidence ω e he)
    (completionColors ω (.inl ⟨e.head,he⟩)))).dart = _ at happ
  exact happ

/-- Translate a list of ordered, distinct active heads from a real
physical insertion into both fixed starts of the completed response
walk. The end equalities use physical darts at the actual wire stops. -/
theorem physicalResponseArc_exists_of_ordered_hits (ω : Config)
    (left right : Incidence (Wires inside active ω))
    (n : ℕ) (hit : Fin (n + 1) → Dart) (hin : ∀ i, (hit i).head ∈ inside ∩ active)
    (hdistinct : Function.Injective (fun i ↦ (hit i).head))
    (gap : Fin n → ℕ)
    (hnext : ∀ i : Fin n, hit i.succ = (successor ω)^[gap i + 1] (hit i.castSucc))
    (hbetween : ∀ (i : Fin n) k, k < gap i →
      ((successor ω)^[k + 1] (hit i.castSucc)).head ∈ spliceInterior inside active)
    (hleft : (endEquiv ω left).lastDart ω = hit 0)
    (hright : (endEquiv ω right).lastDart ω = (successor ω (hit (Fin.last n))).reverse) :
    ∃ arc : PhysicalResponseArc ω (completionColors ω),
      arc.left = left ∧ arc.right = right ∧ arc.length = n ∧
      (∀ i : Fin (n + 1), responseArrival ω left (completionColors ω) i =
        .inl ⟨(hit i).head, hin i⟩) ∧
      (∀ i : Fin (n + 1), responseArrival ω right (completionColors ω) (n - i.val) =
        .inl ⟨(hit i).head, hin i⟩) := by
  let d (i : ℕ) := if hi : i ≤ n then depthIncomingIncidence ω (hit ⟨i, by omega⟩) (hin _)
    else Exterior.reverseDart right
  let a (i : ℕ) := if hi : i ≤ n then
    (⟨(hit ⟨i, by omega⟩).head, hin _⟩ : Active inside active) else ⟨(hit 0).head, hin 0⟩
  have hop (i : Fin (n + 1)) : d i.val = depthIncomingIncidence ω (hit i) (hin i) := by
    simp [d, show i.val ≤ n by omega]
  have ha (i : Fin (n + 1)) : a i.val = ⟨(hit i).head, hin i⟩ := by
    simp [a, show i.val ≤ n by omega]
  have hstart : d 0 = left :=
    (hop 0).trans (depthIncomingIncidence_eq_of_lastDart ω left _ (hin 0) hleft)
  have hend : d (n + 1) = Exterior.reverseDart right := dite_eq_right (by omega)
  have hhead (k : ℕ) (hk : k ≤ n) : (exterior ω).arrive (d k) = .inl (a k) := by
    let i : Fin (n + 1) := ⟨k, by omega⟩
    change (exterior ω).arrive (d i.val) = .inl (a i.val)
    rw [hop i, ha i, depthIncomingIncidence_arrive]
  have hforward (k : ℕ) (hk : k ≤ n) :
      actualForward ω (d k) (completionColors ω (.inl (a k))) = d (k+1) := by
    rcases lt_or_eq_of_le hk with hlt | hlast
    · let i : Fin n := ⟨k,hlt⟩
      change actualForward ω (d i.castSucc.val) (completionColors ω (.inl (a i.castSucc.val))) = d i.succ.val
      rw [hop i.castSucc, ha i.castSucc, hop i.succ]
      have heq := forward_eq_of_next_hit ω (hit i.castSucc) (hin i.castSucc) (gap i)
        (hbetween i) (hnext i ▸ hin i.succ)
      have hini (g f : Dart) (hf : f.head ∈ inside ∩ active) (hg : g.head ∈ inside ∩ active)
          (h : g = f) : depthIncomingIncidence ω g hg = depthIncomingIncidence ω f hf := by
        subst f
        rfl
      exact heq.trans (hini _ _ _ _ (hnext i).symm)
    · subst k
      change actualForward ω (d (Fin.last n).val)
        (completionColors ω (.inl (a (Fin.last n).val))) = d (n+1)
      rw [hop (Fin.last n), ha (Fin.last n), hend]
      exact forward_eq_of_last_hit ω _ (hin _) right hright
  have hsimple (i j : ℕ) (hij : i < j) (hj : j ≤ n) : a i ≠ a j := by
    let i' : Fin (n + 1) := ⟨i,by omega⟩
    let j' : Fin (n + 1) := ⟨j,by omega⟩
    change a i'.val ≠ a j'.val
    rw [ha i', ha j']
    intro he
    exact (Nat.ne_of_lt hij) (congrArg Fin.val (hdistinct (congrArg Subtype.val he)))
  let arc := physicalResponseArc_of_traversal ω (completionColors ω) d a n hhead hforward hsimple
  have hL : arc.left = left := hstart
  have hR : arc.right = right := by
    change Exterior.reverseDart (d (n + 1 - 0)) = right
    rw [Nat.sub_zero, hend]
    rcases right with ⟨e,b⟩
    cases b <;> rfl
  have hlen : arc.length = n := rfl
  have hARR (i : Fin (n + 1)) : responseArrival ω left (completionColors ω) i =
      .inl ⟨(hit i).head, hin i⟩ := by
    rw [← hstart, responseArrival, responseRun_eq_of_simple ω _ d a n hhead
      (fun k hk ↦ hforward k hk.le) hsimple i (by omega), hhead i (by omega), ha i]
  refine ⟨arc,hL,hR,hlen,hARR,?_⟩
  intro i
  have he := arc.reverseArrival i (by rw [hlen]; omega)
  rw [hL, hR, hlen, hARR] at he
  exact he.symm

end Lorentz.Transport
