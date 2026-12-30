import LorentzMirror.Homogenization.ReportedRouteSuccessor
import LorentzMirror.Affine.FirstReturnLabels
import LorentzMirror.Homogenization.RouteReveals
import LorentzMirror.Homogenization.CompressedExitLabels
import LorentzMirror.Homogenization.PhysicalChartPrefixMean

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)

local notation "B" => V.exposureBoxOrientation ω s
local notation "K" => V.exposureKnown ω core
local notation "W" => V.exposure_feasible ω s core flags hblank
local notation "C" => V.exposureCompression ω s core flags hblank

private theorem realizing_successor_is_physical_step (P : (B).graph.DirectedAssignment)
    (hP : (B).Realizes ω P) {a b : (B).Label}
    (hab : P.next (B).graph a = some b) :
    (V.alternating ω ∅).step (V.elementaryLabelDart ω s a) =
      V.elementaryLabelDart ω s b := by
  have ha : (B).graph.head a ≠ none := fun hn => by
    rw [ArrowGraph.DirectedAssignment.next, dite_eq_left hn] at hab
    contradiction
  let i : (B).graph.Arrival := ⟨a,ha⟩
  let j := P.pair i
  have hb : j.val = b := by
    rw [ArrowGraph.DirectedAssignment.next, dite_eq_right ha] at hab
    exact Option.some.inj hab
  rw [← hb]
  apply Subtype.ext
  change V.exposedTurn ω ∅ (V.cross (V.elementaryLabelDart ω s i.val).val) = _
  rw [V.elementaryLabel_cross_arrival ω s i, V.elementaryLabel_departure ω s j]
  simp only [CutVolume.exposedTurn,Finset.notMem_empty,ite_false,CutVolume.scatter]
  have hh := hP i
  change (((B).arrivalPort i).val.1, ω ((B).arrivalPort i).val.1 ((B).arrivalPort i).val.2) =
    (((B).departurePort j).val.1, ((B).departurePort j).val.2) at hh
  obtain ⟨hx,hy⟩ := Prod.mk.inj hh
  exact congrArg Sum.inl (Prod.ext (Subtype.ext hx) hy)

/-- A compressed first-route segment expands in the physical chronological
order, including its transitions between compressed labels. -/
theorem exposure_expanded_physical_chain
    (P : (B).ActiveCompletions flags K) (hP : (B).Realizes ω P.val)
    (xs : List (C).Label) :
    let Q := (B).compressedCompletionsEquiv flags K W P
    xs.IsChain (fun a b => Q.val.next (C).graph a = some b) →
      ((xs.flatMap (C).route).map (V.elementaryLabelDart ω s)).IsChain
        (fun a b => (V.alternating ω ∅).step a = b) := by
  intro Q hxs
  let A := (B).activeReportsEquiv flags K W
  let R := (B).physicalReports flags K
  let hW : Nonempty ((B).graph.ReportCompletions R) := ⟨A (Classical.choice W)⟩
  have hc := reportCompression_expanded_chain (B).graph R hW (A P) xs hxs
  rw [List.isChain_map]
  exact hc.imp (fun _ _ h => realizing_successor_is_physical_step V ω s P.val hP h)

private theorem tracePrefix_after_next {E : Type*} {next : E → Option E}
    {a b : E} (h : next a = some b) (n : ℕ) :
    tracePrefix next a (n + 1) = some b :: tracePrefix next b n := by
  induction n with
  | zero => simpa [tracePrefix,traceLabel] using h
  | succ n ih =>
    rw [tracePrefix,ih, List.concat_cons, traceLabel_succ_of_next h]
    rfl

private theorem tracePrefix_after_stop {E : Type*} {next : E → Option E}
    {a : E} (h : next a = none) (n : ℕ) :
    (tracePrefix next a n).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₁ : traceLabel next a 1 = none := h
    have hn : traceLabel next a (n + 1) = none := traceLabel_none_of_le h₁ (by omega)
    rw [tracePrefix, List.concat_eq_append, List.filterMap_append, ih, hn]
    rfl

private theorem tracePrefix_route_chain {E : Type*} (next : E → Option E)
    (a : E) (n : ℕ) :
    (a :: (tracePrefix next a n).filterMap id).IsChain (fun x y => next x = some y) := by
  induction n generalizing a with
  | zero => simp [tracePrefix]
  | succ n ih =>
    cases h : next a with
    | none => rw [tracePrefix_after_stop h]; simp
    | some b =>
      rw [tracePrefix_after_next h]
      exact List.isChain_cons_cons.mpr ⟨h, ih b⟩

/-- The physical chronological readout recovered from a compressed trace
observation, including the source label and every reported internal transition. -/
noncomputable def expandObservedRoute (a : (C).Label) {n : ℕ}
    (history : List.Vector (Option (C).Label) n) : List (V.ActiveDart ω) :=
  ((a :: history.val.filterMap id).flatMap (C).route).map (V.elementaryLabelDart ω s)

/-- The reconstruction from the finite observation vector follows the
actual matching at every position in the recovered route. -/
theorem exposure_observed_route_chain
    (P : (B).ActiveCompletions flags K) (hP : (B).Realizes ω P.val)
    (a : (C).Label) (n : ℕ) :
    let Q := (B).compressedCompletionsEquiv flags K W P
    (expandObservedRoute V ω s core flags hblank a
      (traceHistory (Q.val.next (C).graph) a n)).IsChain
      (fun x y => (V.alternating ω ∅).step x = y) := by
  intro Q
  exact exposure_expanded_physical_chain V ω s core flags hblank P hP _
    (tracePrefix_route_chain (Q.val.next (C).graph) a n)

private theorem chain_readout_iterate {E : Type*} (f : E → E)
    {xs : List E} (hchain : xs.IsChain (fun a b => f a = b))
    {a x : E} (ha : xs.head? = some a) {k : ℕ} (hx : xs[k]? = some x) :
    f^[k] a = x := by
  induction k generalizing xs a with
  | zero =>
    cases xs with
    | nil => simp at ha
    | cons b bs =>
      exact (Option.some.inj ha).symm.trans (Option.some.inj hx)
  | succ k ih =>
    cases xs with
    | nil => simp at ha
    | cons b bs =>
      have hba : b = a := Option.some.inj ha
      subst b
      cases bs with
      | nil => simp at hx
      | cons c cs =>
        have hc : f a = c := hchain.rel_head? (by simp : c ∈ (c :: cs).head?)
        rw [Function.iterate_succ_apply, hc]
        exact ih hchain.tail rfl hx

/-- Each recovered dart is the true iterate from the initial physical arrow.
This supplies the chronological readout used by a bounded first-route test. -/
theorem exposure_observed_route_readout
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)
    (P : (B).ActiveCompletions flags K) (hP : (B).Realizes ω P.val)
    (a : (C).Label) (n k : ℕ) (x : V.ActiveDart ω) :
    let Q := (B).compressedCompletionsEquiv flags K W P
    (expandObservedRoute V ω s core flags hblank a
      (traceHistory (Q.val.next (C).graph) a n))[k]? = some x →
      (V.alternating ω ∅).step^[k] (V.exposureJumpLabelEquiv ω s core flags hblank hcore a).val.val = x := by
  intro Q hx
  apply chain_readout_iterate _ (exposure_observed_route_chain V ω s core flags hblank P hP a n) _ hx
  let S := V.exposureRouteStarts ω s core flags hblank
  have hS : ((C).route a).head? = some (S.equiv a).val := S.head_eq a
  rw [expandObservedRoute, List.head?_map, List.head?_flatMap, List.findSome?_cons, hS,
    V.exposureJumpLabel_dart ω s core flags hblank hcore a]
  rfl

/-- A compressed assignment successor is the actual physical scatter at
the named return head. An individually named terminal produces exactly
the absent-label marker. -/
theorem exposure_successor_eq_namedTurn
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)
    (P : (B).ActiveCompletions flags K) (hP : (B).Realizes ω P.val) (a : (C).Label) :
    let Q := (B).compressedCompletionsEquiv flags K W P
    let O := V.orientationFromSigns ω core s
    let J := V.exposureJumpLabelEquiv ω s core flags hblank hcore
    (Q.val.next (C).graph a).map (fun b => physicalArrowName V ω core O (J b)) =
      match physicalArrowEnd V ω core O (J a) with
      | .inr _ => none
      | .inl x => some (namedTurn ω ∅ (.inl x)) := by
  intro Q O J
  have hhead := exposure_label_physicalHead V ω s core flags hblank hcore a
  change (DirectedNetwork.interiorOption ((V.directed ω core O).head (J a))).map
    (physicalInteriorSite V ω core) = (C).graph.head a at hhead
  have hEnd := physicalArrowEnd_represents V ω core O (J a)
  cases hh : (V.directed ω core O).head (J a) with
  | inr t =>
    rw [hh] at hEnd hhead
    have hnil : (C).graph.head a = none := hhead.symm
    have hn : Q.val.next (C).graph a = none := by
      unfold ArrowGraph.DirectedAssignment.next
      rw [dite_eq_left hnil]
    rw [hEnd,hn]
    rfl
  | inl x =>
    rw [hh] at hEnd hhead
    obtain ⟨q,hq⟩ := hEnd
    rw [hq]
    let R := (B).physicalReports flags K
    let E := (B).activeReportsEquiv flags K W
    let hW : Nonempty ((B).graph.ReportCompletions R) := ⟨E (Classical.choice W)⟩
    let S := V.exposureRouteStarts ω s core flags hblank
    let F := V.exposureRouteFinal ω s core flags hblank
    have hn := reportCompression_route_successor (B).graph R hW (E P) a
    change ((C).route a).getLast?.bind (P.val.next (B).graph) =
      (Q.val.next (C).graph a).bind (fun b => ((C).route b).head?) at hn
    have hl : ((C).route a).getLast? = some (F.last a) := F.last_eq a
    rw [hl] at hn
    cases hb : Q.val.next (C).graph a with
    | none =>
      have hne : (C).graph.head a ≠ none := by
        rw [← hhead]
        exact Option.some_ne_none _
      unfold ArrowGraph.DirectedAssignment.next at hb
      rw [dite_eq_right hne] at hb
      contradiction
    | some b =>
      have hs : ((C).route b).head? = some (S.equiv b).val := S.head_eq b
      have hstep : P.val.next (B).graph (F.last a) = some (S.equiv b).val := by
        rw [hb] at hn
        change P.val.next (B).graph (F.last a) = ((C).route b).head? at hn
        exact hn.trans hs
      have ht := realizing_successor_is_physical_step V ω s P.val hP hstep
      have hphys := (V.exposureJumpLabel_firstReturn ω s core flags hblank hcore a).2
      change (V.reverseJump ω core (J a).val).val =
        (V.alternating ω core).cross (V.elementaryLabelDart ω s (F.last a)) at hphys
      have hname := congrArg (fun v : V.ActiveDart ω => finiteDartName V v.val) ht
      change finiteDartName V (V.exposedTurn ω ∅ (V.cross
        (V.elementaryLabelDart ω s (F.last a)).val)) =
        finiteDartName V (V.elementaryLabelDart ω s (S.equiv b).val).val at hname
      rw [finiteDartName_turn V ω ∅ ∅ _ (by simp)] at hname
      change namedTurn ω ∅
        (finiteDartName V ((V.alternating ω core).cross
          (V.elementaryLabelDart ω s (F.last a))).val) = _ at hname
      rw [← hphys] at hname
      change namedTurn ω ∅ (physicalArrowEnd V ω core O (J a)) = _ at hname
      rw [hq] at hname
      apply congrArg some
      change finiteDartName V (J b).val.val.val = _
      rw [show (J b).val.val = V.elementaryLabelDart ω s (S.equiv b).val from
        V.exposureJumpLabel_dart ω s core flags hblank hcore b]
      exact hname.symm


end LorentzMirror.Homogenization
