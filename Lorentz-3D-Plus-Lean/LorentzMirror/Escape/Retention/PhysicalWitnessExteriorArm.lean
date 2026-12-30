import LorentzMirror.Escape.Retention.FirstEntry
import LorentzMirror.Escape.Retention.PhysicalClippedExteriorReport

namespace LorentzMirror.Retention

open scoped Classical

variable {d : ℕ} {region : Finset (Site d)}

namespace BoxOrientation

private theorem head_of_travel_reverse {cuts : Set (PhysicalBond d)}
    (B : BoxOrientation region cuts) (a : B.Label) (ha : B.graph.head a ≠ none) :
    B.graph.head a = some (reverseState (B.travel a)).1 := by
  let p : B.graph.Arrival := ⟨a,ha⟩
  rw [← B.arrival_reverse_travel p]
  exact B.head_arrivalPort p

private theorem source_travel_outside (B : BoxOrientation region ∅) (s : B.Label)
    (hs : B.graph.tail s = none) : (B.travel s).1 ∉ region := by
  cases s with
  | inl out => exact (Option.some_ne_none _ hs).elim
  | inr entry =>
      intro he
      apply entry.property
      exact physicalBond_mem_keptBonds.mpr ⟨by simp,entry.val.property.1,he⟩

private theorem firstEntry_travel {cuts : Set (PhysicalBond d)}
    (B : BoxOrientation region cuts) {ω : Environment d} {P : B.graph.DirectedAssignment}
    (hP : B.Realizes ω P) (inside : Set (Site d)) {s e : B.Label}
    (h : EndsAt (eraseAt (P.next B.graph) (B.erasedArrival inside)) s e) :
    ∃ n, B.travel e = stateAt ω (B.travel s) n ∧
      ∀ k < n, (reverseState (stateAt ω (B.travel s) k)).1 ∉ inside := by
  induction h with
  | terminal _ => exact ⟨0,rfl,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | @step s a e hn _ ih =>
      have hout : s ∉ B.erasedArrival inside := by
        intro hi
        simp [eraseAt,hi] at hn
      have hn' : P.next B.graph s = some a := by simpa [eraseAt,hout] using hn
      have hs : B.graph.head s ≠ none := by
        intro hz
        rw [B.next_eq_none_iff.mpr hz] at hn'
        contradiction
      have hprev : (reverseState (B.travel s)).1 ∉ inside :=
        fun he => hout ⟨_,he,B.head_of_travel_reverse s hs⟩
      have hstep := B.next_travel hP hn'
      have heq (k : ℕ) : stateAt ω (B.travel a) k = stateAt ω (B.travel s) (k+1) := by
        rw [hstep]
        exact (Function.iterate_succ_apply (step ω) k (B.travel s)).symm
      obtain ⟨n,hen,hbehind⟩ := ih
      refine ⟨n+1,hen.trans (heq n),?_⟩
      intro k hk
      cases k with
      | zero => exact hprev
      | succ k =>
          rw [← heq]
          exact hbehind k (by omega)

/-- In an uncut finite volume the reverse of a physical first-entry
prefix exits the ambient region before any return to the erased union.
A source on the same outer face produces an arm of length one. -/
theorem firstEntry_travel_exits_backward (B : BoxOrientation region ∅) {ω : Environment d}
    {P : B.graph.DirectedAssignment} (hP : B.Realizes ω P) (inside : Set (Site d))
    (s : {a : B.Label // B.graph.tail a = none}) {e : B.Label}
    (h : EndsAt (eraseAt (P.next B.graph) (B.erasedArrival inside)) s.val e) :
    let port := reverseState (B.travel e)
    ∃ n, 0 < n ∧ (stateAt ω port n).1 ∉ region ∧
      ∀ k : ℕ, 0 < k → k < n → (stateAt ω port k).1 ∉ inside := by
  intro port
  obtain ⟨n,he,hbehind⟩ := B.firstEntry_travel hP inside h
  have hr (k : ℕ) (hk : k ≤ n) :
      stateAt ω port k = reverseState (stateAt ω (B.travel s.val) (n-k)) := by
    change stateAtInt ω (reverseState (B.travel e)) k =
      reverseState (stateAtInt ω (B.travel s.val) ((n-k:ℕ):ℤ))
    rw [he]
    change stateAtInt ω (reverseState (stateAtInt ω (B.travel s.val) (n:ℤ))) (k:ℤ) = _
    calc
      _ = reverseState (stateAtInt ω (stateAtInt ω (B.travel s.val) (n:ℤ)) (-(k:ℤ))) := by
        symm
        simpa only [neg_neg] using
          (reverseState_stateAtInt ω (stateAtInt ω (B.travel s.val) (n:ℤ)) (-(k:ℤ)))
      _ = _ := by rw [stateAtInt_add]; congr 2; omega
  refine ⟨n+1,by omega,?_,?_⟩
  · rw [stateAt_succ,hr n le_rfl,Nat.sub_self,stateAt_zero]
    change (reverseState (reverseState (B.travel s.val))).1 ∉ region
    rw [reverseState_reverseState]
    exact B.source_travel_outside s.val s.property
  · intro k hk hk'
    rw [hr k (by omega)]
    exact hbehind _ (by omega)

/-- Turning a first-entry arrival into its outward physical port is
injective. The two labels at an internal cut are not identified. -/
theorem erasedArrival_toPort_injective {cuts : Set (PhysicalBond d)}
    (B : BoxOrientation region cuts) (inside : Set (Site d)) :
    Function.Injective (fun e : B.erasedArrival inside => reverseState (B.travel e.val)) := by
  have hhead (a : B.erasedArrival inside) : B.graph.head a.val ≠ none := by
    obtain ⟨x,_,hx⟩ := a.property
    rw [hx]
    exact Option.some_ne_none _
  intro a b h
  apply Subtype.ext
  have hp : B.arrivalPort ⟨a.val,hhead a⟩ = B.arrivalPort ⟨b.val,hhead b⟩ := by
    apply Subtype.ext
    rw [B.arrival_reverse_travel,B.arrival_reverse_travel]
    exact h
  exact congrArg (Subtype.val : B.graph.Arrival → B.Label) (B.arrivalPort.injective hp)

end BoxOrientation

namespace ClippedUnionExterior

variable {I : Type*} [Fintype I] {width : I → Fin d → ℕ}
    {lower : I → Site d} {positive : I → Fin d → Bool}

/-- An outward port whose reversed exterior path escapes before any
return is a killing arm of the exact clipped exterior. This remains
true for every subfamily containing that port's box. -/
theorem fromPhysicalExterior_kills_of_exit_before_return (ω : Environment d) (ambient : Set (Site d))
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) => clippedSite (lower a.1) (positive a.1) a.2))
    (hsub : clippedUnionPhysicalInterior (width := width) lower positive ⊆ ambient)
    (a : BoundaryLabel width) (n : ℕ) (hn : 0 < n)
    (hexit : (stateAt ω (boundaryPhysicalState lower positive a) n).1 ∉ ambient)
    (hbefore : ∀ k : ℕ, 0 < k → k < n →
      (stateAt ω (boundaryPhysicalState lower positive a) k).1 ∉
        clippedUnionPhysicalInterior (width := width) lower positive) :
    (fromPhysicalExterior lower positive ω ambient hgeom).link a = none := by
  cases hl : (fromPhysicalExterior lower positive ω ambient hgeom).link a with
  | none => rfl
  | some b =>
      obtain ⟨_,_,_,m,hm,_,hkeep⟩ :=
        (fromPhysicalExterior_link_iff lower positive ω ambient hgeom a b).mp hl
      rcases lt_trichotomy m n with he | he | he
      · exact (hbefore m hm.1 he hm.2.1).elim
      · exact (hexit (he ▸ hsub hm.2.1)).elim
      · exact (hexit (hkeep n hn he)).elim


/-- Distinct physical first entries from terminal sources give distinct
killing ports of the actual clipped union, in positive site charts.
They can occur on either signed face of a box. -/
theorem firstEntries_embed_killingPorts {J : Type*}
    (B : BoxOrientation region ∅)
    (ω : Environment d) (P : B.graph.DirectedAssignment) (hP : B.Realizes ω P)
    (hchart : ∀ j i, positive j i = true)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) => clippedSite (lower a.1) (positive a.1) a.2))
    (hsub : clippedUnionPhysicalInterior (width := width) lower positive ⊆ (region : Set (Site d)))
    (source : J → {a : B.Label // B.graph.tail a = none})
    (first : J ↪ B.erasedArrival (clippedUnionPhysicalInterior (width := width) lower positive))
    (hfirst : ∀ j, EndsAt
      (eraseAt (P.next B.graph) (B.erasedArrival (clippedUnionPhysicalInterior (width := width) lower positive)))
      (source j).val (first j).val) :
    ∃ port : J ↪ BoundaryLabel width,
      (∀ j, boundaryPhysicalState lower positive (port j) = reverseState (B.travel (first j).val)) ∧
      ∀ j, ClippedBoundary (lower (port j).1.1) (positive (port j).1.1) ((port j).1.2,(port j).2) ∧
        (fromPhysicalExterior lower positive ω (region : Set (Site d)) hgeom).link (port j) = none := by
  classical
  let inside := clippedUnionPhysicalInterior (width := width) lower positive
  have hin (j : J) : (reverseState (B.travel (first j).val)).1 ∈ inside := by
    obtain ⟨x,hx,he⟩ := (first j).property
    have hh : B.graph.head (first j).val ≠ none := by rw [he]; exact Option.some_ne_none _
    have hsite := Option.some.inj (he.symm.trans (B.head_of_travel_reverse _ hh))
    exact hsite ▸ hx
  let q (j : J) : BoundaryLabel width := ((hin j).choose,(reverseState (B.travel (first j).val)).2)
  have hq (j : J) : boundaryPhysicalState lower positive (q j) =
      reverseState (B.travel (first j).val) := by
    apply Prod.ext (hin j).choose_spec
    rcases hp : (reverseState (B.travel (first j).val)).2 with ⟨i,s⟩
    simp [q,boundaryPhysicalState,clippedPort,hchart,hp]
  have hqinj : Function.Injective q := by
    intro a b h
    apply first.injective
    apply B.erasedArrival_toPort_injective inside
    exact (hq a).symm.trans ((congrArg (boundaryPhysicalState lower positive) h).trans (hq b))
  refine ⟨⟨q,hqinj⟩,hq,?_⟩
  intro j
  obtain ⟨n,hn,hexit,hbefore⟩ := B.firstEntry_travel_exits_backward hP inside (source j) (hfirst j)
  have hout : (stateAt ω (boundaryPhysicalState lower positive (q j)) 1).1 ∉ inside := by
    rw [hq]
    rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hn) with he | hm
    · have he' : (1:ℕ) = n := he
      rw [he']
      exact fun h => hexit (hsub h)
    · exact hbefore 1 (by norm_num) hm
  refine ⟨?_,fromPhysicalExterior_kills_of_exit_before_return ω _ hgeom hsub (q j) n hn ?_ ?_⟩
  · rintro ⟨y,hy⟩
    apply hout
    refine ⟨⟨(q j).1.1,y⟩,?_⟩
    change _ = (stateAt ω (boundaryPhysicalState lower positive (q j)) 1).1
    exact hy
  · rwa [hq]
  · intro k hk hkn
    rw [hq]
    exact hbefore k hk hkn


/-- Restoring boxes outside a selected subfamily preserves every arm
from a physical first-entry prefix whose port stays in the subfamily. -/
theorem keeps_firstEntryArm_after_restoring
    (B : BoxOrientation region ∅) (ω : Environment d)
    (P : B.graph.DirectedAssignment) (hP : B.Realizes ω P)
    (oldInterior : Set (Site d))
    (hsub : clippedUnionPhysicalInterior (width := width) lower positive ⊆ oldInterior)
    (hregion : oldInterior ⊆ (region : Set (Site d)))
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (source : {a : B.Label // B.graph.tail a = none}) (first : B.Label)
    (hfirst : EndsAt (eraseAt (P.next B.graph) (B.erasedArrival oldInterior)) source.val first)
    (port : BoundaryLabel width)
    (hport : boundaryPhysicalState lower positive port = reverseState (B.travel first)) :
    (fromPhysicalExterior lower positive ω (region : Set (Site d)) hgeom).link port = none := by
  obtain ⟨n,hn,he,hstay⟩ := B.firstEntry_travel_exits_backward hP oldInterior source hfirst
  refine fromPhysicalExterior_kills_of_exit_before_return ω _ hgeom (hsub.trans hregion)
    port n hn (by rwa [hport]) ?_
  intro k hk hkn
  rw [hport]
  exact fun hi => hstay k hk hkn (hsub hi)

end ClippedUnionExterior
end LorentzMirror.Retention
