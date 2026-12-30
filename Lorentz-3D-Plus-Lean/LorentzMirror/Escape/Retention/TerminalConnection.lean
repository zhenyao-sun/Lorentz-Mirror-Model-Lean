import LorentzMirror.Escape.Retention.SpliceCount

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)

private theorem no_next_of_no_tail (P : G.DirectedAssignment) (a b : E)
    (hb : G.tail b = none) : P.next G a ≠ some b := by
  unfold DirectedAssignment.next
  split
  · simp
  · intro h
    exact (P.pair _).property ((Option.some.inj h) ▸ hb)

private theorem starts_eq_of_terminal_tail (P : G.DirectedAssignment) {a b : E}
    (h : EndsAt (P.next G) a b) (hb : G.tail b = none) : a = b := by
  induction h with
  | terminal _ => rfl
  | @step x z y hstep _ ih =>
    exact (G.no_next_of_no_tail P x y hb ((ih hb) ▸ hstep)).elim

/-- Probability of connecting a source and sink, expressed through the
interior Green function. A single label with both ends at the boundary
connects to itself deterministically. -/
noncomputable def connectionValue (s t : E) : ℝ :=
  if s = t then 1 else
    match G.head s, G.tail t with
    | some x, some y => ((exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)).map
        (Int.castRingHom ℝ))⁻¹ x y
    | _,_ => 0

/-- Exact labelled source-to-sink connection ratio, also for direct
terminal arrows. -/
theorem terminal_connection_ratio_all {s t : E} (hs : G.tail s = none) (ht : G.head t = none)
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hb : ∀ v, (G.outgoing Finset.univ (some v)).card = (G.incoming Finset.univ (some v)).card)
    (hfeas : Nonempty {P : G.DirectedAssignment // P.Acyclic G}) :
    (Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ EndsAt (P.next G) s t} : ℝ) /
      Nat.card {P : G.DirectedAssignment // P.Acyclic G} = G.connectionValue s t := by
  let X := {P : G.DirectedAssignment // P.Acyclic G}
  let Y := {P : G.DirectedAssignment // P.Acyclic G ∧ EndsAt (P.next G) s t}
  let _ : Finite G.DirectedAssignment := Finite.of_injective (fun P : G.DirectedAssignment => P.pair)
    (fun _ _ h => DirectedAssignment.ext_pair G h)
  by_cases hst : s = t
  · have hY (P : X) : EndsAt (P.val.next G) s t := by
      rw [← hst]
      exact .terminal (by simp [DirectedAssignment.next, hst, ht])
    let e : Y ≃ X := ⟨fun P => ⟨P.val,P.property.1⟩,
      fun P => ⟨P.val,P.property,hY P⟩,fun _ => rfl,fun _ => rfl⟩
    have hpos : (Nat.card X : ℝ) ≠ 0 := by
      let _ : Nonempty X := hfeas
      exact_mod_cast (Nat.card_pos (α := X)).ne'
    rw [Nat.card_congr e, div_self hpos]
    simp [connectionValue,hst]
  · have zeroCount (h0 : ∀ P : G.DirectedAssignment, ¬ EndsAt (P.next G) s t) :
        Nat.card Y = 0 := by
      let _ : IsEmpty Y := ⟨fun P => h0 P.val P.property.2⟩
      exact Nat.card_of_isEmpty
    cases hx : G.head s with
    | none =>
      have hz := zeroCount fun P h => hst ((EndsAt.terminal
        (show P.next G s = none from by simp [DirectedAssignment.next,hx])).unique h)
      rw [hz]
      simp [connectionValue,hst,hx]
    | some x =>
      cases hy : G.tail t with
      | none =>
        have hz := zeroCount fun P h => hst (G.starts_eq_of_terminal_tail P h hy)
        rw [hz]
        simp [connectionValue,hst,hx,hy]
      | some y => simpa [connectionValue,hst,hx,hy] using
          G.terminal_connection_ratio hs ht hx hy hn hb hfeas

end LorentzMirror.Retention.ArrowGraph
