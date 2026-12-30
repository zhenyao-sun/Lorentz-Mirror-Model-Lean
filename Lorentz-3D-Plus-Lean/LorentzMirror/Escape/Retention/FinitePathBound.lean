import LorentzMirror.Escape.Retention.SplitConnection
import LorentzMirror.Escape.Retention.PathMass

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : ArrowGraph V E)

private theorem orderedPathProb_eq_ratio [Fintype {P : G.DirectedAssignment // P.Acyclic G}]
    (a b : E) :
    G.orderedPathProb a b =
      (Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G a b} : ℝ) /
        Nat.card {P : G.DirectedAssignment // P.Acyclic G} := by
  let X := {P : G.DirectedAssignment // P.Acyclic G}
  let Y := {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G a b}
  let e : {P : X // P.val.Follows G a b} ≃ Y :=
    ⟨fun P => ⟨P.val.val,P.val.property,P.property⟩,
      fun P => ⟨⟨P.val,P.property.1⟩,P.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp [orderedPathProb, Fintype.card_subtype]
  congr 2

/-- At a vertex with a unique arrival and departure the two labels belong
to the same path. For an earlier different vertex, following to its
departure therefore records the same order as following to its arrival. -/
theorem DirectedAssignment.follows_arrival_iff_departure (P : G.DirectedAssignment)
    {v : V} {a b c : E} (hb : G.head b = some v) (hc : G.tail c = some v)
    (hb' : ∀ e, G.head e = some v → e = b)
    (hc' : ∀ e, G.tail e = some v → e = c) (hac : a ≠ c) :
    P.Follows G a b ↔ P.Follows G a c := by
  have hbc : P.next G b = some c := by
    have h := hb.trans_ne (Option.some_ne_none _)
    have he := hc' _ ((P.atVertex ⟨b,h⟩).trans hb)
    simpa [DirectedAssignment.next,h] using congrArg some he
  constructor
  · exact fun h => h.tail hbc
  · intro h
    cases h with
    | refl => exact (hac rfl).elim
    | tail hpath hstep =>
      exact (G.next_left_unique P hstep hbc) ▸ hpath

/-- The first finite-network moment bound for weights supported on
one-in, one-out vertices. Only labelled paths of actual acyclic
assignments are averaged. -/
theorem weighted_path_mass_le_green [Fintype {P : G.DirectedAssignment // P.Acyclic G}]
    {I : Type*} [Fintype I] (site : I ↪ V) (arrive depart : I → E) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, G.head (arrive i) = some (site i))
    (hd : ∀ i, G.tail (depart i) = some (site i))
    (hAu : ∀ i e, G.head e = some (site i) → e = arrive i)
    (hDu : ∀ i e, G.tail e = some (site i) → e = depart i)
    (hdegree : ∀ i, Fintype.card (G.ExitArrow (site i)) = 1)
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hbal : ∀ v, (G.outgoing Finset.univ (some v)).card =
      (G.incoming Finset.univ (some v)).card)
    (hfeas : Nonempty {P : G.DirectedAssignment // P.Acyclic G}) :
    (∑ X : {P : G.DirectedAssignment // P.Acyclic G},
      ∑ z, (G.terminalPathMass X.val X.property depart w z)^2) /
        Fintype.card {P : G.DirectedAssignment // P.Acyclic G} ≤
      2 * ∑ i, ∑ j, w i * w j * G.realLaplacian⁻¹ (site i) (site j) := by
  apply G.expected_terminalPathMass_sq_le depart w _ hw
  intro i j
  by_cases h : i = j
  · subst j
    have hp : (0 : ℝ) < Fintype.card {P : G.DirectedAssignment // P.Acyclic G} := by
      exact_mod_cast Fintype.card_pos_iff.mpr hfeas
    have heq : G.orderedPathProb (depart i) (depart i) = 1 := by
      simp [orderedPathProb, (show ∀ (P : G.DirectedAssignment), P.Follows G (depart i) (depart i)
        from fun _ => .refl), hp.ne']
    rw [heq]
    exact G.green_diagonal_ge_one _ hn hbal (hdegree i) hfeas
  · have hv : site i ≠ site j := fun hh => h (site.injective hh)
    have he : depart i ≠ depart j := fun he => hv
      (Option.some.inj ((hd i).symm.trans (he ▸ hd j)))
    let e := Equiv.subtypeEquiv (Equiv.refl G.DirectedAssignment)
      (p := fun P => P.Acyclic G ∧ P.Follows G (depart i) (depart j))
      (q := fun P => P.Acyclic G ∧ P.Follows G (depart i) (arrive j))
      fun P => and_congr_right fun _ =>
        (P.follows_arrival_iff_departure G (ha j) (hd j) (hAu j) (hDu j) he).symm
    rw [G.orderedPathProb_eq_ratio, Nat.card_congr e]
    exact G.ordered_path_probability_le_green hv (hd i) (ha j) (hDu i) (hAu j)
      (fun u v hu hv => (hDu j u hu).trans (hDu j v hv).symm) hn hbal
      (fun v hv => by
        rcases (Set.mem_insert_iff.mp hv) with rfl | hv
        · exact hdegree i
        · rw [Set.mem_singleton_iff.mp hv]
          exact hdegree j)
      hfeas

end LorentzMirror.Retention.ArrowGraph
