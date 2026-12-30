import LorentzMirror.Homogenization.CompressedExitLabels
import LorentzMirror.Moments.FiniteExitLaw

open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

private theorem option_map_injective {X Y : Type*} {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (Option.map f) := by
  intro x y h
  cases x <;> cases y <;> simp_all
  exact hf h

section Reindex

variable {X Y L E : Type*} (G : ArrowGraph X L) (H : ArrowGraph Y E)
  (labels : L ≃ E) (vertex : Y ↪ X)
  (ht : ∀ e, Option.map vertex (H.tail (labels e)) = G.tail e)
  (hh : ∀ e, Option.map vertex (H.head (labels e)) = G.head e)

private noncomputable def arrivalReindex : G.Arrival ≃ H.Arrival :=
  labels.subtypeEquiv fun e => by
    rw [← hh]
    cases H.head (labels e) <;> simp

private noncomputable def departureReindex : G.Departure ≃ H.Departure :=
  labels.subtypeEquiv fun e => by
    rw [← ht]
    cases H.tail (labels e) <;> simp

/-- Reindex labelled assignments along an arrow equivalence and
injectively reindex the occupied vertex locations. -/
noncomputable def assignmentReindex : G.DirectedAssignment ≃ H.DirectedAssignment := by
  let a := arrivalReindex G H labels vertex hh
  let b := departureReindex G H labels vertex ht
  let f (P : G.DirectedAssignment) : H.DirectedAssignment :=
    ⟨a.symm.trans (P.pair.trans b),fun e => by
      apply option_map_injective vertex.injective
      change Option.map vertex (H.tail (labels (P.pair (a.symm e)).val)) =
        Option.map vertex (H.head e.val)
      rw [ht, P.atVertex]
      exact (hh (a.symm e).val).symm.trans (congrArg (fun z : H.Arrival => Option.map vertex (H.head z.val))
        (a.apply_symm_apply e))⟩
  let g (P : H.DirectedAssignment) : G.DirectedAssignment :=
    ⟨a.trans (P.pair.trans b.symm),fun e => by
      change G.tail (b.symm (P.pair (a e))).val = G.head e.val
      rw [← ht,← hh]
      change Option.map vertex (H.tail (b (b.symm (P.pair (a e)))).val) =
        Option.map vertex (H.head (a e).val)
      rw [b.apply_symm_apply,P.atVertex]⟩
  refine ⟨f,g,?_,?_⟩
  · intro P
    apply ArrowGraph.DirectedAssignment.ext_pair
    apply Equiv.ext
    intro e
    change b.symm (b (P.pair (a.symm (a e)))) = P.pair e
    rw [a.symm_apply_apply,b.symm_apply_apply]
  · intro P
    apply ArrowGraph.DirectedAssignment.ext_pair
    apply Equiv.ext
    intro e
    change b (b.symm (P.pair (a (a.symm e)))) = P.pair e
    rw [a.apply_symm_apply,b.apply_symm_apply]

theorem assignmentReindex_next (P : G.DirectedAssignment) (e : L) :
    ((assignmentReindex G H labels vertex ht hh) P).next H (labels e) =
      Option.map labels (P.next G e) := by
  unfold ArrowGraph.DirectedAssignment.next
  by_cases hn : H.head (labels e) = none
  · have hn' : G.head e = none := by rw [← hh,hn]; rfl
    simp only [dite_eq_left hn, dite_eq_left hn', Option.map_none]
  · have hn' : G.head e ≠ none := by
      rw [← hh]
      cases hh' : H.head (labels e) with
      | none => exact (hn hh').elim
      | some x => simp
    rw [dite_eq_right hn,dite_eq_right hn']
    let a := arrivalReindex G H labels vertex hh
    have ha : a ⟨e,hn'⟩ = (⟨labels e,hn⟩ : H.Arrival) := rfl
    change some (labels (P.pair (a.symm ⟨labels e,hn⟩)).val) =
      some (labels (P.pair ⟨e,hn'⟩).val)
    rw [← ha,a.symm_apply_apply]

theorem assignmentReindex_endsAt (P : G.DirectedAssignment) (a b : L) :
    EndsAt (((assignmentReindex G H labels vertex ht hh) P).next H) (labels a) (labels b) ↔
      EndsAt (P.next G) a b := by
  let Q := (assignmentReindex G H labels vertex ht hh) P
  have forward {x y} (h : EndsAt (P.next G) x y) : EndsAt (Q.next H) (labels x) (labels y) := by
    induction h with
    | terminal hn =>
      exact .terminal (by rw [assignmentReindex_next,hn]; rfl)
    | step hn _ ih =>
      exact .step (by rw [assignmentReindex_next,hn]; rfl) ih
  have backward {x y} (h : EndsAt (Q.next H) x y) :
      EndsAt (P.next G) (labels.symm x) (labels.symm y) := by
    have hv (e : E) : P.next G (labels.symm e) = Option.map labels.symm (Q.next H e) := by
      nth_rw 2 [← labels.apply_symm_apply e]
      rw [assignmentReindex_next]
      cases P.next G (labels.symm e) <;> simp
    induction h with
    | terminal hn => exact .terminal (by rw [hv,hn]; rfl)
    | step hn _ ih => exact .step (by rw [hv,hn]; rfl) ih
  exact ⟨fun h => by simpa using backward h,forward⟩

/-- Acyclic assignments correspond bijectively, with every terminal
label transported by the same physical arrow equivalence. -/
noncomputable def acyclicAssignmentReindex : G.AcyclicAssignments ≃ H.AcyclicAssignments :=
  (assignmentReindex G H labels vertex ht hh).subtypeEquiv (fun P => by
    constructor
    · intro h e
      obtain ⟨y,hy⟩ := EndsAt.exists_of_reachesSink (h (labels.symm e))
      have he := (assignmentReindex_endsAt G H labels vertex ht hh P _ _).mpr hy
      simpa using he.reachesSink
    · intro h e
      obtain ⟨y,hy⟩ := EndsAt.exists_of_reachesSink (h (labels e))
      have h' : EndsAt (((assignmentReindex G H labels vertex ht hh) P).next H)
          (labels e) (labels (labels.symm y)) := by simpa using hy
      exact ((assignmentReindex_endsAt G H labels vertex ht hh P _ _).mp h').reachesSink)

end Reindex

section Physical

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "C" => (V.exposureCompression ω s core flags hblank)
local notation "J" => (V.exposureJumpLabelEquiv ω s core flags hblank hcore)

/-- The exact, labelled conditional endpoint count in the finite
physical report is the physical outgoing walk's limit probability.
This form treats sources and sinks incident to interior vertices. -/
theorem compressed_exitCount_is_physical_walk_limit
    (a b : (C).Label) (x y : V.Interior ω core) (t u : V.Terminal)
    (ha : (V.directed ω core (V.orientationFromSigns ω core s)).tail (J a) = .inr t)
    (hax : (V.directed ω core (V.orientationFromSigns ω core s)).head (J a) = .inl x)
    (hb : (V.directed ω core (V.orientationFromSigns ω core s)).head (J b) = .inr u)
    (hby : (V.directed ω core (V.orientationFromSigns ω core s)).tail (J b) = .inl y) :
    Tendsto (fun n => (V.directed ω core (V.orientationFromSigns ω core s)).exitPrefix
      (DirectedNetwork.sinkPayoff u) n x) atTop
      (𝓝 ((Nat.card {P : (C).graph.AcyclicAssignments //
        EndsAt (P.val.next (C).graph) a b} : ℝ) / Nat.card (C).graph.AcyclicAssignments)) := by
  let G := (C).graph
  let H := V.physicalGraph ω core s
  let v : V.Interior ω core ↪ Site d :=
    ⟨physicalInteriorSite V ω core,physicalInteriorSite_injective V ω core⟩
  let ht := exposure_label_physicalTail V ω s core flags hblank hcore
  let hh := exposure_label_physicalHead V ω s core flags hblank hcore
  let eq := acyclicAssignmentReindex G H J v ht hh
  let subEq := eq.subtypeEquiv
    (p := fun P : G.AcyclicAssignments => EndsAt (P.val.next G) a b)
    (q := fun P : H.AcyclicAssignments => EndsAt (P.val.next H) (J a) (J b))
    (fun P => (assignmentReindex_endsAt G H J v ht hh P.val a b).symm)
  let unpack : {P : H.AcyclicAssignments // EndsAt (P.val.next H) (J a) (J b)} ≃
      {P : H.DirectedAssignment // P.Acyclic H ∧ EndsAt (P.next H) (J a) (J b)} :=
    ⟨fun P => ⟨P.val.val,P.val.property,P.property⟩,fun P => ⟨⟨P.val,P.property.1⟩,P.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr (subEq.trans unpack),Nat.card_congr eq]
  exact V.physical_assignment_ratio_is_walk_limit ω core s (J a) (J b) x y t u ha hax hb hby

/-- The original fair marked physical experiment, conditioned on an
observed report, gives the outgoing walk's exit probability at each
labelled sink with an interior tail. -/
theorem fairPhysical_exit_probability_is_walk_limit
    (p : ℝ) (hpos : fairProfileLaw V.sites V.cuts p (Finset.univ.map
      ((V.exposureBoxOrientation ω s).compressedFairProfile flags (V.exposureKnown ω core)
        (V.exposure_feasible ω s core flags hblank))) ≠ 0)
    (a b : (C).Label) (x y : V.Interior ω core) (t u : V.Terminal)
    (ha : (V.directed ω core (V.orientationFromSigns ω core s)).tail (J a) = .inr t)
    (hax : (V.directed ω core (V.orientationFromSigns ω core s)).head (J a) = .inl x)
    (hb : (V.directed ω core (V.orientationFromSigns ω core s)).head (J b) = .inr u)
    (hby : (V.directed ω core (V.orientationFromSigns ω core s)).tail (J b) = .inl y) :
    let G := (C).graph
    let O := V.exposureBoxOrientation ω s
    let known := V.exposureKnown ω core
    let hW := V.exposure_feasible ω s core flags hblank
    let D : Finset G.AcyclicAssignments := Finset.univ.filter fun P => EndsAt (P.val.next G) a b
    Tendsto (fun n => (V.directed ω core (V.orientationFromSigns ω core s)).exitPrefix
      (DirectedNetwork.sinkPayoff u) n x) atTop
      (𝓝 (((fairProfileLaw V.sites V.cuts p)[
        (↑((D ×ˢ (Finset.univ : Finset (O.InactiveCompletions flags known))).map
          (O.compressedFairProfile flags known hW)) : Set (FairProfile V.sites V.cuts)) |
        (↑(Finset.univ.map (O.compressedFairProfile flags known hW)) :
          Set (FairProfile V.sites V.cuts))]).toReal)) := by
  intro G O known hW D
  erw [O.compressedFairProfile_cond_active flags known hW p D hpos,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hc : D.card = Nat.card {P : G.AcyclicAssignments // EndsAt (P.val.next G) a b} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  change Tendsto _ atTop (𝓝 ((D.card : ℝ) / Fintype.card G.AcyclicAssignments))
  rw [hc, ← Nat.card_eq_fintype_card]
  exact compressed_exitCount_is_physical_walk_limit V ω s core flags hblank hcore
    a b x y t u ha hax hb hby

/-- On a direct source-to-terminal arrow the same fair posterior
probability is the deterministic payoff at that label. -/
theorem fairPhysical_direct_exit_probability
    (p : ℝ) (hpos : fairProfileLaw V.sites V.cuts p (Finset.univ.map
      ((V.exposureBoxOrientation ω s).compressedFairProfile flags (V.exposureKnown ω core)
        (V.exposure_feasible ω s core flags hblank))) ≠ 0)
    (a b : (C).Label) (ha : (C).graph.head a = none) :
    let G := (C).graph
    let O := V.exposureBoxOrientation ω s
    let known := V.exposureKnown ω core
    let hW := V.exposure_feasible ω s core flags hblank
    let D : Finset G.AcyclicAssignments := Finset.univ.filter fun P => EndsAt (P.val.next G) a b
    ((fairProfileLaw V.sites V.cuts p)[
      (↑((D ×ˢ (Finset.univ : Finset (O.InactiveCompletions flags known))).map
        (O.compressedFairProfile flags known hW)) : Set (FairProfile V.sites V.cuts)) |
      (↑(Finset.univ.map (O.compressedFairProfile flags known hW)) :
        Set (FairProfile V.sites V.cuts))]).toReal = if a = b then 1 else 0 := by
  intro G O known hW D
  erw [O.compressedFairProfile_cond_active flags known hW p D hpos,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  let Q : G.AcyclicAssignments :=
    O.compressedCompletionsEquiv flags known hW (Classical.choice hW)
  have hCard : (Fintype.card G.AcyclicAssignments : ℝ) ≠ 0 := by
    haveI : Nonempty G.AcyclicAssignments := ⟨Q⟩
    exact_mod_cast Fintype.card_pos.ne'
  have hAt (P : G.AcyclicAssignments) : EndsAt (P.val.next G) a a :=
    EndsAt.terminal (by rw [ArrowGraph.DirectedAssignment.next,dite_eq_left ha])
  change (D.card : ℝ) / Fintype.card G.AcyclicAssignments = _
  by_cases h : a = b
  · have hD : D = Finset.univ := by
      ext P
      have hP : EndsAt (P.val.next G) a b := h ▸ hAt P
      simp [D,hP]
    rw [hD,Finset.card_univ,div_self hCard,ite_eq_left h]
  · have hD : D = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro P hP
      have hEnds := (Finset.mem_filter.mp hP).2
      exact h ((hAt P).unique hEnds)
    rw [hD,Finset.card_empty,Nat.cast_zero,zero_div,ite_eq_right h]

end Physical

end LorentzMirror.Homogenization
