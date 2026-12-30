import LorentzMirror.Affine.SelectedJumpLabels
import LorentzMirror.Escape.Retention.SubdividedPosterior

namespace LorentzMirror.Moments.CutVolume

open Retention
open scoped Classical

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)

local notation "B" => V.exposureBoxOrientation ω s

private theorem elementary_next_entry (P : (B).graph.DirectedAssignment)
    (hP : (B).Realizes ω P) {a b : (B).Label} (h : P.next (B).graph a = some b) :
    V.pathEntry ω (V.elementaryLabelDart ω s a) = V.pathEntry ω (V.elementaryLabelDart ω s b) := by
  have ha : (B).graph.head a ≠ none := fun ha => by
    rw [ArrowGraph.DirectedAssignment.next, dite_eq_left ha] at h
    contradiction
  let i : (B).graph.Arrival := ⟨a,ha⟩
  let j := P.pair i
  have hb : j.val = b := by
    rw [ArrowGraph.DirectedAssignment.next, dite_eq_right ha] at h
    exact Option.some.inj h
  let A := V.alternating ω (∅ : Finset (Site d))
  let x : V.PortAt := (⟨((B).arrivalPort i).val.1, ((B).arrivalPort i).property.1⟩,
    ((B).arrivalPort i).val.2)
  let y : V.PortAt := (⟨((B).departurePort j).val.1, ((B).departurePort j).property.1⟩,
    ((B).departurePort j).val.2)
  have hc : (A.cross (V.elementaryLabelDart ω s a)).val = .inl x :=
    V.elementaryLabel_cross_arrival ω s i
  have hd : (V.elementaryLabelDart ω s j.val).val = .inl y :=
    V.elementaryLabel_departure ω s j
  have hm : V.scatter ω (.inl x) = .inl y := by
    have hh := hP i
    change (x.1.val, ω x.1.val x.2) = (y.1.val, y.2) at hh
    obtain ⟨hx',hy'⟩ := Prod.mk.inj hh
    exact congrArg Sum.inl (Prod.ext (Subtype.ext hx') hy')
  have ht : A.turn (A.cross (V.elementaryLabelDart ω s a)) = V.elementaryLabelDart ω s j.val := by
    apply Subtype.ext
    change V.exposedTurn ω ∅ (A.cross (V.elementaryLabelDart ω s a)).val = _
    rw [hc,hd]
    simpa [exposedTurn] using hm
  let ax : V.ActiveDart ω := ⟨.inl x, hc ▸ (A.cross (V.elementaryLabelDart ω s a)).property⟩
  have hx : A.cross (V.elementaryLabelDart ω s a) = ax := Subtype.ext hc
  rw [← hb, ← ht, hx, V.pathEntry_scatter_site]
  change _ = V.reverseJump ω ∅ (V.pathEntry ω ax)
  rw [← hx, V.pathEntry_cross, V.reverseJump_reverseJump]

theorem elementary_endsAt_entry (P : (B).graph.DirectedAssignment)
    (hP : (B).Realizes ω P) {a b : (B).Label}
    (h : EndsAt (P.next (B).graph) a b) :
    V.pathEntry ω (V.elementaryLabelDart ω s a) = V.pathEntry ω (V.elementaryLabelDart ω s b) := by
  induction h with
  | terminal _ => rfl
  | step hh _ ih => exact (V.elementary_next_entry ω s P hP hh).trans ih

private theorem elementary_sink_cross_terminal (b : (B).graph.Sink) :
    ∃ t : V.Terminal, V.cross (V.elementaryLabelDart ω s b.val).val = .inr t := by
  rcases (B).head_eq_none_iff.mp b.property with ⟨o,ho,hcut⟩
  rw [ho]
  let x : V.PortAt := (⟨o.val.1,o.property.1⟩,o.val.2)
  have ht : V.IsTerminated x := (V.terminated_iff_not_kept x).2 hcut
  change ∃ t : V.Terminal, V.cross (.inl x) = .inr t
  exact ⟨⟨x,ht⟩, by rw [cross,dite_eq_left ht]⟩

private theorem elementaryLabelDart_injective : Function.Injective (V.elementaryLabelDart ω s) := by
  intro a b h
  exact V.elementaryArrow_injective ω s (Subtype.ext (Subtype.ext h))

/-- In a fixed orientation the actual terminal arrow uniquely determines
the full directed path entry. -/
theorem elementary_sink_entry_injective :
    Function.Injective (fun b : (B).graph.Sink => V.pathEntry ω (V.elementaryLabelDart ω s b.val)) := by
  intro a b h
  let A := V.alternating ω (∅ : Finset (Site d))
  obtain ⟨ta,ha⟩ := V.elementary_sink_cross_terminal ω s a
  obtain ⟨tb,hb⟩ := V.elementary_sink_cross_terminal ω s b
  have hca : A.cross (V.elementaryLabelDart ω s a.val) = (V.terminalJump ω ∅ ta).val := Subtype.ext ha
  have hcb : A.cross (V.elementaryLabelDart ω s b.val) = (V.terminalJump ω ∅ tb).val := Subtype.ext hb
  have hentry (t : V.Terminal) : V.pathEntry ω (V.terminalJump ω ∅ t).val = V.terminalJump ω ∅ t :=
    V.pathEntry_eq_of_route ω _ _ (A.length_pos _) rfl
  have he := congrArg (V.reverseJump ω ∅) h
  rw [← V.pathEntry_cross, ← V.pathEntry_cross, hca, hcb, hentry, hentry] at he
  apply Subtype.ext
  apply V.elementaryLabelDart_injective ω s
  apply A.cross_involutive.injective
  rw [hca,hcb,he]

variable (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "C" => V.exposureCompression ω s core flags hblank
local notation "J" => V.exposureJumpLabelEquiv ω s core flags hblank hcore

/-- The actual observed profile provides a realizing report completion.
It uses the given field, including at unrevealed core sites. -/
theorem observedCompletion_realizes
    (P : (B).ActiveCompletions flags (V.exposureKnown ω core))
    (I : (B).InactiveCompletions flags (V.exposureKnown ω core))
    (h : (B).physicalProfile flags (V.exposureKnown ω core) (P,I) = fun x => (flags x, ω x.val)) :
    (B).Realizes ω P.val := by
  intro a
  let x : V.sites := ⟨((B).arrivalPort a).val.1, ((B).arrivalPort a).property.1⟩
  have hh := congrArg (fun w => (w x).2) h
  change ((B).complete P.val I.val x).val = ω x.val at hh
  have ha := (B).complete_realizes P.val I.val a
  change (x.val, (B).extendField ((B).complete P.val I.val) x.val ((B).arrivalPort a).val.2) = _ at ha
  change (x.val, ω x.val ((B).arrivalPort a).val.2) = _
  rwa [BoxOrientation.extendField, dite_eq_left x.property, hh] at ha

private theorem originalTerminal_exists (P : (B).graph.AcyclicAssignments) (e : (B).Label) :
    ∃ b : (B).graph.Sink, EndsAt (P.val.next (B).graph) e b.val := by
  obtain ⟨b,hb⟩ := EndsAt.exists_of_reachesSink (P.property e)
  have hb' : P.val.next (B).graph b = none := by
    induction hb with
    | terminal h => exact h
    | step _ _ ih => exact ih
  exact ⟨⟨b,(B).next_eq_none_iff.mp hb'⟩,hb⟩

/-- The physical path entry of a compressed arrow is the entry of its
assigned original sink. The report contraction keeps that sink's exact
label, including when it is the second half after a direct terminal arrow. -/
theorem exposure_terminalOf_entry
    (P : (B).ActiveCompletions flags (V.exposureKnown ω core))
    (hP : (B).Realizes ω P.val) (a : (C).Label) :
    let Q := (B).compressedCompletionsEquiv flags (V.exposureKnown ω core)
      (V.exposure_feasible ω s core flags hblank) P
    ∃ b : (B).graph.Sink,
      (C).graph.terminalOf Q.val Q.property a = ((C).sink b).val ∧
      V.pathEntry ω ((J) a).val.val = V.pathEntry ω (V.elementaryLabelDart ω s b.val) := by
  let S := V.exposureRouteStarts ω s core flags hblank
  let v := (S.equiv a).val
  let W := V.exposure_feasible ω s core flags hblank
  let R := (B).physicalReports flags (V.exposureKnown ω core)
  let A := (B).activeReportsEquiv flags (V.exposureKnown ω core) W
  let P' := A P
  let T : (B).graph.RouteContraction (C) := (B).graph.compressReports_routeContraction R ⟨A (Classical.choice W)⟩
  obtain ⟨b,hb⟩ := V.originalTerminal_exists ω s ⟨P.val,P.property.1⟩ v
  refine ⟨b, ?_, V.elementary_endsAt_entry ω s P.val hP hb⟩
  apply EndsAt.unique ((C).graph.terminalOf_spec _ _ _)
  have ht := T.endsAt P' hb
  rwa [T.head_contracts a v (S.head_eq a), T.sink_contracts] at ht

/-- Canonical unoriented representatives collapse precisely the two
directions of a physical terminal path. On arrows oriented by the same
signs, they determine the directed path entry uniquely. -/
theorem exposure_pathLabel_eq_iff_entry_eq (a b : (C).Label) :
    Affine.CutVolume.fullPathLabel V ω core ((J) a).val =
      Affine.CutVolume.fullPathLabel V ω core ((J) b).val ↔
    V.pathEntry ω ((J) a).val.val = V.pathEntry ω ((J) b).val.val := by
  let recover (r : V.PathRepresentative ω) :=
    if s.forward r.val then r.val else V.reverseJump ω ∅ r.val
  have hr (e : (C).Label) :
      recover (Affine.CutVolume.fullPathLabel V ω core ((J) e).val) = V.pathEntry ω ((J) e).val.val := by
    let z := V.pathEntry ω ((J) e).val.val
    have hz : s.forward z = true := ((J) e).property
    by_cases hrep : V.IsRepresentative ω z
    · change recover (if h : V.IsRepresentative ω z then ⟨z,h⟩
        else ⟨V.reverseJump ω ∅ z,(V.representative_reverse_iff ω z).2 h⟩) = z
      simp [hrep,recover,hz]
    · change recover (if h : V.IsRepresentative ω z then ⟨z,h⟩
        else ⟨V.reverseJump ω ∅ z,(V.representative_reverse_iff ω z).2 h⟩) = z
      simp [hrep,recover,s.opposite_forward,hz]
  constructor
  · intro h
    exact (hr a).symm.trans ((congrArg recover h).trans (hr b))
  · intro h
    exact congrArg (Affine.Raw.entryPathLabel (V := V) (ω := ω)) h

/-- On the realized marked field, grouping the original selected incidences
by full path equals grouping compressed arrows by their assigned sink. -/
theorem exposure_pathLabel_eq_iff_support_terminalOf_eq
    (P : (B).ActiveCompletions flags (V.exposureKnown ω core))
    (hP : (B).Realizes ω P.val) (a b : (C).Label) :
    let W := V.exposure_feasible ω s core flags hblank
    let Q := (B).supportedCompletionsEquiv flags (V.exposureKnown ω core) W
      ((B).compressedCompletionsEquiv flags (V.exposureKnown ω core) W P)
    Affine.CutVolume.fullPathLabel V ω core ((J) a).val =
      Affine.CutVolume.fullPathLabel V ω core ((J) b).val ↔
      (C).graph.supportGraph.terminalOf Q.val Q.property a =
        (C).graph.supportGraph.terminalOf Q.val Q.property b := by
  let W := V.exposure_feasible ω s core flags hblank
  let R := (B).compressedCompletionsEquiv flags (V.exposureKnown ω core) W P
  let Q := (B).supportedCompletionsEquiv flags (V.exposureKnown ω core) W R
  have hnext : Q.val.next (C).graph.supportGraph = R.val.next (C).graph :=
    (C).graph.supportAcyclic_next ((B).representativeAssignment flags (V.exposureKnown ω core) W).val R
  have ht (e : (C).Label) :
      (C).graph.supportGraph.terminalOf Q.val Q.property e = (C).graph.terminalOf R.val R.property e := by
    apply EndsAt.unique ((C).graph.supportGraph.terminalOf_spec _ _ _)
    rw [hnext]
    exact (C).graph.terminalOf_spec _ _ _
  change _ ↔ (C).graph.supportGraph.terminalOf Q.val Q.property a =
    (C).graph.supportGraph.terminalOf Q.val Q.property b
  rw [ht a,ht b,V.exposure_pathLabel_eq_iff_entry_eq]
  obtain ⟨i,hi,hie⟩ := V.exposure_terminalOf_entry ω s core flags hblank hcore P hP a
  obtain ⟨j,hj,hje⟩ := V.exposure_terminalOf_entry ω s core flags hblank hcore P hP b
  change (C).graph.terminalOf R.val R.property a = _ at hi
  change (C).graph.terminalOf R.val R.property b = _ at hj
  rw [hi,hj,hie,hje]
  constructor
  · intro he
    rw [V.elementary_sink_entry_injective ω s he]
  · intro he
    rw [(C).sink.injective (Subtype.ext he)]

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Affine.Raw

open Moments Retention
open scoped Classical BigOperators

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation ω s
local notation "C" => V.exposureCompression ω s core flags hblank

/-- The physical selected same-path count equals the weighted square sum
of the actual compressed assignment, with no loss at either end of a
selected jump. -/
theorem selectedSamePathPairs_eq_support_sq_mass (region : Finset (Site d))
    (P : (B).ActiveCompletions flags (V.exposureKnown ω core))
    (hP : (B).Realizes ω P.val) :
    let W := V.exposure_feasible ω s core flags hblank
    let Q := (B).supportedCompletionsEquiv flags (V.exposureKnown ω core) W
      ((B).compressedCompletionsEquiv flags (V.exposureKnown ω core) W P)
    let w (e : (C).Label) : ℝ := selectedEndMultiplicity V ω s core flags hblank hcore region e
    ((selectedSamePathPairs V ω core region).card : ℝ) =
      ∑ z, ((C).graph.supportGraph.terminalPathMass Q.val Q.property id w z)^2 := by
  let W := V.exposure_feasible ω s core flags hblank
  let G := (C).graph.supportGraph
  let Q := (B).supportedCompletionsEquiv flags (V.exposureKnown ω core) W
      ((B).compressedCompletionsEquiv flags (V.exposureKnown ω core) W P)
  let w (e : (C).Label) : ℝ := selectedEndMultiplicity V ω s core flags hblank hcore region e
  change ((selectedSamePathPairs V ω core region).card : ℝ) =
      ∑ z, (G.terminalPathMass Q.val Q.property (id : (C).Label → (C).Label) w z)^2
  rw [G.sum_terminalPathMass_sq Q.val Q.property id w,
    selectedSamePathPairs_card_grouped V ω s core flags hblank hcore region]
  simp only [Fintype.sum_prod_type, Nat.cast_sum, id_eq]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have h := V.exposure_pathLabel_eq_iff_support_terminalOf_eq ω s core flags hblank hcore P hP a b
  by_cases he : Affine.CutVolume.fullPathLabel V ω core
      ((V.exposureJumpLabelEquiv ω s core flags hblank hcore) a).val =
      Affine.CutVolume.fullPathLabel V ω core ((V.exposureJumpLabelEquiv ω s core flags hblank hcore) b).val
  · have ht : G.terminalOf Q.val Q.property a = G.terminalOf Q.val Q.property b := h.mp he
    simp [he,ht,Nat.cast_mul,w]
  · have ht : G.terminalOf Q.val Q.property a ≠ G.terminalOf Q.val Q.property b := h.not.mp he
    simp [he,ht]

/-- The total selected weight is the actual number of selected endpoint
incidences, regardless of orientation. -/
theorem selectedEndMultiplicity_sum (region : Finset (Site d)) :
    ∑ e : (C).Label, selectedEndMultiplicity V ω s core flags hblank hcore region e =
      (selectedFaceJumps (V := V) (ω := ω) (core := core) region).card := by
  let E := directedJumpEnds V ω s core flags hblank hcore
  let S := selectedFaceJumps (V := V) (ω := ω) (core := core) region
  let label (j : V.Jump ω core) := (E.symm j).1
  have hs : S.card = ∑ e : (C).Label, (S.filter (fun j => label j = e)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hs]
  apply Finset.sum_congr rfl
  intro e _
  symm
  change (S.filter (fun j => label j = e)).card =
    ((Finset.univ : Finset Bool).filter (fun b => E (e,b) ∈ S)).card
  refine Finset.card_bij (fun j _ => (E.symm j).2) ?_ ?_ ?_
  · intro j hj
    have he := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← he]; exact (E.apply_symm_apply j).symm ▸ (Finset.mem_filter.mp hj).1⟩
  · intro j hj k hk hb
    have he : (E.symm j).1 = (E.symm k).1 :=
      ((Finset.mem_filter.mp hj).2).trans ((Finset.mem_filter.mp hk).2).symm
    exact E.symm.injective (Prod.ext he hb)
  · intro b hb
    have he : E.symm (E (e,b)) = (e,b) := E.symm_apply_apply _
    have hf : label (E (e,b)) = e := congrArg Prod.fst he
    exact ⟨E (e,b),Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2,hf⟩,congrArg Prod.snd he⟩

theorem selectedEndMultiplicity_sq_sum_le (region : Finset (Site d)) :
    ∑ e : (C).Label, (selectedEndMultiplicity V ω s core flags hblank hcore region e : ℝ)^2 ≤
      2 * ((selectedFaceJumps (V := V) (ω := ω) (core := core) region).card : ℝ) := by
  have hcard := congrArg (fun n : ℕ => (n : ℝ))
    (selectedEndMultiplicity_sum V ω s core flags hblank hcore region)
  rw [Nat.cast_sum] at hcard
  rw [← hcard, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  let n : ℝ := selectedEndMultiplicity V ω s core flags hblank hcore region e
  have hn : n ≤ 2 := by dsimp [n]; exact_mod_cast selectedEndMultiplicity_le_two V ω s core flags hblank hcore region e
  have hn' : 0 ≤ n := Nat.cast_nonneg _
  exact (pow_two n).le.trans (mul_le_mul_of_nonneg_right hn hn')

end LorentzMirror.Affine.Raw
