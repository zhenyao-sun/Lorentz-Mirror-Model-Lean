import LorentzMirror.Homogenization.FairResidualPrediction

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

universe u v

/-- An ordered list of departure observations. Each query is made on the
graph left by the previous queries, so deleted labels cannot be queried. -/
inductive RevealHistory {V : Type u} [DecidableEq V] {E : Type v} [DecidableEq E]
    (G : ArrowGraph V E) :
    {F : Type v} → [DecidableEq F] → ArrowGraph V F → Type (max u (v + 1))
  | nil : RevealHistory G G
  | step {F : Type v} [DecidableEq F] {H : ArrowGraph V F}
      (prior : RevealHistory G H) (s : H.Arrival) (e : H.Departure)
      (hs : H.tail s.val = none) (he : H.tail e.val = H.head s.val) :
      RevealHistory G (H.advanceGraph s.val e.val)

namespace RevealHistory

variable {V : Type u} [DecidableEq V]
variable {E F : Type v} [DecidableEq E] [DecidableEq F]
variable {G : ArrowGraph V E} {H : ArrowGraph V F}

/-- The deterministic replay of a recorded history, starting with the full
assignment. Successful replay leaves the displayed final assignment. -/
inductive Replays : {F : Type v} → [DecidableEq F] → {H : ArrowGraph V F} →
    RevealHistory G H → G.AcyclicAssignments → H.AcyclicAssignments → Prop
  | nil (P : G.AcyclicAssignments) : Replays .nil P P
  | step {F : Type v} [DecidableEq F] {H : ArrowGraph V F}
      (prior : RevealHistory G H) (P : G.AcyclicAssignments)
      (Q : H.AcyclicAssignments) (s : H.Arrival) (e : H.Departure)
      (hs : H.tail s.val = none) (he : H.tail e.val = H.head s.val)
      (history : Replays prior P Q) (hp : Q.val.pair s = e) :
      Replays (.step prior s e hs he) P
        (H.advanceAcyclicEquiv s e hs he ⟨Q.val, hp, Q.property⟩)

/-- Undo all recorded deletions, recovering the original full assignment. -/
noncomputable def restore (r : RevealHistory G H) : H.AcyclicAssignments ↪ G.AcyclicAssignments := by
  induction r with
  | nil => exact Function.Embedding.refl _
  | @step _ _ J pre s e hs he ih =>
    let back := (J.advanceAcyclicEquiv s e hs he).symm.toEmbedding
    let forget : {P : J.DirectedAssignment // P.pair s = e ∧ P.Acyclic J} ↪
        J.AcyclicAssignments :=
      ⟨fun P => ⟨P.val, P.property.2⟩,
        fun _ _ h => Subtype.ext (congrArg (fun P : J.AcyclicAssignments => P.val) h)⟩
    exact (back.trans forget).trans ih

theorem replays_restore (r : RevealHistory G H) (Q : H.AcyclicAssignments) :
    Replays r (r.restore Q) Q := by
  induction r with
  | nil => exact .nil Q
  | @step _ _ J pre s e hs he ih =>
    let P := (J.advanceAcyclicEquiv s e hs he).symm Q
    have h := Replays.step pre (pre.restore ⟨P.val, P.property.2⟩)
      ⟨P.val, P.property.2⟩ s e hs he (ih _) P.property.1
    rw [(J.advanceAcyclicEquiv s e hs he).apply_symm_apply Q] at h
    exact h

theorem restore_eq_of_replays {r : RevealHistory G H} {P Q} (h : Replays r P Q) :
    r.restore Q = P := by
  induction h with
  | nil => rfl
  | @step _ _ J pre P Q s e hs he history hp ih =>
    change pre.restore ⟨((J.advanceAcyclicEquiv s e hs he).symm
      (J.advanceAcyclicEquiv s e hs he ⟨Q.val, hp, Q.property⟩)).val, _⟩ = P
    refine (congrArg pre.restore (Subtype.ext ?_)).trans ih
    exact congrArg (fun X : {P : J.DirectedAssignment // P.pair s = e ∧ P.Acyclic J} => X.val)
      (Equiv.symm_apply_apply (J.advanceAcyclicEquiv s e hs he) ⟨Q.val, hp, Q.property⟩)

theorem replays_iff_restore (r : RevealHistory G H)
    (P : G.AcyclicAssignments) (Q : H.AcyclicAssignments) :
    Replays r P Q ↔ r.restore Q = P :=
  ⟨restore_eq_of_replays, fun h => h ▸ replays_restore r Q⟩

omit [DecidableEq V] in
/-- The only interior site that a query can exhaust is the old tail of
the revealed departure. It stays occupied exactly when another departure
at that site remains. -/
theorem advance_occupied_iff (s : H.Arrival) (e : H.Departure)
    (hs : H.tail s.val = none) (x : V) :
    x ∉ (H.advanceGraph s.val e.val).emptySites ↔
      ∃ a : F, a ≠ e.val ∧ H.tail a = some x := by
  change (¬ ∀ a, (H.advanceGraph s.val e.val).tail a ≠ some x) ↔ _
  rw [not_forall_not]
  constructor
  · rintro ⟨a, ha⟩
    have hne : a.val ≠ e.val := by
      intro he
      simp [ArrowGraph.advanceGraph, he] at ha
    exact ⟨a.val, hne, by simpa [ArrowGraph.advanceGraph, hne] using ha⟩
  · rintro ⟨a, hae, ha⟩
    have has : a ≠ s.val := by
      rintro rfl
      simp [hs] at ha
    exact ⟨⟨a, has⟩, by simpa [ArrowGraph.advanceGraph, hae] using ha⟩

omit [DecidableEq V] [DecidableEq F] in
/-- A forced departure is revealed with certainty on the entire residual
posterior. In particular conditioning on it does not change any payoff
mean prior to advancing the first entrance. -/
theorem pair_eq_of_unique_departure (s : H.Arrival) (e : H.Departure)
    (unique : ∀ a, H.tail a = H.head s.val → a = e.val)
    (P : H.AcyclicAssignments) : P.val.pair s = e :=
  Subtype.ext (unique _ (P.val.atVertex s))

omit [DecidableEq V] in
/-- When a second arrival is at the same site, the old tail necessarily
has another departure, even before the assignments are averaged. -/
theorem advance_occupied_of_second_arrival (s t : H.Arrival) (e : H.Departure)
    (hs : H.tail s.val = none) (hst : s ≠ t) (x : V)
    (ht : H.head t.val = some x) (P : H.AcyclicAssignments) (hp : P.val.pair s = e) :
    x ∉ (H.advanceGraph s.val e.val).emptySites := by
  apply (advance_occupied_iff s e hs x).mpr
  refine ⟨(P.val.pair t).val, fun h => hst (P.val.pair.injective ?_), ?_⟩
  · exact hp.trans (Subtype.ext h.symm)
  · exact (P.val.atVertex t).trans ht

/-- Every terminal path whose starting label survives the deletion is
unchanged. This includes the second source and the new first source. -/
theorem advance_endsAt_iff (s : H.Arrival) (e : H.Departure)
    (hs : H.tail s.val = none) (he : H.tail e.val = H.head s.val)
    (P : H.AcyclicAssignments) (hp : P.val.pair s = e)
    (a b : {a : F // a ≠ s.val}) :
    let Q := H.advanceAcyclicEquiv s e hs he ⟨P.val, hp, P.property⟩
    EndsAt (Q.val.next (H.advanceGraph s.val e.val)) a b ↔
      EndsAt (P.val.next H) a.val b.val := by
  let Q := H.advanceAcyclicEquiv s e hs he ⟨P.val, hp, P.property⟩
  let new := Q.val.next (H.advanceGraph s.val e.val)
  let old := P.val.next H
  have hstep (x : {a : F // a ≠ s.val}) : new x = keepArrow s.val (old x.val) :=
    H.advanceAssignment_next s e hs he ⟨P.val, hp⟩ x
  have noenter (x : F) : old x ≠ some s.val := by
    change P.val.next H x ≠ _
    unfold ArrowGraph.DirectedAssignment.next
    split
    · simp
    · intro h
      exact (P.val.pair _).property (by rw [Option.some.inj h, hs])
  change EndsAt new a b ↔ EndsAt old a.val b.val
  constructor
  · intro h
    induction h with
    | terminal hx =>
      rw [hstep] at hx
      apply EndsAt.terminal
      cases hh : old _ with
      | none => rfl
      | some y =>
        have hy : y ≠ s.val := fun eq => noenter _ (hh.trans (congrArg some eq))
        rw [hh, keepArrow_some hy] at hx
        contradiction
    | step hx _ ih =>
      exact EndsAt.step (eq_of_keepArrow_eq_some ((hstep _).symm.trans hx)) ih
  · intro h
    have lift {x y : F} (hxy : EndsAt old x y) :
        ∀ (hx : x ≠ s.val) (hy : y ≠ s.val), EndsAt new ⟨x,hx⟩ ⟨y,hy⟩ := by
      induction hxy with
      | terminal hz =>
        intro hx _
        exact EndsAt.terminal ((hstep _).trans (congrArg (keepArrow s.val) hz))
      | step hx _ ih =>
        intro hne hy
        have hz : _ ≠ s.val := fun eq => noenter _ (hx.trans (congrArg some eq))
        exact EndsAt.step ((hstep _).trans ((congrArg (keepArrow s.val) hx).trans
          (keepArrow_some hz))) (ih hz hy)
    exact lift h a.property b.property

/-- Identify the original label of each arrow still present at the end
of the history. -/
noncomputable def labelEmbedding (r : RevealHistory G H) : F ↪ E := by
  induction r with
  | nil => exact Function.Embedding.refl _
  | step pre s e hs he ih =>
    exact (Function.Embedding.subtype _).trans ih

/-- A retained source stays a source throughout the actual history. -/
theorem tail_eq_none_of_source (r : RevealHistory G H) (b : F)
    (ha : G.tail (r.labelEmbedding b) = none) : H.tail b = none := by
  induction r with
  | nil => exact ha
  | @step _ _ J pre s e hs he ih =>
    have hprev : J.tail b.val = none := ih b.val ha
    simp [ArrowGraph.advanceGraph, hprev]

/-- The terminal connection of two surviving labels is identical before
and after the entire replay. In particular the unchecked second source
keeps its actual terminal payoff. -/
theorem Replays.endsAt_iff {r : RevealHistory G H} {P Q} (h : r.Replays P Q)
    (x y : F) :
    EndsAt (Q.val.next H) x y ↔
      EndsAt (P.val.next G) (r.labelEmbedding x) (r.labelEmbedding y) := by
  induction h with
  | nil P => rfl
  | @step _ _ J pre P Q s e hs he history hp ih =>
    exact (advance_endsAt_iff s e hs he Q hp x y).trans (ih x.val y.val)

end RevealHistory

section Physical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))
  {F : Type} [DecidableEq F] {G : ArrowGraph (Site d) F}
  (r : RevealHistory (B.physicalCompression flags known hW).graph G)

/-- Embed the complete residual assignment and inactive matching in the
original augmented physical sample space after any finite history. -/
noncomputable def fairHistoryProfile :
    (G.AcyclicAssignments × B.InactiveCompletions flags known) ↪ FairProfile region cuts :=
  (r.restore.prodMap (Function.Embedding.refl _)).trans (B.compressedFairProfile flags known hW)

theorem mem_fairHistoryProfile_iff [Fintype G.AcyclicAssignments] (w : FairProfile region cuts) :
    w ∈ Finset.univ.map (fairHistoryProfile B flags known hW r) ↔
    ∃ (P : (B.physicalCompression flags known hW).graph.AcyclicAssignments ×
        B.InactiveCompletions flags known) (Q : G.AcyclicAssignments),
      r.Replays P.1 Q ∧ B.compressedFairProfile flags known hW P = w := by
  constructor
  · intro hw
    obtain ⟨⟨Q,I⟩, _, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨(r.restore Q,I), Q, r.replays_restore Q, rfl⟩
  · rintro ⟨⟨P,I⟩, Q, hQ, rfl⟩
    refine Finset.mem_map.mpr ⟨(Q,I), Finset.mem_univ _, ?_⟩
    change B.compressedFairProfile flags known hW (r.restore Q,I) = _
    rw [RevealHistory.restore_eq_of_replays hQ]

/-- A forced query does not shrink the observed physical event. This
identifies the before and after conditioning events even if the old
entrance vanishes from the occupied support. -/
theorem fairHistoryProfile_forced [Fintype G.AcyclicAssignments]
    (s : G.Arrival) (e : G.Departure) (hs : G.tail s.val = none)
    (he : G.tail e.val = G.head s.val)
    [Fintype (G.advanceGraph s.val e.val).AcyclicAssignments]
    (unique : ∀ a, G.tail a = G.head s.val → a = e.val) :
    Finset.univ.map (fairHistoryProfile B flags known hW (r.step s e hs he)) =
      Finset.univ.map (fairHistoryProfile B flags known hW r) := by
  ext w
  constructor
  · intro hw
    obtain ⟨⟨Q,I⟩, _, rfl⟩ := Finset.mem_map.mp hw
    let P := (G.advanceAcyclicEquiv s e hs he).symm Q
    exact Finset.mem_map.mpr ⟨(⟨P.val,P.property.2⟩,I), Finset.mem_univ _, rfl⟩
  · intro hw
    obtain ⟨P, Q, hQ, hw⟩ := (mem_fairHistoryProfile_iff B flags known hW r w).mp hw
    have hp := RevealHistory.pair_eq_of_unique_departure s e unique Q
    exact (mem_fairHistoryProfile_iff B flags known hW (r.step s e hs he) w).mpr
      ⟨P, _, .step r P.1 Q s e hs he hQ hp, hw⟩

/-- An exit test on the residual graph describes exactly the original
physical terminal event intersected with the recorded history. -/
theorem mem_fairHistoryExit_iff [Fintype G.AcyclicAssignments] (w : FairProfile region cuts)
    (a b : F) :
    w ∈ (Finset.univ.filter (fun Q : G.AcyclicAssignments => EndsAt (Q.val.next G) a b) ×ˢ
        (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (fairHistoryProfile B flags known hW r) ↔
    ∃ (P : (B.physicalCompression flags known hW).graph.AcyclicAssignments ×
        B.InactiveCompletions flags known) (Q : G.AcyclicAssignments),
      r.Replays P.1 Q ∧ B.compressedFairProfile flags known hW P = w ∧
      EndsAt (P.1.val.next (B.physicalCompression flags known hW).graph)
        (r.labelEmbedding a) (r.labelEmbedding b) := by
  constructor
  · intro hw
    obtain ⟨⟨Q,I⟩, hQ, rfl⟩ := Finset.mem_map.mp hw
    have hReplay := r.replays_restore Q
    exact ⟨(r.restore Q,I), Q, hReplay, rfl, (hReplay.endsAt_iff a b).mp
      (Finset.mem_filter.mp (Finset.mem_product.mp hQ).1).2⟩
  · rintro ⟨⟨P,I⟩, Q, hQ, rfl, hEnds⟩
    refine Finset.mem_map.mpr ⟨(Q,I), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ.endsAt_iff a b).mpr hEnds⟩,
        Finset.mem_univ _⟩, ?_⟩
    change B.compressedFairProfile flags known hW (r.restore Q,I) = _
    rw [RevealHistory.restore_eq_of_replays hQ]

/-- The actual fair physical posterior is uniform on the remaining
assignments after an arbitrary finite sequence of departure observations. -/
theorem fairHistoryProfile_cond [Fintype G.AcyclicAssignments] (p : ℝ)
    (D : Finset G.AcyclicAssignments)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0) :
    (fairProfileLaw region cuts p)[
      (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (fairHistoryProfile B flags known hW r)) : Set (FairProfile region cuts)) |
      (↑(Finset.univ.map (fairHistoryProfile B flags known hW r)) :
        Set (FairProfile region cuts))] =
      (D.card : ℝ≥0∞) / (Fintype.card G.AcyclicAssignments : ℝ≥0∞) := by
  let I := B.InactiveCompletions flags known
  let F := fairHistoryProfile B flags known hW r
  have hI : (Fintype.card I : ℝ≥0∞) ≠ 0 := by
    intro hz
    have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hz)
    have hU : (Finset.univ : Finset (G.AcyclicAssignments × I)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x _ => hEmpty.false x.2
    exact hpos (by simp only [hU, Finset.map_empty, Finset.coe_empty, measure_empty])
  change (fairProfileLaw region cuts p)[↑((D ×ˢ (Finset.univ : Finset I)).map F) |
      ↑(Finset.univ.map F)] = _
  rw [fairProfileLaw_cond_of_flags region cuts p _ _
    (Finset.map_subset_map.mpr (Finset.subset_univ _)) (flags := flags) _ hpos,
    Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_product, Fintype.card_prod,
    Finset.card_univ, Nat.cast_mul, Nat.cast_mul]
  · exact ENNReal.mul_div_mul_right _ _ hI (ENNReal.natCast_ne_top _)
  · intro w hw
    obtain ⟨P, _, _, rfl⟩ := (mem_fairHistoryProfile_iff B flags known hW r w).mp hw
    exact ((B.mem_compressedFairProfile_iff flags known hW _).mp
      (Finset.mem_map.mpr ⟨P, Finset.mem_univ _, rfl⟩)).1.1

/-- The exit prediction is the occupied residual Green entry at every
positive-mass physical reveal history. Any surviving source may be tested. -/
theorem fairHistoryExit_toReal [Fintype F] [Fintype G.AcyclicAssignments] (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0)
    (a b : F) (ha : G.tail a = none) (hb : G.head b = none)
    (x y : G.OccupiedSite) (hx : G.head a = some x.val) (hy : G.tail b = some y.val) :
    let D := Finset.univ.filter (fun P : G.AcyclicAssignments => EndsAt (P.val.next G) a b)
    let J := G.supportGraph
    ((fairProfileLaw region cuts p)[
      (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (fairHistoryProfile B flags known hW r)) : Set (FairProfile region cuts)) |
      (↑(Finset.univ.map (fairHistoryProfile B flags known hW r)) :
        Set (FairProfile region cuts))]).toReal =
      ((exitLaplacian (fun z (c : J.ExitArrow z) => J.head c.val)).map (Int.castRingHom ℝ))⁻¹ x y := by
  dsimp only
  let D := Finset.univ.filter (fun P : G.AcyclicAssignments => EndsAt (P.val.next G) a b)
  change ((fairProfileLaw region cuts p)[↑((D ×ˢ Finset.univ).map
    (fairHistoryProfile B flags known hW r)) | ↑(Finset.univ.map
    (fairHistoryProfile B flags known hW r))]).toReal = _
  rw [fairHistoryProfile_cond B flags known hW r p D hpos,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hnon : Nonempty G.AcyclicAssignments := by
    by_contra h
    let : IsEmpty G.AcyclicAssignments := not_nonempty_iff.mp h
    have hempty : (Finset.univ : Finset (G.AcyclicAssignments ×
        B.InactiveCompletions flags known)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun z _ => isEmptyElim z.1
    exact hpos (by simp only [hempty, Finset.map_empty, Finset.coe_empty, measure_empty])
  let P := Classical.choice hnon
  let Exit := {Q : G.DirectedAssignment // Q.Acyclic G ∧ EndsAt (Q.next G) a b}
  let eq : {Q : G.AcyclicAssignments // EndsAt (Q.val.next G) a b} ≃ Exit :=
    ⟨fun Q => ⟨Q.val.val, Q.val.property, Q.property⟩,
      fun Q => ⟨⟨Q.val, Q.property.1⟩, Q.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hD : D.card = Nat.card Exit := by
    rw [← Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hD, ← Nat.card_eq_fintype_card]
  exact G.terminal_connection_ratio_support P.val P.property ha hb hx hy

end Physical

end LorentzMirror.Homogenization
