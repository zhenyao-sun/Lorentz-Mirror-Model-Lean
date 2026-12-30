import LorentzMirror.Homogenization.ResidualNetwork

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
variable {G : ArrowGraph V E}

omit [DecidableEq V] [DecidableEq E] in
private theorem occupied_of_tail (a : E) {x : V} (h : G.tail a = some x) :
    x ∉ G.emptySites := fun hx => hx a h

omit [DecidableEq V] [DecidableEq E] in
private theorem occupied_of_head (P : G.DirectedAssignment) (a : E)
    {x : V} (h : G.head a = some x) : x ∉ G.emptySites :=
  occupied_of_tail _ ((P.atVertex ⟨a, h.trans_ne (Option.some_ne_none _)⟩).trans h)

omit [DecidableEq E] in
private theorem support_map_tail (a : E) :
    (G.supportGraph.tail a).map Subtype.val = G.tail a := by
  cases h : G.tail a with
  | none =>
    cases hs : G.supportGraph.tail a with
    | none => rfl
    | some x => exact (Option.some_ne_none _ (((G.support_tail_iff a x).mp hs).symm.trans h)).elim
  | some x =>
    rw [(G.support_tail_iff a ⟨x,occupied_of_tail a h⟩).mpr h]
    rfl

omit [DecidableEq E] in
private theorem support_map_head (P : G.DirectedAssignment) (a : E) :
    (G.supportGraph.head a).map Subtype.val = G.head a := by
  cases h : G.head a with
  | none =>
    cases hs : G.supportGraph.head a with
    | none => rfl
    | some x => exact (Option.some_ne_none _ (((G.support_head_iff a x).mp hs).symm.trans h)).elim
  | some x =>
    rw [(G.support_head_iff a ⟨x,occupied_of_head P a h⟩).mpr h]
    rfl

/-- If another departure at the revealed tail remains, the old and new
occupied sites form the same subset of the ambient lattice. -/
theorem advance_emptySites_eq (s : G.Arrival) (e : G.Departure)
    (hs : G.tail s.val = none) (x : V) (ht : G.tail e.val = some x)
    (remains : ∃ a, a ≠ e.val ∧ G.tail a = some x) :
    (G.advanceGraph s.val e.val).emptySites = G.emptySites := by
  ext y
  apply not_iff_not.mp
  rw [RevealHistory.advance_occupied_iff s e hs y]
  change (∃ a, a ≠ e.val ∧ G.tail a = some y) ↔ ¬ ∀ a, G.tail a ≠ some y
  rw [not_forall_not]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    by_cases hy : y = x
    · exact hy.symm ▸ remains
    · exact ⟨a, fun h => hy (Option.some.inj (ha.symm.trans ((congrArg G.tail h).trans ht))), ha⟩

/-- Equivalence of the old and new vertex index types when the
query keeps both graphs' physical occupied sites. -/
def occupiedEquivOfEq {F : Type*} {J : ArrowGraph V F} (h : J.emptySites = G.emptySites) :
    G.OccupiedSite ≃ J.OccupiedSite :=
  Equiv.subtypeEquivRight fun x => by rw [h]

omit [DecidableEq V] [DecidableEq E] in
theorem occupiedEquivOfEq_val {F : Type*} {J : ArrowGraph V F}
    (h : J.emptySites = G.emptySites) (x : G.OccupiedSite) :
    (occupiedEquivOfEq h x).val = x.val := rfl

/-- Advancing a label commutes with restricting to the common occupied
sites. The terminal option is transported with the same vertex
equivalence at both ends. -/
theorem supportGraph_advance_map (P : G.AcyclicAssignments)
    (s : G.Arrival) (e : G.Departure) (hs : G.tail s.val = none)
    (he : G.tail e.val = G.head s.val) (hp : P.val.pair s = e)
    (h : (G.advanceGraph s.val e.val).emptySites = G.emptySites)
    (a : {a : E // a ≠ s.val}) :
    let H := G.supportGraph.advanceGraph s.val e.val
    let J := G.advanceGraph s.val e.val
    let f := occupiedEquivOfEq h
    J.supportGraph.tail a = (H.tail a).map f ∧ J.supportGraph.head a = (H.head a).map f := by
  let J := G.advanceGraph s.val e.val
  let H := G.supportGraph.advanceGraph s.val e.val
  let Q : J.AcyclicAssignments := G.advanceAcyclicEquiv s e hs he ⟨P.val, hp, P.property⟩
  let f := occupiedEquivOfEq h
  change J.supportGraph.tail a = (H.tail a).map f ∧ J.supportGraph.head a = (H.head a).map f
  have hinj : Function.Injective (Option.map (Subtype.val : J.OccupiedSite → V)) :=
    Option.map_injective Subtype.val_injective
  constructor
  · apply hinj
    rw [support_map_tail, Option.map_map]
    change J.tail a = (H.tail a).map Subtype.val
    by_cases ha : a.val = e.val
    · simp [H, J, ArrowGraph.advanceGraph, ha]
    · change (if a.val = e.val then none else G.tail a.val) =
        (if a.val = e.val then none else G.supportGraph.tail a.val).map Subtype.val
      rw [ite_eq_right ha, ite_eq_right ha]
      exact (support_map_tail a.val).symm
  · apply hinj
    rw [support_map_head Q.val, Option.map_map]
    exact (support_map_head P.val a.val).symm

omit [DecidableEq V] [DecidableEq E] in
/-- Outgoing equations carry across an explicit reindexing of the
interior vertices, with unchanged arrow and terminal labels. -/
theorem arrowOutgoing_transport {W : Type*} {H : ArrowGraph W E} [Fintype E]
    (f : V ≃ W) (ht : ∀ a, H.tail a = (G.tail a).map f)
    (hh : ∀ a, H.head a = (G.head a).map f)
    (u : W → ℝ) (payoff : E → ℝ) (x : V) :
    arrowOutgoing G (u ∘ f) payoff x = arrowOutgoing H u payoff (f x) := by
  classical
  unfold arrowOutgoing
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ht a, hh a]
  cases h : G.tail a with
  | none => simp
  | some z =>
    cases hz : G.head a <;> simp [Function.comp_apply, f.apply_eq_iff_eq]

omit [DecidableEq V] [DecidableEq E] in
/-- The finite harmonic predictions coincide under the same
vertex reindexing as the physical residual arrows. -/
theorem labelledGreenPayoff_transport {W : Type*} {H : ArrowGraph W E}
    [Fintype V] [Fintype W] [Fintype E]
    (P : G.AcyclicAssignments) (Q : H.AcyclicAssignments)
    (occG : ∀ x, ∃ a, G.tail a = some x) (occH : ∀ x, ∃ a, H.tail a = some x)
    (f : V ≃ W) (ht : ∀ a, H.tail a = (G.tail a).map f)
    (hh : ∀ a, H.head a = (G.head a).map f) (payoff : E → ℝ) :
    labelledGreenPayoff (G := G) payoff =
      labelledGreenPayoff (G := H) payoff ∘ f := by
  let N := labelledNetwork G
  let R := labelledNetwork H
  have hb := labelledNetwork_balanced P.val
  have hg := labelledNetwork_reachesGround P occG
  have rb := labelledNetwork_balanced Q.val
  have rg := labelledNetwork_reachesGround Q occH
  have hG := (N.harmonic_iff_dirichlet (N.reachesSink_of_balanced hb hg) _ _).mp
    (labelledGreenPayoff_harmonic P occG payoff)
  have hH := (R.harmonic_iff_dirichlet (R.reachesSink_of_balanced rb rg) _ _).mp
    (labelledGreenPayoff_harmonic Q occH payoff)
  apply N.dirichlet_injective hg hb
  rw [hG]
  funext x
  have he := arrowOutgoing_transport f ht hh (labelledGreenPayoff (G := H) payoff) payoff x
  rw [arrowOutgoing_eq_dirichlet_sub, arrowOutgoing_eq_dirichlet_sub, hH, sub_self] at he
  exact (sub_eq_zero.mp he).symm

section Physical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))
  {F : Type} [DecidableEq F] {G : ArrowGraph (Site d) F}
  (history : RevealHistory (B.physicalCompression flags known hW).graph G)
  [Fintype F] [Fintype G.AcyclicAssignments]

/-- For a non-forced physical query, the two actual conditional terminal
means change antiparallel, with coefficient in the unit interval. The
second source survives the query and the two sources may enter the same
site. The new first source may already be terminal. -/
theorem fairHistoryComplexPayoff_nonforced
    (p : ℝ) (s t : G.Arrival) (e : G.Departure) (hst : s.val ≠ t.val)
    (hs : G.tail s.val = none) (ht : G.tail t.val = none)
    (he : G.tail e.val = G.head s.val)
    [Fintype {a : F // a ≠ s.val}] [Fintype (G.advanceGraph s.val e.val).AcyclicAssignments]
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW history)) ≠ 0)
    (hNewPos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW (history.step s e hs he))) ≠ 0)
    (x z : Site d) (hx : G.head s.val = some x) (hz : G.head t.val = some z)
    (remains : ∃ a, a ≠ e.val ∧ G.tail a = some x) (payoff : F → ℂ) :
    let old := fairHistoryComplexPayoff B flags known hW history p
    let updated := fairHistoryComplexPayoff B flags known hW (history.step s e hs he) p
    let e' : {a : F // a ≠ s.val} := ⟨e.val, fun h => e.property (h ▸ hs)⟩
    let t' : {a : F // a ≠ s.val} := ⟨t.val, Ne.symm hst⟩
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      updated t' (fun a => payoff a.val) - old t.val payoff =
        (-(r : ℂ)) * (updated e' (fun a => payoff a.val) - old s.val payoff) := by
  let J := G.advanceGraph s.val e.val
  let H := G.supportGraph
  let e' : {a : F // a ≠ s.val} := ⟨e.val, fun h => e.property (h ▸ hs)⟩
  let t' : {a : F // a ≠ s.val} := ⟨t.val, Ne.symm hst⟩
  let after := history.step s e hs he
  let old := fairHistoryComplexPayoff B flags known hW history p
  let updated := fairHistoryComplexPayoff B flags known hW after p
  let payR : {a : F // a ≠ s.val} → ℂ := fun a => payoff a.val
  have hQ : Nonempty J.AcyclicAssignments := by
    by_contra h
    let : IsEmpty J.AcyclicAssignments := not_nonempty_iff.mp h
    have hempty : (Finset.univ : Finset (J.AcyclicAssignments ×
        B.InactiveCompletions flags known)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun q _ => isEmptyElim q.1
    exact hNewPos (by simp only [hempty, Finset.map_empty, Finset.coe_empty, measure_empty])
  let Q := Classical.choice hQ
  let restore := (G.advanceAcyclicEquiv s e hs he).symm Q
  let P : G.AcyclicAssignments := ⟨restore.val,restore.property.2⟩
  have hp : P.val.pair s = e := restore.property.1
  let x₀ : G.OccupiedSite := ⟨x,occupied_of_head P.val s.val hx⟩
  let z₀ : G.OccupiedSite := ⟨z,occupied_of_head P.val t.val hz⟩
  have hx₀ : H.head s.val = some x₀ := (G.support_head_iff _ _).mpr hx
  have hz₀ : H.head t.val = some z₀ := (G.support_head_iff _ _).mpr hz
  have he₀ : H.tail e.val = some x₀ := (G.support_tail_iff _ _).mpr (he.trans hx)
  let s₀ : H.Arrival := ⟨s.val, hx₀.trans_ne (Option.some_ne_none _)⟩
  let t₀ : H.Arrival := ⟨t.val, hz₀.trans_ne (Option.some_ne_none _)⟩
  let e₀ : H.Departure := ⟨e.val, he₀.trans_ne (Option.some_ne_none _)⟩
  have hs₀ : H.tail s.val = none := by simpa [H, hs] using support_map_tail (G := G) s.val
  have ht₀ : H.tail t.val = none := by simpa [H, ht] using support_map_tail (G := G) t.val
  have hmatch : H.tail e₀.val = H.head s₀.val := he₀.trans hx₀.symm
  let P₀ := G.supportAcyclicEquiv P.val P
  have hp₀ : P₀.val.pair s₀ = e₀ := by
    have hn := congrFun (G.supportAcyclic_next P.val P) s.val
    change P₀.val.next H s.val = P.val.next G s.val at hn
    have oldNext : P.val.next G s.val = some e.val := by
      unfold ArrowGraph.DirectedAssignment.next
      split
      · rename_i h
        exact (s.property h).elim
      · exact congrArg (fun a : G.Departure => some a.val) hp
    have newNext : P₀.val.next H s.val = some (P₀.val.pair s₀).val := by
      unfold ArrowGraph.DirectedAssignment.next
      split
      · rename_i h
        exact (s₀.property h).elim
      · rfl
    rw [oldNext, newNext] at hn
    exact Subtype.ext (Option.some.inj hn)
  let R := H.advanceGraph s.val e.val
  let P₁ : R.AcyclicAssignments := H.advanceAcyclicEquiv s₀ e₀ hs₀ hmatch
    ⟨P₀.val,hp₀,P₀.property⟩
  let Q₀ := J.supportAcyclicEquiv Q.val Q
  let hf := advance_emptySites_eq s e hs x (he.trans hx) remains
  let f := occupiedEquivOfEq hf
  have hmaps := supportGraph_advance_map P s e hs he hp hf
  have occG (v : G.OccupiedSite) : ∃ a, H.tail a = some v :=
    ⟨(Classical.choice (G.support_has_exit v)).val, (Classical.choice (G.support_has_exit v)).property⟩
  have occJ (v : J.OccupiedSite) : ∃ a, J.supportGraph.tail a = some v :=
    ⟨(Classical.choice (J.support_has_exit v)).val, (Classical.choice (J.support_has_exit v)).property⟩
  have occR (v : G.OccupiedSite) : ∃ a, R.tail a = some v := by
    obtain ⟨a, ha⟩ := occJ (f v)
    rw [(hmaps a).1] at ha
    change (R.tail a).map f = (some v).map f at ha
    exact ⟨a, Option.map_injective f.injective ha⟩
  have hGreen (v : G.OccupiedSite) :
      labelledComplexGreenPayoff R payR v = labelledComplexGreenPayoff J.supportGraph payR (f v) := by
    apply Complex.ext
    · exact congrFun (labelledGreenPayoff_transport P₁ Q₀ occR occJ f
        (fun a => (hmaps a).1) (fun a => (hmaps a).2) (fun a => (payR a).re)) v
    · exact congrFun (labelledGreenPayoff_transport P₁ Q₀ occR occJ f
        (fun a => (hmaps a).1) (fun a => (hmaps a).2) (fun a => (payR a).im)) v
  have hrem : ∃ a, a ≠ e₀.val ∧ H.tail a = some x₀ := by
    obtain ⟨a, hne, ha⟩ := remains
    exact ⟨a, hne, (G.support_tail_iff a x₀).mpr ha⟩
  have hOldA := fairHistoryComplexPayoff_eq_green B flags known hW history p hpos s.val hs x₀ hx payoff
  have hOldB := fairHistoryComplexPayoff_eq_green B flags known hW history p hpos t.val ht z₀ hz payoff
  have hNewB : updated t' payR = labelledComplexGreenPayoff R payR z₀ := by
    rw [hGreen]
    exact fairHistoryComplexPayoff_eq_green B flags known hW after p hNewPos t'
      (by simp [ArrowGraph.advanceGraph, t', ht]) (f z₀) hz payR
  have hNewA : updated e' payR =
      (H.head e.val).elim (payoff e.val) (labelledComplexGreenPayoff R payR) := by
    cases h : H.head e.val with
    | none =>
      have hhead : G.head e.val = none := by simpa [H, h] using (support_map_head P.val e.val).symm
      exact fairHistoryComplexPayoff_eq_direct B flags known hW after p hNewPos e' hhead payR
    | some v =>
      have hhead : G.head e.val = some v.val := (G.support_head_iff e.val v).mp h
      change updated e' payR = labelledComplexGreenPayoff R payR v
      rw [hGreen]
      exact fairHistoryComplexPayoff_eq_green B flags known hW after p hNewPos e'
        (by simp [ArrowGraph.advanceGraph, e']) (f v) hhead payR
  change ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
    updated t' payR - old t.val payoff = (-(r : ℂ)) * (updated e' payR - old s.val payoff)
  change old s.val payoff = _ at hOldA
  change old t.val payoff = _ at hOldB
  rw [hOldA, hOldB, hNewA, hNewB]
  exact labelledComplexGreenPayoff_advance P₀ occG s₀ t₀ e₀ hst hs₀ ht₀ hmatch hp₀
    x₀ z₀ hx₀ hz₀ hrem payoff

omit [Fintype F] in
/-- Under a forced departure every old completion remains in the
conditioning event. For surviving arrows the event being predicted is
also identical after deletion. -/
theorem fairHistoryExitProbability_forced (p : ℝ)
    (s : G.Arrival) (e : G.Departure) (hs : G.tail s.val = none)
    (he : G.tail e.val = G.head s.val)
    [Fintype (G.advanceGraph s.val e.val).AcyclicAssignments]
    (unique : ∀ a, G.tail a = G.head s.val → a = e.val)
    (a b : {a : F // a ≠ s.val}) :
    fairHistoryExitProbability B flags known hW (history.step s e hs he) p a b =
      fairHistoryExitProbability B flags known hW history p a.val b.val := by
  let J := G.advanceGraph s.val e.val
  let I := B.InactiveCompletions flags known
  let after := history.step s e hs he
  let oldD := Finset.univ.filter (fun Q : G.AcyclicAssignments => EndsAt (Q.val.next G) a.val b.val)
  let newD := Finset.univ.filter (fun Q : J.AcyclicAssignments => EndsAt (Q.val.next J) a b)
  have hEvent :
      (newD ×ˢ (Finset.univ : Finset I)).map (fairHistoryProfile B flags known hW after) =
        (oldD ×ˢ (Finset.univ : Finset I)).map (fairHistoryProfile B flags known hW history) := by
    ext w
    constructor
    · intro hw
      obtain ⟨⟨Q,i⟩, hQi, rfl⟩ := Finset.mem_map.mp hw
      let restore := (G.advanceAcyclicEquiv s e hs he).symm Q
      let P : G.AcyclicAssignments := ⟨restore.val,restore.property.2⟩
      have eq : G.advanceAcyclicEquiv s e hs he ⟨P.val, restore.property.1, P.property⟩ = Q :=
        (G.advanceAcyclicEquiv s e hs he).apply_symm_apply Q
      have hQ := (Finset.mem_filter.mp (Finset.mem_product.mp hQi).1).2
      have hEnds := (RevealHistory.advance_endsAt_iff s e hs he P restore.property.1 a b).mp
        (by rw [eq]; exact hQ)
      exact Finset.mem_map.mpr ⟨(P,i), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEnds⟩, Finset.mem_univ _⟩, rfl⟩
    · intro hw
      obtain ⟨⟨P,i⟩, hPi, rfl⟩ := Finset.mem_map.mp hw
      have hp := RevealHistory.pair_eq_of_unique_departure s e unique P
      let Q := G.advanceAcyclicEquiv s e hs he ⟨P.val, hp, P.property⟩
      have hP := (Finset.mem_filter.mp (Finset.mem_product.mp hPi).1).2
      have hEnds := (RevealHistory.advance_endsAt_iff s e hs he P hp a b).mpr hP
      refine Finset.mem_map.mpr ⟨(Q,i), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEnds⟩, Finset.mem_univ _⟩, ?_⟩
      let replay := history.replays_restore P
      exact congrArg (fun R : (B.physicalCompression flags known hW).graph.AcyclicAssignments =>
        B.compressedFairProfile flags known hW (R,i))
        (RevealHistory.restore_eq_of_replays (.step history (history.restore P) P s e hs he replay hp))
  unfold fairHistoryExitProbability
  dsimp only
  rw [fairHistoryProfile_forced B flags known hW history s e hs he unique]
  change ((fairProfileLaw region cuts p)[↑((newD ×ˢ Finset.univ).map
    (fairHistoryProfile B flags known hW after)) | ↑(Finset.univ.map
    (fairHistoryProfile B flags known hW history))]).toReal = _
  rw [hEvent]

/-- A forced departure leaves the conditional terminal mean of the
unqueried second source unchanged. -/
theorem fairHistoryComplexPayoff_forced (p : ℝ)
    (s : G.Arrival) (e : G.Departure) (hs : G.tail s.val = none)
    (he : G.tail e.val = G.head s.val)
    [Fintype {a : F // a ≠ s.val}] [Fintype (G.advanceGraph s.val e.val).AcyclicAssignments]
    (unique : ∀ a, G.tail a = G.head s.val → a = e.val)
    (t : {a : F // a ≠ s.val}) (payoff : F → ℂ) :
    fairHistoryComplexPayoff B flags known hW (history.step s e hs he) p t (fun a => payoff a.val) =
      fairHistoryComplexPayoff B flags known hW history p t.val payoff := by
  unfold fairHistoryComplexPayoff
  let term (a : F) := (fairHistoryExitProbability B flags known hW history p t.val a : ℂ) * payoff a
  calc
    _ = ∑ a : {a : F // a ≠ s.val}, term a.val := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [fairHistoryExitProbability_forced B flags known hW history p s e hs he unique t a]
    _ = ∑ a, term a := by
      rw [← Finset.sum_subtype (Finset.univ.erase s.val) (by simp) term,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ s.val)]
      have hD : Finset.univ.filter
          (fun Q : G.AcyclicAssignments => EndsAt (Q.val.next G) t.val s.val) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro Q hQ
        have h := (Finset.mem_filter.mp hQ).2
        have nextNone {a b : F} (h : EndsAt (Q.val.next G) a b) : Q.val.next G b = none := by
          induction h with
          | terminal h => exact h
          | step _ _ ih => exact ih
        have hend := nextNone h
        simp [ArrowGraph.DirectedAssignment.next, s.property] at hend
      have hz : fairHistoryExitProbability B flags known hW history p t.val s.val = 0 := by
        unfold fairHistoryExitProbability
        rw [hD]
        simp
      rw [show term s.val = 0 by simp [term, hz], add_zero]

/-- The local two-source crossover bound for every actual physical
departure query. This covers forced departures and a direct second
source, including histories with different occupied vertex sets. -/
theorem fairHistoryComplexPayoff_increment
    (p : ℝ) (s : G.Arrival) (e : G.Departure) (t : F) (hst : t ≠ s.val)
    (hs : G.tail s.val = none) (ht : G.tail t = none)
    (he : G.tail e.val = G.head s.val)
    [Fintype {a : F // a ≠ s.val}] [Fintype (G.advanceGraph s.val e.val).AcyclicAssignments]
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW history)) ≠ 0)
    (hNewPos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW (history.step s e hs he))) ≠ 0)
    (payoff : F → ℂ) :
    let old := fairHistoryComplexPayoff B flags known hW history p
    let updated := fairHistoryComplexPayoff B flags known hW (history.step s e hs he) p
    let e' : {a : F // a ≠ s.val} := ⟨e.val, fun h => e.property (h ▸ hs)⟩
    let t' : {a : F // a ≠ s.val} := ⟨t, hst⟩
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      updated t' (fun a => payoff a.val) - old t payoff =
        (-(r : ℂ)) * (updated e' (fun a => payoff a.val) - old s.val payoff) := by
  dsimp only
  cases hz : G.head t with
  | none =>
    refine ⟨0, by simp, ?_⟩
    have hOld := fairHistoryComplexPayoff_eq_direct B flags known hW history p hpos t hz payoff
    have hNew := fairHistoryComplexPayoff_eq_direct B flags known hW
      (history.step s e hs he) p hNewPos ⟨t,hst⟩ hz (fun a => payoff a.val)
    rw [hOld, hNew]
    simp
  | some z =>
    cases hx : G.head s.val with
    | none => exact (s.property hx).elim
    | some x =>
      by_cases remains : ∃ a, a ≠ e.val ∧ G.tail a = some x
      · exact fairHistoryComplexPayoff_nonforced B flags known hW history p s
          ⟨t,hz.trans_ne (Option.some_ne_none _)⟩ e (Ne.symm hst) hs ht he
          hpos hNewPos x z hx hz remains payoff
      · have unique (a : F) (ha : G.tail a = G.head s.val) : a = e.val := by
          by_contra hne
          exact remains ⟨a,hne,ha.trans hx⟩
        refine ⟨0, by simp, ?_⟩
        rw [fairHistoryComplexPayoff_forced B flags known hW history p s e hs he unique ⟨t,hst⟩ payoff]
        simp

end Physical

end LorentzMirror.Homogenization
