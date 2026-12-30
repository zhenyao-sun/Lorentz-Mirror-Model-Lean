import LorentzMirror.Homogenization.RevealHistory
import LorentzMirror.Homogenization.ReverseExit
import LorentzMirror.Moments.CountingMatrix

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Matrix ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {V E : Type*}
variable (G : ArrowGraph V E)

/-- Retain distinct labelled entrance and exit terminals for the harmonic
representation of an arrow graph. A directly matched source and sink
remain distinct endpoints of their one arrow. -/
def labelledNetwork : DirectedNetwork V (E × Bool) E where
  tail a := (G.tail a).elim (.inr (a, false)) Sum.inl
  head a := (G.head a).elim (.inr (a, true)) Sum.inl

variable {G}

theorem labelledNetwork_tail_inl (a : E) (x : V) :
    (labelledNetwork G).tail a = .inl x ↔ G.tail a = some x := by
  cases h : G.tail a <;> simp [labelledNetwork, h]

theorem labelledNetwork_head_inl (a : E) (x : V) :
    (labelledNetwork G).head a = .inl x ↔ G.head a = some x := by
  cases h : G.head a <;> simp [labelledNetwork, h]

theorem labelledNetwork_tail_inr (a b : E) :
    (labelledNetwork G).tail a = .inr (b, false) ↔ a = b ∧ G.tail a = none := by
  cases h : G.tail a <;> simp [labelledNetwork, h]

theorem labelledNetwork_head_inr (a b : E) :
    (labelledNetwork G).head a = .inr (b, true) ↔ a = b ∧ G.head a = none := by
  cases h : G.head a <;> simp [labelledNetwork, h]

/-- An assignment balances arrivals and departures at each labelled
interior site. -/
theorem labelledNetwork_balanced [Fintype E] (P : G.DirectedAssignment) :
    (labelledNetwork G).Balanced := by
  classical
  intro x
  let I := {a : E // G.head a = some x}
  let O := {a : E // G.tail a = some x}
  let arrival (a : I) : G.Arrival := ⟨a.val, a.property.trans_ne (Option.some_ne_none _)⟩
  let departure (a : O) : G.Departure := ⟨a.val, a.property.trans_ne (Option.some_ne_none _)⟩
  let localEquiv : I ≃ O :=
    { toFun := fun a => ⟨(P.pair (arrival a)).val, (P.atVertex _).trans a.property⟩
      invFun := fun a => ⟨(P.pair.symm (departure a)).val, by
        rw [← P.atVertex (P.pair.symm (departure a)), P.pair.apply_symm_apply]
        exact a.property⟩
      left_inv := fun a => Subtype.ext (congrArg (fun a : G.Arrival => a.val) (P.pair.symm_apply_apply (arrival a)))
      right_inv := fun a => Subtype.ext (congrArg (fun a : G.Departure => a.val) (P.pair.apply_symm_apply (departure a))) }
  unfold DirectedNetwork.outDegree DirectedNetwork.inDegree
    DirectedNetwork.outFlux DirectedNetwork.inFlux
  simp only [labelledNetwork_tail_inl, labelledNetwork_head_inl, ← Finset.sum_filter]
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact congrArg (fun n : ℕ => (n : ℝ) * 1) (Fintype.card_congr localEquiv).symm

private theorem labelledNetwork_connected_of_endsAt (P : G.DirectedAssignment) {a b : E}
    (h : EndsAt (P.next G) a b) :
    Relation.ReflTransGen (labelledNetwork G).Adj
      ((labelledNetwork G).tail a) (.inr (b, true)) := by
  induction h with
  | @terminal a h =>
    have hhead : G.head a = none := by
      by_contra hn
      simp [ArrowGraph.DirectedAssignment.next, hn] at h
    exact .single ⟨a, Or.inl ⟨rfl, (labelledNetwork_head_inr a a).mpr ⟨rfl,hhead⟩⟩⟩
  | @step a z b h _ ih =>
    have hhead : G.head a ≠ none := by
      intro hn
      simp [ArrowGraph.DirectedAssignment.next, hn] at h
    have hp : (P.pair ⟨a,hhead⟩).val = z := by
      simpa [ArrowGraph.DirectedAssignment.next, hhead] using h
    have htail : G.tail z = G.head a := hp ▸ P.atVertex ⟨a,hhead⟩
    have hsame : (labelledNetwork G).head a = (labelledNetwork G).tail z := by
      cases h : G.head a with
      | none => exact (hhead h).elim
      | some x =>
        exact ((labelledNetwork_head_inl a x).mpr h).trans
          ((labelledNetwork_tail_inl z x).mpr (htail.trans h)).symm
    exact ih.head ⟨a, Or.inl ⟨rfl, hsame⟩⟩

/-- Acyclicity gives an actual grounded path from every occupied vertex. -/
theorem labelledNetwork_reachesGround (P : G.AcyclicAssignments)
    (occupied : ∀ x, ∃ a, G.tail a = some x) : (labelledNetwork G).ReachesGround := by
  intro x
  obtain ⟨a, ha⟩ := occupied x
  obtain ⟨b, hb⟩ := EndsAt.exists_of_reachesSink (P.property a)
  exact ⟨(b, true), (labelledNetwork_tail_inl a x).mpr ha ▸
    labelledNetwork_connected_of_endsAt P.val hb⟩

/-- The harmonic network has the same outgoing matrix as the exact
labelled terminal count. -/
theorem labelledNetwork_countingLaplacian [Fintype V] [Fintype E] : by
    classical
    exact (labelledNetwork G).countingLaplacian =
      (exitLaplacian (fun x (a : G.ExitArrow x) => G.head a.val)).map (Int.castRingHom ℝ) := by
  classical
  let edgeEquiv (x : V) : G.ExitArrow x ≃ (labelledNetwork G).InteriorExit x :=
    Equiv.subtypeEquivRight fun a => (labelledNetwork_tail_inl a x).symm
  have hTarget (x : V) (a : G.ExitArrow x) :
      (labelledNetwork G).exitTarget x (edgeEquiv x a) = G.head a.val := by
    change DirectedNetwork.interiorOption ((labelledNetwork G).head a.val) = _
    cases h : G.head a.val <;> simp [labelledNetwork, DirectedNetwork.interiorOption, h]
  unfold DirectedNetwork.countingLaplacian
  change (exitLaplacian (labelledNetwork G).exitTarget).map (Int.castRingHom ℝ) = _
  rw [← exitLaplacian_reindex edgeEquiv (labelledNetwork G).exitTarget]
  simp only [hTarget]

/-- Read a sink payoff from its physical arrow label. Values at the
entrance terminals play no part in the outgoing equation. -/
def labelledBoundary (payoff : E → ℝ) (t : E × Bool) : ℝ :=
  if t.2 then payoff t.1 else 0

/-- The Green prediction is the sum over one incoming arrow per occupied
sink terminal. A direct arrow contributes only at its own source. -/
noncomputable def labelledGreenPayoff [Fintype V] [Fintype E]
    (payoff : E → ℝ) (x : V) : ℝ :=
  ∑ a, match G.tail a, G.head a with
    | some y, none => ((labelledNetwork G).countingLaplacian⁻¹) x y * payoff a
    | _, _ => 0

/-- The terminal Green prediction solves the actual labelled harmonic
equation with the same endpoint payoff. -/
theorem labelledGreenPayoff_harmonic [Fintype V] [Fintype E]
    (P : G.AcyclicAssignments) (occupied : ∀ x, ∃ a, G.tail a = some x)
    (payoff : E → ℝ) :
    (labelledNetwork G).Harmonic
      (DirectedNetwork.potential (labelledGreenPayoff (G := G) payoff) (labelledBoundary payoff)) := by
  classical
  let N := labelledNetwork G
  have hb := labelledNetwork_balanced P.val
  have hg := labelledNetwork_reachesGround P occupied
  have hu := isUnit_iff_ne_zero.mpr (N.countingLaplacian_det_ne_zero hg hb)
  rw [N.harmonic_iff_dirichlet (N.reachesSink_of_balanced hb hg),
    ← N.countingLaplacian_mulVec]
  have hsum : N.countingLaplacian⁻¹ *ᵥ N.forcing (labelledBoundary payoff) =
      labelledGreenPayoff (G := G) payoff := by
    funext x
    simp only [Matrix.mulVec, dotProduct, DirectedNetwork.forcing, DirectedNetwork.outFlux,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold labelledGreenPayoff
    refine Finset.sum_congr rfl fun a _ => ?_
    cases htail : G.tail a with
    | none =>
      simp [N, labelledNetwork, htail]
    | some y =>
      cases hhead : G.head a with
      | none =>
        rw [Finset.sum_eq_single y]
        · simp [N, labelledNetwork, htail, hhead, DirectedNetwork.potential, labelledBoundary]
        · intro z _ hne
          simp [N, labelledNetwork, htail, Ne.symm hne]
        · simp
      | some z =>
        simp [N, labelledNetwork, htail, hhead, DirectedNetwork.potential]
  rw [← hsum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- Outgoing equation on the actual labels, with payoff data only at
heads. Terms with no interior tail vanish. -/
noncomputable def arrowOutgoing [Fintype E] (G : ArrowGraph V E)
    (u : V → ℝ) (payoff : E → ℝ) (x : V) : ℝ :=
  ∑ a, if G.tail a = some x then u x - (G.head a).elim (payoff a) u else 0

theorem arrowOutgoing_eq_dirichlet_sub [Fintype E] (u : V → ℝ) (payoff : E → ℝ) (x : V) :
    arrowOutgoing G u payoff x =
      (labelledNetwork G).dirichlet u x -
        (labelledNetwork G).forcing (labelledBoundary payoff) x := by
  classical
  unfold arrowOutgoing DirectedNetwork.dirichlet DirectedNetwork.forcing DirectedNetwork.outFlux
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases ht : G.tail a with
  | none => simp [labelledNetwork, ht]
  | some y =>
    by_cases h : y = x
    · subst y
      cases hh : G.head a <;>
        simp [labelledNetwork, ht, hh, DirectedNetwork.gradient, DirectedNetwork.potential,
          labelledBoundary, DirectedNetwork.zeroExtend]
    · simp [labelledNetwork, ht, h]

/-- In the actual residual graph, the old source had no outgoing summand,
and advancing the new source removes precisely the revealed exit term. -/
theorem arrowOutgoing_advance [DecidableEq E] [Fintype E] [DecidableEq V]
    (s : G.Arrival) (e : G.Departure) (hs : G.tail s.val = none)
    [Fintype {a : E // a ≠ s.val}]
    (u : V → ℝ) (payoff : E → ℝ) (x : V) :
    arrowOutgoing (G.advanceGraph s.val e.val) u (fun a => payoff a.val) x =
      arrowOutgoing G u payoff x -
        (if G.tail e.val = some x then u x - (G.head e.val).elim (payoff e.val) u else 0) := by
  classical
  let term (a : E) : ℝ := if G.tail a = some x then
    u x - (G.head a).elim (payoff a) u else 0
  let residualTerm (a : E) : ℝ := if a = e.val then 0 else term a
  have hne : s.val ≠ e.val := fun he => e.property (he ▸ hs)
  have hzero : residualTerm s.val = 0 := by simp [residualTerm, term, hne, hs]
  have hsum : (∑ a : {a : E // a ≠ s.val}, residualTerm a.val) = ∑ a, residualTerm a := by
    rw [← Finset.sum_subtype (Finset.univ.erase s.val) (by simp) residualTerm]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s.val), hzero, add_zero]
  calc
    _ = ∑ a : {a : E // a ≠ s.val}, residualTerm a.val := by
      unfold arrowOutgoing
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases he : a.val = e.val <;> simp [ArrowGraph.advanceGraph, residualTerm, term, he]
    _ = ∑ a, residualTerm a := hsum
    _ = (∑ a, term a) - term e.val := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e.val),
        ← Finset.sum_erase_add Finset.univ term (Finset.mem_univ e.val)]
      have h : (∑ a ∈ Finset.univ.erase e.val, residualTerm a) =
          ∑ a ∈ Finset.univ.erase e.val, term a :=
        Finset.sum_congr rfl fun a ha => by simp [residualTerm, (Finset.mem_erase.mp ha).1]
      simp [h, residualTerm]
    _ = _ := by
      unfold arrowOutgoing term
      congr 1
      exact Finset.sum_congr rfl fun a _ => by by_cases h : G.tail a = some x <;> simp [h]

/-- The actual deletion gives a point source at the revealed tail.
The terminal values are unchanged, including when the revealed exit is
itself a terminal arrow. -/
theorem labelledNetwork_dirichlet_advance [DecidableEq V] [DecidableEq E] [Fintype E]
    (s : G.Arrival) (e : G.Departure) (hs : G.tail s.val = none)
    [Fintype {a : E // a ≠ s.val}] (x : V) (he : G.tail e.val = some x)
    (old updated : V → ℝ) (payoff : E → ℝ)
    (hOld : ∀ i, arrowOutgoing G old payoff i = 0)
    (hNew : ∀ i, arrowOutgoing (G.advanceGraph s.val e.val) updated
      (fun a => payoff a.val) i = 0) :
    (labelledNetwork G).dirichlet (updated - old) =
      fun i => if i = x then updated x - (G.head e.val).elim (payoff e.val) updated else 0 := by
  let N := labelledNetwork G
  funext i
  have hRemove := arrowOutgoing_advance s e hs updated payoff i
  rw [hNew i, arrowOutgoing_eq_dirichlet_sub] at hRemove
  have hOldEq := hOld i
  rw [arrowOutgoing_eq_dirichlet_sub] at hOldEq
  have hsub : N.dirichlet (updated - old) i = N.dirichlet updated i - N.dirichlet old i := by
    rw [← N.dirichletLinear_apply, map_sub]
    simp only [Pi.sub_apply, N.dirichletLinear_apply]
  rw [hsub]
  by_cases hi : i = x
  · subst i
    simp only [he] at hRemove ⊢
    linarith
  · have hx : x ≠ i := Ne.symm hi
    simp only [ite_eq_right hi, he, Option.some.injEq, ite_eq_right hx] at hRemove ⊢
    linarith

/-- The two distinct labelled sources supply the exit-probability bound
used in the one-query harmonic increment formula. -/
theorem labelledNetwork_entrance_increments [DecidableEq V] [Fintype V] [Fintype E]
    (P : G.AcyclicAssignments) (occupied : ∀ x, ∃ a, G.tail a = some x)
    (a b : E) (hne : a ≠ b) (x z : V)
    (ha : G.tail a = none) (hb : G.tail b = none)
    (hx : G.head a = some x) (hz : G.head b = some z)
    (old updated : V → ℂ) (newFirst : ℂ)
    (hRe : (labelledNetwork G).dirichlet (fun i => (updated i - old i).re) =
      fun i => if i = x then (updated x - newFirst).re else 0)
    (hIm : (labelledNetwork G).dirichlet (fun i => (updated i - old i).im) =
      fun i => if i = x then (updated x - newFirst).im else 0) :
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      updated z - old z = (-(r : ℂ)) * (newFirst - old x) := by
  refine entrance_increments_of_residual_rhs (labelledNetwork G)
    (labelledNetwork_reachesGround P occupied) (labelledNetwork_balanced P.val)
    a b (a, false) (b, false) (fun he => hne (congrArg Prod.fst he)) x z
    ((labelledNetwork_tail_inr a a).mpr ⟨rfl, ha⟩)
    ((labelledNetwork_tail_inr b b).mpr ⟨rfl, hb⟩)
    ((labelledNetwork_head_inl a x).mpr hx) ((labelledNetwork_head_inl b z).mpr hz)
    (fun c hc => ((labelledNetwork_tail_inr c a).mp hc).1)
    (fun c hc => ((labelledNetwork_tail_inr c b).mp hc).1) old updated newFirst ?_ ?_
  · funext i
    by_cases hi : i = x <;> simpa [hi] using congrFun hRe i
  · funext i
    by_cases hi : i = x <;> simpa [hi] using congrFun hIm i

private theorem arrowOutgoing_green_eq_zero [Fintype V] [Fintype E]
    (P : G.AcyclicAssignments) (occupied : ∀ x, ∃ a, G.tail a = some x)
    (payoff : E → ℝ) (x : V) : arrowOutgoing G (labelledGreenPayoff (G := G) payoff) payoff x = 0 := by
  let N := labelledNetwork G
  have hb := labelledNetwork_balanced P.val
  have hg := labelledNetwork_reachesGround P occupied
  have hh := labelledGreenPayoff_harmonic P occupied payoff
  have h := (N.harmonic_iff_dirichlet (N.reachesSink_of_balanced hb hg) _ _).mp hh
  rw [arrowOutgoing_eq_dirichlet_sub, h, sub_self]

/-- Complex-valued Green payoff, computed at the physical interior
vertices, with a real outgoing Laplacian on both coordinates. -/
noncomputable def labelledComplexGreenPayoff [Fintype V] [Fintype E]
    (G : ArrowGraph V E) (payoff : E → ℂ) (x : V) : ℂ :=
  ⟨labelledGreenPayoff (G := G) (fun a => (payoff a).re) x,
    labelledGreenPayoff (G := G) (fun a => (payoff a).im) x⟩

/-- The harmonic means on the actual one-query residual graph satisfy
the antiparallel two-source increment relation when the tail survives.
The continuation value of the first source is read from the head of the
revealed arrow, so exits reached by the revealed arrow are covered. -/
theorem labelledComplexGreenPayoff_advance [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] (P : G.AcyclicAssignments)
    (occupied : ∀ x, ∃ a, G.tail a = some x)
    (s t : G.Arrival) (e : G.Departure) (hne : s.val ≠ t.val)
    (hs : G.tail s.val = none) (ht : G.tail t.val = none)
    (he : G.tail e.val = G.head s.val) (hp : P.val.pair s = e)
    [Fintype {a : E // a ≠ s.val}]
    (x z : V) (hx : G.head s.val = some x) (hz : G.head t.val = some z)
    (remains : ∃ a : E, a ≠ e.val ∧ G.tail a = some x) (payoff : E → ℂ) :
    let J := G.advanceGraph s.val e.val
    let old := labelledComplexGreenPayoff G payoff
    let updated := labelledComplexGreenPayoff J (fun a => payoff a.val)
    let newFirst := (G.head e.val).elim (payoff e.val) updated
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      updated z - old z = (-(r : ℂ)) * (newFirst - old x) := by
  let J := G.advanceGraph s.val e.val
  let old := labelledComplexGreenPayoff G payoff
  let updated := labelledComplexGreenPayoff J (fun a => payoff a.val)
  let newFirst := (G.head e.val).elim (payoff e.val) updated
  let Q : J.AcyclicAssignments := G.advanceAcyclicEquiv s e hs he ⟨P.val, hp, P.property⟩
  have htail : G.tail e.val = some x := he.trans hx
  have hOcc : ∀ y, ∃ a, J.tail a = some y := by
    intro y
    apply not_forall_not.mp
    change y ∉ J.emptySites
    apply (RevealHistory.advance_occupied_iff s e hs y).mpr
    by_cases hy : y = x
    · subst y
      exact remains
    · obtain ⟨a, ha⟩ := occupied y
      exact ⟨a, fun h => hy (Option.some.inj (ha.symm.trans ((congrArg G.tail h).trans htail))), ha⟩
  change ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
    updated z - old z = (-(r : ℂ)) * (newFirst - old x)
  refine labelledNetwork_entrance_increments P occupied s.val t.val hne x z
    hs ht hx hz old updated newFirst ?_ ?_
  · have hh := labelledNetwork_dirichlet_advance s e hs x htail
      (labelledGreenPayoff (G := G) (fun a => (payoff a).re))
      (labelledGreenPayoff (G := J) (fun a => (payoff a.val).re)) (fun a => (payoff a).re)
      (arrowOutgoing_green_eq_zero P occupied _) (arrowOutgoing_green_eq_zero Q hOcc _)
    have hFirst : newFirst.re = (G.head e.val).elim (payoff e.val).re (fun i => (updated i).re) := by
      cases h : G.head e.val <;> simp [newFirst, h]
    simp only [Complex.sub_re, hFirst]
    exact hh
  · have hh := labelledNetwork_dirichlet_advance s e hs x htail
      (labelledGreenPayoff (G := G) (fun a => (payoff a).im))
      (labelledGreenPayoff (G := J) (fun a => (payoff a.val).im)) (fun a => (payoff a).im)
      (arrowOutgoing_green_eq_zero P occupied _) (arrowOutgoing_green_eq_zero Q hOcc _)
    have hFirst : newFirst.im = (G.head e.val).elim (payoff e.val).im (fun i => (updated i).im) := by
      cases h : G.head e.val <;> simp [newFirst, h]
    simp only [Complex.sub_im, hFirst]
    exact hh

section Physical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))
  {F : Type} [DecidableEq F] {J : ArrowGraph (Site d) F}
  (r : RevealHistory (B.physicalCompression flags known hW).graph J)
  [Fintype F] [Fintype J.AcyclicAssignments]

/-- The conditional exit probability of the replayed path on the original
decorated physical sample space. -/
noncomputable def fairHistoryExitProbability (p : ℝ) (a b : F) : ℝ :=
  let D := Finset.univ.filter (fun P : J.AcyclicAssignments => EndsAt (P.val.next J) a b)
  ((fairProfileLaw region cuts p)[
    (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
      (fairHistoryProfile B flags known hW r)) : Set (FairProfile region cuts)) |
    (↑(Finset.univ.map (fairHistoryProfile B flags known hW r)) :
      Set (FairProfile region cuts))]).toReal

omit [Fintype F] in
private theorem fairHistoryExitProbability_zero (p : ℝ) (a b : F)
    (h : ∀ P : J.AcyclicAssignments, ¬ EndsAt (P.val.next J) a b) :
    fairHistoryExitProbability B flags known hW r p a b = 0 := by
  have hD : Finset.univ.filter (fun P : J.AcyclicAssignments => EndsAt (P.val.next J) a b) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun P hP => h P (Finset.mem_filter.mp hP).2
  simp [fairHistoryExitProbability, hD]

omit [DecidableEq F] [Fintype F] [Fintype J.AcyclicAssignments] in
private theorem endsAt_head_none {a b : F} (P : J.DirectedAssignment)
    (h : EndsAt (P.next J) a b) : J.head b = none := by
  induction h with
  | terminal h => by_contra hn; simp [ArrowGraph.DirectedAssignment.next, hn] at h
  | step _ _ ih => exact ih

omit [DecidableEq F] [Fintype F] [Fintype J.AcyclicAssignments] in
private theorem endsAt_eq_of_terminal_source {a b : F} (P : J.DirectedAssignment)
    (hb : J.tail b = none) (h : EndsAt (P.next J) a b) : a = b := by
  induction h with
  | terminal _ => rfl
  | @step a z b h _ ih =>
    have hn : J.head a ≠ none := by
      intro hhead
      simp [ArrowGraph.DirectedAssignment.next, hhead] at h
    have hh : (P.pair ⟨a, hn⟩).val = z := by
      simpa [ArrowGraph.DirectedAssignment.next, hn] using h
    have hbad := (P.pair ⟨a, hn⟩).property
    rw [hh, ih hb] at hbad
    exact (hbad hb).elim

/-- The expected residual terminal payoff on the actual physical
history is exactly the labelled Green payoff at its occupied entrance. -/
theorem fairHistoryPayoff_eq_green (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0)
    (a : F) (ha : J.tail a = none) (x : J.OccupiedSite)
    (hx : J.head a = some x.val) (payoff : F → ℝ) :
    (∑ b, fairHistoryExitProbability B flags known hW r p a b * payoff b) =
      labelledGreenPayoff (G := J.supportGraph) payoff x := by
  have hnon : Nonempty J.AcyclicAssignments := by
    by_contra h
    let : IsEmpty J.AcyclicAssignments := not_nonempty_iff.mp h
    have hempty : (Finset.univ : Finset (J.AcyclicAssignments ×
        B.InactiveCompletions flags known)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun z _ => isEmptyElim z.1
    exact hpos (by simp only [hempty, Finset.map_empty, Finset.coe_empty, measure_empty])
  let P := Classical.choice hnon
  unfold labelledGreenPayoff
  refine Finset.sum_congr rfl fun b _ => ?_
  cases hb : J.supportGraph.head b with
  | some y =>
    have hy : J.head b = some y.val := (J.support_head_iff b y).mp hb
    rw [fairHistoryExitProbability_zero B flags known hW r p a b (fun Q h =>
      (Option.some_ne_none _ (hy.symm.trans (endsAt_head_none Q.val h))).elim), zero_mul]
    cases J.supportGraph.tail b <;> rfl
  | none =>
    have hHead : J.head b = none := by
      by_contra hn
      cases h : J.head b with
      | none => exact hn h
      | some v =>
        have hOcc : v ∉ J.emptySites := fun hv => hv _ ((P.val.atVertex
          ⟨b, fun he => Option.some_ne_none _ (h.symm.trans he)⟩).trans h)
        have hs := (J.support_head_iff b ⟨v,hOcc⟩).mpr h
        rw [hb] at hs
        contradiction
    cases ht : J.supportGraph.tail b with
    | some y =>
      have hy : J.tail b = some y.val := (J.support_tail_iff b y).mp ht
      have hExit := fairHistoryExit_toReal B flags known hW r p hpos a b ha hHead x y hx hy
      change fairHistoryExitProbability B flags known hW r p a b = _ at hExit
      rw [hExit, labelledNetwork_countingLaplacian]
      dsimp only
      congr! 9
    | none =>
      have hTail : J.tail b = none := by
        by_contra hn
        cases h : J.tail b with
        | none => exact hn h
        | some v =>
          have hs := (J.support_tail_iff b ⟨v, fun hv => hv b h⟩).mpr h
          rw [ht] at hs
          contradiction
      have hp := fairHistoryExitProbability_zero B flags known hW r p a b
        (fun Q h => Option.some_ne_none _ (hx.symm.trans ((endsAt_eq_of_terminal_source
          Q.val hTail h) ▸ hHead)))
      rw [hp, zero_mul]

/-- A path with no remaining interior arrow has deterministic terminal
payoff on the current physical reveal history. -/
theorem fairHistoryPayoff_eq_direct (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0)
    (a : F) (ha : J.head a = none) (payoff : F → ℝ) :
    (∑ b, fairHistoryExitProbability B flags known hW r p a b * payoff b) = payoff a := by
  classical
  have complete (Q : J.AcyclicAssignments) : EndsAt (Q.val.next J) a a :=
    .terminal (by simp [ArrowGraph.DirectedAssignment.next, ha])
  rw [Finset.sum_eq_single a]
  · have hD : Finset.univ.filter (fun Q : J.AcyclicAssignments => EndsAt (Q.val.next J) a a) =
          Finset.univ := Finset.filter_eq_self.mpr fun Q _ => complete Q
    have he : fairHistoryExitProbability B flags known hW r p a a = 1 := by
      unfold fairHistoryExitProbability
      simp only [hD]
      rw [fairHistoryProfile_cond B flags known hW r p Finset.univ hpos, Finset.card_univ]
      have hcard : (Fintype.card J.AcyclicAssignments : ℝ≥0∞) ≠ 0 := by
        intro hz
        have hEmpty : IsEmpty J.AcyclicAssignments := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hz)
        have hempty : (Finset.univ : Finset (J.AcyclicAssignments ×
            B.InactiveCompletions flags known)) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun z _ => hEmpty.false z.1
        exact hpos (by simp only [hempty, Finset.map_empty, Finset.coe_empty, measure_empty])
      rw [ENNReal.div_self hcard (ENNReal.natCast_ne_top _), ENNReal.toReal_one]
    rw [he, one_mul]
  · intro b _ hne
    rw [fairHistoryExitProbability_zero B flags known hW r p a b
      (fun Q h => hne (h.unique (complete Q))), zero_mul]
  · simp

/-- The actual conditional complex terminal mean, expressed in the
replayed arrows still present in the finite physical sample. -/
noncomputable def fairHistoryComplexPayoff (p : ℝ) (a : F) (payoff : F → ℂ) : ℂ :=
  ∑ b, (fairHistoryExitProbability B flags known hW r p a b : ℂ) * payoff b

theorem fairHistoryComplexPayoff_eq_green (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0)
    (a : F) (ha : J.tail a = none) (x : J.OccupiedSite)
    (hx : J.head a = some x.val) (payoff : F → ℂ) :
    fairHistoryComplexPayoff B flags known hW r p a payoff =
      labelledComplexGreenPayoff J.supportGraph payoff x := by
  apply Complex.ext
  · simpa [fairHistoryComplexPayoff, Complex.re_sum, Complex.mul_re, labelledComplexGreenPayoff]
      using fairHistoryPayoff_eq_green B flags known hW r p hpos a ha x hx
        (fun b => (payoff b).re)
  · simpa [fairHistoryComplexPayoff, Complex.im_sum, Complex.mul_im, labelledComplexGreenPayoff]
      using fairHistoryPayoff_eq_green B flags known hW r p hpos a ha x hx
        (fun b => (payoff b).im)

theorem fairHistoryComplexPayoff_eq_direct (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0)
    (a : F) (ha : J.head a = none) (payoff : F → ℂ) :
    fairHistoryComplexPayoff B flags known hW r p a payoff = payoff a := by
  apply Complex.ext
  · simpa [fairHistoryComplexPayoff, Complex.re_sum, Complex.mul_re] using
      fairHistoryPayoff_eq_direct B flags known hW r p hpos a ha (fun b => (payoff b).re)
  · simpa [fairHistoryComplexPayoff, Complex.im_sum, Complex.mul_im] using
      fairHistoryPayoff_eq_direct B flags known hW r p hpos a ha (fun b => (payoff b).im)

end Physical

end LorentzMirror.Homogenization
