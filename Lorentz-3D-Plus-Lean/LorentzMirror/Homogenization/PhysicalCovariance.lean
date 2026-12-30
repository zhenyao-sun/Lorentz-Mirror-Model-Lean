import LorentzMirror.Homogenization.RoutePosterior

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))


/-- Terminal payoff as a function on the initial frozen decorated
assignment. The matching of an inactive port has no effect on it. -/
noncomputable def terminalPayoff (payoff : (B.physicalCompression flags known hW).Label → ℂ) (s : (B.physicalCompression flags known hW).Label) (P : ((B.physicalCompression flags known hW).graph).AcyclicAssignments) : ℂ :=
  payoff (((B.physicalCompression flags known hW).graph).terminalOf P.val P.property s)

/-- Uniform conditional mean in the finite chronological observation. -/
noncomputable def traceConditionalMean (payoff : (B.physicalCompression flags known hW).Label → ℂ) (s a : (B.physicalCompression flags known hW).Label)
    (n : ℕ) (P : ((B.physicalCompression flags known hW).graph).AcyclicAssignments) : ℂ :=
  let observe (A : ((B.physicalCompression flags known hW).graph).AcyclicAssignments) := traceHistory (A.val.next ((B.physicalCompression flags known hW).graph)) s n
  posteriorMean (fun _ => 1) observe (terminalPayoff B flags known hW payoff a) (observe P)

variable (p : ℝ) (initial : fairProfileLaw region cuts p
  (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
variable (s t : (B.physicalCompression flags known hW).Label) (hs : ((B.physicalCompression flags known hW).graph).tail s = none) (ht : ((B.physicalCompression flags known hW).graph).tail t = none) (hst : s ≠ t)
variable (payoff : (B.physicalCompression flags known hW).Label → ℂ) (P : ((B.physicalCompression flags known hW).graph).AcyclicAssignments)

include p initial ht hst in
private theorem finiteTraceConditionalMean_paused
    {F : Type} [DecidableEq F] {G : ArrowGraph (Site d) F}
    (r : RevealHistory ((B.physicalCompression flags known hW).graph) G) (Q : G.AcyclicAssignments) (a : F)
    (hQ : r.Replays P Q) (hCurrent : r.firstCurrent s = some a) (hFinish : G.head a = none)
    (n : ℕ) (hn : r.queryCount ≤ n) :
    let X := traceConditionalMean B flags known hW payoff s s
    let Y := traceConditionalMean B flags known hW payoff s t
    X (n + 1) P = X n P ∧ Y (n + 1) P = Y n P := by
  let : Finite F := Finite.of_injective r.labelEmbedding r.labelEmbedding.injective
  let : Fintype F := Fintype.ofFinite F
  let : Finite G.AcyclicAssignments := Finite.of_injective r.restore r.restore.injective
  let : Fintype G.AcyclicAssignments := Fintype.ofFinite _
  have hpos := fairHistoryProfile_ne_zero_of_completion B flags known hW r p initial Q
  obtain ⟨b,hb,_⟩ := r.other_source_survives P s t hst ht (by simp [hCurrent]) ⟨Q,hQ⟩
  have hBegin := fairHistoryComplexPayoff_eq_uniformStoppedPosterior B flags known hW r
    P s a b hCurrent hFinish ⟨Q,hQ⟩ hn p hpos payoff
  have hEnd := fairHistoryComplexPayoff_eq_uniformStoppedPosterior B flags known hW r
    P s a b hCurrent hFinish ⟨Q,hQ⟩ (Nat.le_succ_of_le hn) p hpos payoff
  dsimp only at hBegin hEnd ⊢
  rw [hb] at hBegin hEnd
  exact ⟨hEnd.1.symm.trans hBegin.1, hEnd.2.symm.trans hBegin.2⟩

include p initial hs ht hst in
/-- At every chronological time, including after the first route stops,
the two posterior increments have the exact antiparallel relation. -/
theorem finiteTraceConditionalMean_increment (n : ℕ) :
    let X := traceConditionalMean B flags known hW payoff s s
    let Y := traceConditionalMean B flags known hW payoff s t
    ∃ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 ∧
      Y (n + 1) P - Y n P = (-(c : ℂ)) * (X (n + 1) P - X n P) := by
  by_cases hAlive : traceLabel (P.val.next ((B.physicalCompression flags known hW).graph)) s n = none
  · obtain ⟨F,inst,G,r,Q,a,hQ,hn,hCurrent,_,hFinish⟩ :=
      RevealHistory.exists_stopped_replay_of_traceLabel P s hs n hAlive
    have hz := finiteTraceConditionalMean_paused B flags known hW p initial s t ht hst payoff P
      r Q a hQ hCurrent hFinish n hn
    dsimp only at hz ⊢
    exact ⟨0, by simp, by simp [hz.1, hz.2]⟩
  · obtain ⟨F,inst,G,r,Q,a,hQ,hn,hCurrent,hSource⟩ :=
      RevealHistory.exists_replay_of_traceLabel P s hs n hAlive
    by_cases hFinish : G.head a = none
    · have hz := finiteTraceConditionalMean_paused B flags known hW p initial s t ht hst payoff P
        r Q a hQ hCurrent hFinish n hn.le
      dsimp only at hz ⊢
      exact ⟨0, by simp, by simp [hz.1, hz.2]⟩
    let : DecidableEq F := inst
    let : Finite F := Finite.of_injective r.labelEmbedding r.labelEmbedding.injective
    let : Fintype F := Fintype.ofFinite F
    let : Finite G.AcyclicAssignments := Finite.of_injective r.restore r.restore.injective
    let : Fintype G.AcyclicAssignments := Fintype.ofFinite _
    let a₀ : G.Arrival := ⟨a,hFinish⟩
    let e := Q.val.pair a₀
    let he := Q.val.atVertex a₀
    let J := G.advanceGraph a e.val
    let after := r.step a₀ e hSource he
    let Q' : J.AcyclicAssignments := G.advanceAcyclicEquiv a₀ e hSource he ⟨Q.val,rfl,Q.property⟩
    have hReplay' : after.Replays P Q' := .step r P Q a₀ e hSource he hQ rfl
    let e' : {c : F // c ≠ a} := ⟨e.val, fun h => e.property (h ▸ hSource)⟩
    have hCurrent' : after.firstCurrent s = some e' := by
      change (if r.firstCurrent s = some a then some e' else none) = some e'
      simp [hCurrent]
    let : Finite J.AcyclicAssignments := Finite.of_injective after.restore after.restore.injective
    let : Fintype J.AcyclicAssignments := Fintype.ofFinite _
    obtain ⟨b,hb,hbSource⟩ := r.other_source_survives P s t hst ht (by simp [hCurrent]) ⟨Q,hQ⟩
    have hSecond : b ≠ a := by
      intro h
      have hTrace := hQ.traceLabel_along hCurrent 0
      change some (r.labelEmbedding a) = traceLabel (P.val.next ((B.physicalCompression flags known hW).graph)) s (r.queryCount + 0) at hTrace
      rw [← h, hb] at hTrace
      exact RevealHistory.traceLabel_ne_other_source P s t hst ht _ hTrace.symm
    let b' : {c : F // c ≠ a} := ⟨b,hSecond⟩
    have hpos := fairHistoryProfile_ne_zero_of_completion B flags known hW r p initial Q
    have hpos' := fairHistoryProfile_ne_zero_of_completion B flags known hW after p initial Q'
    have hBefore := fairHistoryComplexPayoff_eq_uniformTracePosterior B flags known hW r
      P s a b hCurrent ⟨Q,hQ⟩ p hpos payoff
    have hAfter := fairHistoryComplexPayoff_eq_uniformTracePosterior B flags known hW after
      P s e' b' hCurrent' ⟨Q',hReplay'⟩ p hpos' payoff
    have hInc := fairHistoryComplexPayoff_increment B flags known hW r p a₀ e b
      hSecond hSource hbSource he hpos hpos' (payoff ∘ r.labelEmbedding)
    have hCount : after.queryCount = n + 1 := congrArg (· + 1) hn
    have hb' : after.labelEmbedding b' = t := hb
    dsimp only at hInc ⊢
    change ∃ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 ∧
      fairHistoryComplexPayoff B flags known hW after p b' (payoff ∘ after.labelEmbedding) -
        fairHistoryComplexPayoff B flags known hW r p b (payoff ∘ r.labelEmbedding) =
      (-(c : ℂ)) *
        (fairHistoryComplexPayoff B flags known hW after p e' (payoff ∘ after.labelEmbedding) -
          fairHistoryComplexPayoff B flags known hW r p a (payoff ∘ r.labelEmbedding)) at hInc
    dsimp only at hBefore hAfter
    rw [hBefore.1, hBefore.2, hAfter.1, hAfter.2, hb, hb', hn, hCount] at hInc
    exact hInc

include p initial hs in
/-- At a horizon after the end marker, the first posterior mean is
its realized terminal payoff. -/
theorem finiteTraceConditionalMean_eq_terminal (N : ℕ)
    (stop : traceLabel (P.val.next ((B.physicalCompression flags known hW).graph)) s N = none) :
    traceConditionalMean B flags known hW payoff s s N P =
      terminalPayoff B flags known hW payoff s P := by
  obtain ⟨F,inst,G,r,Q,a,hQ,hn,hCurrent,_,hFinish⟩ :=
    RevealHistory.exists_stopped_replay_of_traceLabel P s hs N stop
  let : DecidableEq F := inst
  let : Finite F := Finite.of_injective r.labelEmbedding r.labelEmbedding.injective
  let : Fintype F := Fintype.ofFinite F
  let : Finite G.AcyclicAssignments := Finite.of_injective r.restore r.restore.injective
  let : Fintype G.AcyclicAssignments := Fintype.ofFinite _
  have hpos := fairHistoryProfile_ne_zero_of_completion B flags known hW r p initial Q
  have hUniform := (fairHistoryComplexPayoff_eq_uniformStoppedPosterior B flags known hW r
    P s a a hCurrent hFinish ⟨Q,hQ⟩ hn p hpos payoff).1
  have hPayoff := fairHistoryComplexPayoff_eq_direct B flags known hW r p hpos a hFinish
    (payoff ∘ r.labelEmbedding)
  have ha : EndsAt (Q.val.next G) a a :=
    .terminal (by simp [ArrowGraph.DirectedAssignment.next, hFinish])
  have hEnd := (hQ.endsAt_first hCurrent ha).unique (((B.physicalCompression flags known hW).graph).terminalOf_spec P.val P.property s)
  exact hUniform.symm.trans (hPayoff.trans (congrArg payoff hEnd))

include p initial hs ht hst in
/-- Finite physical two-source payoff inequality in the initial positive
fair exposure. Sums use unit weights, so division by the number of initial
assignments gives the conditional expectation form. The observation is the
complete first path, padded to a common finite horizon. -/
theorem finitePhysical_two_source_telescope
    (N : ℕ) (stop : ∀ P : ((B.physicalCompression flags known hW).graph).AcyclicAssignments, traceLabel (P.val.next ((B.physicalCompression flags known hW).graph)) s N = none) :
    let A := terminalPayoff B flags known hW payoff s
    let D := terminalPayoff B flags known hW payoff t
    let observe (n : ℕ) (P : ((B.physicalCompression flags known hW).graph).AcyclicAssignments) := traceHistory (P.val.next ((B.physicalCompression flags known hW).graph)) s n
    let u := posteriorMean (fun _ => 1) (observe 0) A ⟨[],rfl⟩
    let v := posteriorMean (fun _ => 1) (observe 0) D ⟨[],rfl⟩
    let Y := traceConditionalMean B flags known hW payoff s t N
    finitePair (fun _ => 1) (Y - fun _ => v) (Y - fun _ => v) +
      finitePair (fun _ => 1) D A ≤ (Fintype.card ((B.physicalCompression flags known hW).graph).AcyclicAssignments : ℝ) * payoffPair v u := by
  let A := terminalPayoff B flags known hW payoff s
  let D := terminalPayoff B flags known hW payoff t
  let observe (n : ℕ) (P : ((B.physicalCompression flags known hW).graph).AcyclicAssignments) := traceHistory (P.val.next ((B.physicalCompression flags known hW).graph)) s n
  let H n := List.Vector (Option (B.physicalCompression flags known hW).Label) n
  let : Fintype (B.physicalCompression flags known hW).Label := Fintype.ofFinite (B.physicalCompression flags known hW).Label
  let : ∀ n, Fintype (H n) := fun n => inferInstanceAs (Fintype (List.Vector (Option (B.physicalCompression flags known hW).Label) n))
  have hforget (n : ℕ) : observe n = forgetTraceHistory (Nat.le_succ n) ∘ observe (n + 1) := by
    funext P
    exact (forgetTraceHistory_traceHistory (P.val.next ((B.physicalCompression flags known hW).graph)) s (Nat.le_succ n)).symm
  have step (n : ℕ) (P : ((B.physicalCompression flags known hW).graph).AcyclicAssignments) :=
    finiteTraceConditionalMean_increment B flags known hW p initial s t hs ht hst payoff P n
  let coeff n P := Classical.choose (step n P)
  have h := finitePair_two_source_means (fun _ : ((B.physicalCompression flags known hW).graph).AcyclicAssignments => 1)
    (fun _ => zero_le_one) A D N H observe
    (fun n => forgetTraceHistory (Nat.le_succ n)) hforget ⟨[],rfl⟩ rfl coeff
    (fun n _ P => (Classical.choose_spec (step n P)).1)
    (fun n _ P => (Classical.choose_spec (step n P)).2)
  have hEnd : posteriorMean (fun _ => 1) (observe N) A ∘ observe N = A := by
    funext P
    exact finiteTraceConditionalMean_eq_terminal B flags known hW p initial s hs payoff P N (stop P)
  dsimp only at h
  rw [hEnd] at h
  let u := posteriorMean (fun _ => 1) (observe 0) A ⟨[],rfl⟩
  let v := posteriorMean (fun _ => 1) (observe 0) D ⟨[],rfl⟩
  let Y := posteriorMean (fun _ => 1) (observe N) D ∘ observe N
  change finitePair (fun _ => 1) (Y - fun _ => v) (Y - fun _ => v) +
    finitePair (fun _ => 1) D A ≤
      (Fintype.card (B.physicalCompression flags known hW).graph.AcyclicAssignments : ℝ) * payoffPair v u
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] using h

include p initial hs ht hst in
/-- Finite physical conditional discrepancy against any test depending
on the revealed first route. This is the form used for the
infinite-volume cylinder passage. -/
theorem finitePhysical_two_source_variational
    (N : ℕ) (stop : ∀ P : (B.physicalCompression flags known hW).graph.AcyclicAssignments,
      traceLabel (P.val.next (B.physicalCompression flags known hW).graph) s N = none)
    (test : List.Vector (Option (B.physicalCompression flags known hW).Label) N → ℂ) :
    let A := terminalPayoff B flags known hW payoff s
    let D := terminalPayoff B flags known hW payoff t
    let observe n (P : (B.physicalCompression flags known hW).graph.AcyclicAssignments) :=
      traceHistory (P.val.next (B.physicalCompression flags known hW).graph) s n
    let u := posteriorMean (fun _ => 1) (observe 0) A ⟨[],rfl⟩
    let v := posteriorMean (fun _ => 1) (observe 0) D ⟨[],rfl⟩
    let g := test ∘ observe N
    2 * finitePair (fun _ => 1) (D - fun _ => v) g - finitePair (fun _ => 1) g g +
      finitePair (fun _ => 1) D A ≤
        (Fintype.card (B.physicalCompression flags known hW).graph.AcyclicAssignments : ℝ) * payoffPair v u := by
  let A := terminalPayoff B flags known hW payoff s
  let D := terminalPayoff B flags known hW payoff t
  let observe n (P : (B.physicalCompression flags known hW).graph.AcyclicAssignments) :=
    traceHistory (P.val.next (B.physicalCompression flags known hW).graph) s n
  let u := posteriorMean (fun _ => 1) (observe 0) A ⟨[],rfl⟩
  let v := posteriorMean (fun _ => 1) (observe 0) D ⟨[],rfl⟩
  let Y := traceConditionalMean B flags known hW payoff s t N
  let g := test ∘ observe N
  let : Fintype (B.physicalCompression flags known hW).Label := Fintype.ofFinite _
  have hcenter := posteriorMean_centered (fun _ => 1) (fun _ => zero_le_one) (observe N) D
  have hc : HasZeroFiberMean (fun _ => 1) (observe N)
      ((D - fun _ => v) - (Y - fun _ => v)) := by
    have he : (D - fun _ => v) - (Y - fun _ => v) = D - Y := by abel
    rw [he]
    exact hcenter
  have hVar := finitePair_variational_le (fun _ => 1) (fun _ => zero_le_one)
    (observe N) (D - fun _ => v) (Y - fun _ => v) hc test
  have hTel := finitePhysical_two_source_telescope B flags known hW p initial s t hs ht hst payoff N stop
  change 2 * finitePair (fun _ => 1) (D - fun _ => v) g - finitePair (fun _ => 1) g g +
    finitePair (fun _ => 1) D A ≤
      (Fintype.card (B.physicalCompression flags known hW).graph.AcyclicAssignments : ℝ) * payoffPair v u
  exact (add_le_add hVar le_rfl).trans hTel

end LorentzMirror.Homogenization
