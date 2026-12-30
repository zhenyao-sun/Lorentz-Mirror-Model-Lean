import LorentzMirror.Escape.Retention.PathMass
import LorentzMirror.Homogenization.RouteReveals
import LorentzMirror.Homogenization.ResidualSupport
import LorentzMirror.Homogenization.FinitePosterior

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

/-- Conditional expectation with equal mass on a finite sample can be
computed on any explicit bijective representation of the history fiber. -/
theorem posteriorMean_uniform_of_equiv {Ω H Q : Type*} [Fintype Ω] [Fintype Q]
    (history : Ω → H) (h : H) (payoff : Ω → ℂ)
    (e : Q ≃ {ω : Ω // history ω = h}) :
    posteriorMean (fun _ : Ω => 1) history payoff h =
      (∑ q, payoff (e q).val) / (Fintype.card Q : ℂ) := by
  classical
  let fiber := Finset.univ.filter (fun ω => history ω = h)
  have hs : (∑ ω ∈ fiber, payoff ω) = ∑ q, payoff (e q).val := by
    rw [Finset.sum_subtype (p := fun ω => history ω = h) fiber (fun ω => by simp [fiber]) payoff]
    exact (Equiv.sum_comp e fun ω => payoff ω.val).symm
  have hc : fiber.card = Fintype.card Q := by
    rw [show fiber.card = Fintype.card {ω // history ω = h} by
      simp [fiber, Fintype.card_subtype]]
    exact (Fintype.card_congr e).symm
  unfold posteriorMean
  dsimp only
  simp only [Complex.ofReal_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (∑ ω ∈ fiber, payoff ω) / ((fiber.card : ℝ) : ℂ) = _
  rw [hs, hc, Complex.ofReal_natCast]

section Physical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))
  {F : Type} [DecidableEq F] {G : ArrowGraph (Site d) F}
  (r : RevealHistory (B.physicalCompression flags known hW).graph G)
  [Fintype F] [Fintype G.AcyclicAssignments]

/-- A realizable physical history has positive mass inside a positive
initial decorated exposure. All such samples share the observed flags. -/
theorem fairHistoryProfile_ne_zero_of_completion (p : ℝ)
    (initial : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (Q : G.AcyclicAssignments) :
    fairProfileLaw region cuts p (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0 := by
  let root := Finset.univ.map (B.compressedFairProfile flags known hW)
  let branch := Finset.univ.map (fairHistoryProfile B flags known hW r)
  have hRoot : root.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun he => initial (by change fairProfileLaw region cuts p root = 0; simp [he]))
  obtain ⟨w, hw⟩ := hRoot
  obtain ⟨⟨_,i⟩, _, _⟩ := Finset.mem_map.mp hw
  have hBranch : branch.Nonempty :=
    ⟨fairHistoryProfile B flags known hW r (Q,i), Finset.mem_map.mpr
      ⟨(Q,i),Finset.mem_univ _,rfl⟩⟩
  have hsub : branch ⊆ root := by
    intro a ha
    obtain ⟨⟨P,k⟩, _, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_map.mpr ⟨(r.restore P,k), Finset.mem_univ _, rfl⟩
  have he := fairProfileLaw_cond_of_flags region cuts p root branch hsub
    (fun a ha => ((B.mem_compressedFairProfile_iff flags known hW a).mp ha).1.1) initial
  intro hzero
  rw [cond_apply (show MeasurableSet (root : Set (FairProfile region cuts)) from trivial),
    Set.inter_eq_right.mpr (Finset.coe_subset.mpr hsub), hzero, mul_zero] at he
  have hc : (branch.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hBranch).ne'
  rw [div_eq_mul_inv] at he
  exact (mul_ne_zero hc (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))) he.symm

/-- The physical exit mean equals the ordinary average of the terminal
payoff on the residual acyclic assignments. -/
theorem fairHistoryComplexPayoff_eq_assignmentMean (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0)
    (a : F) (payoff : F → ℂ) :
    fairHistoryComplexPayoff B flags known hW r p a payoff =
      (∑ Q : G.AcyclicAssignments, payoff (G.terminalOf Q.val Q.property a)) /
        (Fintype.card G.AcyclicAssignments : ℂ) := by
  let endOf (Q : G.AcyclicAssignments) := G.terminalOf Q.val Q.property a
  have hEnd (Q : G.AcyclicAssignments) (b : F) :
      EndsAt (Q.val.next G) a b ↔ endOf Q = b :=
    ⟨fun h => (G.terminalOf_spec Q.val Q.property a).unique h,
      fun he => he ▸ G.terminalOf_spec Q.val Q.property a⟩
  have hProb (b : F) :
      fairHistoryExitProbability B flags known hW r p a b =
        ((Finset.univ.filter (fun Q : G.AcyclicAssignments => endOf Q = b)).card : ℝ) /
          (Fintype.card G.AcyclicAssignments : ℝ) := by
    unfold fairHistoryExitProbability
    dsimp only
    rw [fairHistoryProfile_cond B flags known hW r p _ hpos,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    simp only [hEnd]
  unfold fairHistoryComplexPayoff
  simp only [hProb, Complex.ofReal_div, Complex.ofReal_natCast,
    div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ endOf]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ Q ∈ Finset.univ.filter (fun Q : G.AcyclicAssignments => endOf Q = b), payoff b := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun Q hQ => congrArg payoff (Finset.mem_filter.mp hQ).2.symm

variable [Fintype (B.physicalCompression flags known hW).graph.AcyclicAssignments]

/-- Convert the exact physical posterior into the finite weighted
posterior used in the covariance theorem. The restoration equivalence
specifies the observed history fiber and the route proof identifies its
terminal payoff. -/
theorem fairHistoryComplexPayoff_eq_uniformPosterior
    {H : Type*} (observe : (B.physicalCompression flags known hW).graph.AcyclicAssignments → H)
    (h : H) (equiv : G.AcyclicAssignments ≃ {P // observe P = h})
    (restore : ∀ Q, (equiv Q).val = r.restore Q)
    (p : ℝ) (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0)
    (a : F) (original : (B.physicalCompression flags known hW).Label)
    (payoff : (B.physicalCompression flags known hW).Label → ℂ)
    (route : ∀ Q : G.AcyclicAssignments,
      EndsAt ((r.restore Q).val.next (B.physicalCompression flags known hW).graph)
        original (r.labelEmbedding (G.terminalOf Q.val Q.property a))) :
    fairHistoryComplexPayoff B flags known hW r p a (payoff ∘ r.labelEmbedding) =
      posteriorMean (fun _ => 1) observe (fun P => payoff
        ((B.physicalCompression flags known hW).graph.terminalOf P.val P.property original)) h := by
  rw [fairHistoryComplexPayoff_eq_assignmentMean B flags known hW r p hpos,
    posteriorMean_uniform_of_equiv observe h _ equiv]
  congr 1
  apply Finset.sum_congr rfl
  intro Q _
  change payoff (r.labelEmbedding (G.terminalOf Q.val Q.property a)) =
    payoff ((B.physicalCompression flags known hW).graph.terminalOf
      (equiv Q).val.val (equiv Q).val.property original)
  rw [restore Q]
  exact congrArg payoff ((route Q).unique ((B.physicalCompression flags known hW).graph.terminalOf_spec
    (r.restore Q).val (r.restore Q).property original))

/-- Both active first-route posterior means are the uniform conditional
expectations on the chronological finite history. -/
theorem fairHistoryComplexPayoff_eq_uniformTracePosterior
    (A : (B.physicalCompression flags known hW).graph.AcyclicAssignments)
    (source : (B.physicalCompression flags known hW).Label) (a b : F)
    (path : r.firstCurrent source = some a) (hA : ∃ Q, r.Replays A Q)
    (p : ℝ) (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0)
    (payoff : (B.physicalCompression flags known hW).Label → ℂ) :
    let G₀ := (B.physicalCompression flags known hW).graph
    let obs (P : G₀.AcyclicAssignments) := traceHistory (P.val.next G₀) source r.queryCount
    let value (c : (B.physicalCompression flags known hW).Label) (P : G₀.AcyclicAssignments) :=
      payoff (G₀.terminalOf P.val P.property c)
    fairHistoryComplexPayoff B flags known hW r p a (payoff ∘ r.labelEmbedding) =
        posteriorMean (fun _ => 1) obs (value source) (obs A) ∧
      fairHistoryComplexPayoff B flags known hW r p b (payoff ∘ r.labelEmbedding) =
        posteriorMean (fun _ => 1) obs (value (r.labelEmbedding b)) (obs A) := by
  let e := r.replayTraceEquiv A source (by simp [path]) hA
  constructor
  · exact fairHistoryComplexPayoff_eq_uniformPosterior B flags known hW r _ _ e (fun _ => rfl)
      p hpos a source payoff (fun Q =>
        (r.replays_restore Q).endsAt_first path (G.terminalOf_spec Q.val Q.property a))
  · exact fairHistoryComplexPayoff_eq_uniformPosterior B flags known hW r _ _ e (fun _ => rfl)
      p hpos b (r.labelEmbedding b) payoff (fun Q =>
        ((r.replays_restore Q).endsAt_iff b _).mp (G.terminalOf_spec Q.val Q.property b))

/-- Both stopped first-route posterior means are the uniform conditional
expectations on every padded chronological history. -/
theorem fairHistoryComplexPayoff_eq_uniformStoppedPosterior
    (A : (B.physicalCompression flags known hW).graph.AcyclicAssignments)
    (source : (B.physicalCompression flags known hW).Label) (a b : F)
    (path : r.firstCurrent source = some a) (finish : G.head a = none)
    (hA : ∃ Q, r.Replays A Q) {m : ℕ} (hle : r.queryCount ≤ m)
    (p : ℝ) (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0)
    (payoff : (B.physicalCompression flags known hW).Label → ℂ) :
    let G₀ := (B.physicalCompression flags known hW).graph
    let obs (P : G₀.AcyclicAssignments) := traceHistory (P.val.next G₀) source m
    let value (c : (B.physicalCompression flags known hW).Label) (P : G₀.AcyclicAssignments) :=
      payoff (G₀.terminalOf P.val P.property c)
    fairHistoryComplexPayoff B flags known hW r p a (payoff ∘ r.labelEmbedding) =
        posteriorMean (fun _ => 1) obs (value source) (obs A) ∧
      fairHistoryComplexPayoff B flags known hW r p b (payoff ∘ r.labelEmbedding) =
        posteriorMean (fun _ => 1) obs (value (r.labelEmbedding b)) (obs A) := by
  let e := r.replayStoppedTraceEquiv A source a path finish hA hle
  constructor
  · exact fairHistoryComplexPayoff_eq_uniformPosterior B flags known hW r _ _ e (fun _ => rfl)
      p hpos a source payoff (fun Q =>
        (r.replays_restore Q).endsAt_first path (G.terminalOf_spec Q.val Q.property a))
  · exact fairHistoryComplexPayoff_eq_uniformPosterior B flags known hW r _ _ e (fun _ => rfl)
      p hpos b (r.labelEmbedding b) payoff (fun Q =>
        ((r.replays_restore Q).endsAt_iff b _).mp (G.terminalOf_spec Q.val Q.property b))

end Physical

end LorentzMirror.Homogenization
