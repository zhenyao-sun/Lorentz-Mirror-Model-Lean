import LorentzMirror.Moments.PhysicalRetainedExit
import LorentzMirror.Moments.CompletedLabelPayoff
import LorentzMirror.Moments.RetainedFibrePayoff

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror Homogenization Retention Filter MeasureTheory DirectedNetwork Classical
open scoped Classical BigOperators Topology

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "C" => V.exposureCompression ω s core flags hblank
local notation "J" => V.exposureJumpLabelEquiv ω s core flags hblank hcore
local notation "G" => V.directed ω core (V.orientationFromSigns ω core s)

noncomputable section


local notation "O" => V.exposureBoxOrientation ω s
local notation "K" => V.exposureKnown ω core
local notation "W" => V.exposure_feasible ω s core flags hblank


local notation "D" => BoxOrientation.physicalCompression (O) flags (K) (W)

def retainedTerminalCost (coord : V.Interior ω core ⊕ V.Terminal → ℝ) (r : ℝ)
    (a : (O).Entry) (b : BoxTerminal V.sites V.cuts) : ℝ :=
  |coord (.inr (V.retentionTerminalEquiv.symm b)) -
    coord (.inr (V.retentionTerminalEquiv.symm ((O).entryTerminal a)))|^r

local notation "cost" => retainedTerminalCost V ω s core

private def reportLabelPayoff (coord : V.Interior ω core ⊕ V.Terminal → ℝ) (r : ℝ)
    (a : (O).Entry) (b : (O).OutTerminal) : ℝ :=
  (D).graph.supportGraph.connectionValue
    ((O).compressedSource flags K W a).val ((O).compressedSink flags K W b.val b.property).val *
      cost coord r a ((O).exitTerminal b.val b.property)

local notation "fairPayoff" => reportLabelPayoff V ω s core flags hblank

private theorem connectionValue_classical {I E : Type*} [Fintype I] [Fintype E]
    [dI : DecidableEq I] [dE : DecidableEq E] (A : ArrowGraph I E) (a b : E) :
    A.connectionValue a b =
      @ArrowGraph.connectionValue I E _ _ (Classical.decEq I) (Classical.decEq E) A a b := by
  rw [Subsingleton.elim dI (Classical.decEq I), Subsingleton.elim dE (Classical.decEq E)]

private def physicalLabelPayoff (coord : V.Interior ω core ⊕ V.Terminal → ℝ) (r : ℝ)
    (e : (G).sourceArrows) (t : (G).SinkArrow) : ℝ :=
  @ArrowGraph.connectionValue _ _ _ _ (Classical.decEq _) (Classical.decEq _) (G).arrowGraph e.val t.val *
    |coord (.inr ((G).sinkTerminal t)) - coord ((G).tail e.val)|^r

local notation "walkPayoff" => physicalLabelPayoff V ω s core

include hcore in
private theorem reportLabelPayoff_sum_eq (coord : V.Interior ω core ⊕ V.Terminal → ℝ) (r : ℝ) :
    (∑ a : (O).Entry, ∑ b : (O).OutTerminal, fairPayoff coord r a b) =
      ∑ e : (G).sourceArrows, ∑ t : (G).SinkArrow, walkPayoff coord r e t := by
  let es := V.retainedSourceEquiv ω s core flags hblank hcore
  let et := V.retainedSinkEquiv ω s core flags hblank hcore
  calc
    _ = ∑ a : (O).Entry, ∑ t : (G).SinkArrow, walkPayoff coord r (es a) t := ?_
    _ = _ := es.sum_comp (fun e => ∑ t, walkPayoff coord r e t)
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∑ b : (O).OutTerminal, walkPayoff coord r (es a) (et b) := ?_
    _ = _ := et.sum_comp (walkPayoff coord r (es a))
  apply Finset.sum_congr rfl
  intro b _
  have ha := V.labelledPhysicalSource_tail ω s core flags hblank hcore a
  have hb := V.labelledPhysicalSink_head ω s core flags hblank hcore b
  have ht : (G).sinkTerminal (et b) = (V.retentionTerminalEquiv).symm
      ((O).exitTerminal b.val b.property) :=
    Sum.inr.inj (((G).head_sinkTerminal (et b)).symm.trans hb)
  have ha' : (G).tail (es a).val = _ := ha
  have hc : (D).graph.supportGraph.connectionValue
      ((O).compressedSource flags K W a).val ((O).compressedSink flags K W b.val b.property).val =
        (G).arrowGraph.connectionValue (es a).val (et b).val :=
    V.retainedConnectionValue_is_physical ω s core flags hblank hcore
      ((O).compressedSource flags K W a) ((O).compressedSink flags K W b.val b.property) _ _ ha hb
  unfold reportLabelPayoff physicalLabelPayoff retainedTerminalCost
  rw [hc,connectionValue_classical (G).arrowGraph,ha',ht]

private def retainedReportPosterior (p : ℝ) : Measure (FairProfile V.sites V.cuts) :=
  ProbabilityTheory.cond (fairProfileLaw V.sites V.cuts p) ((O).endpointFibre flags K W)

local notation "posterior" => retainedReportPosterior V ω s core flags hblank

private theorem fairFibre_integral_eq_reportLabelPayoff (p r : ℝ)
    (coord : V.Interior ω core ⊕ V.Terminal → ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p ((O).endpointFibre flags K W) ≠ 0) :
    (∫ u : FairProfile V.sites V.cuts, ∑ a : (O).Entry,
      (O).sourceTerminalPayoff (cost coord r a) a u ∂ (posterior p)) =
      ∑ a : (O).Entry, ∑ b : (O).OutTerminal, fairPayoff coord r a b := by
  letI : IsFiniteMeasure (posterior p) := by
    unfold retainedReportPosterior
    infer_instance
  have hi (a : (O).Entry) : Integrable ((O).sourceTerminalPayoff (cost coord r a) a) (posterior p) :=
    (SimpleFunc.ofFinite ((O).sourceTerminalPayoff (cost coord r a) a)).integrable_of_isFiniteMeasure
  rw [integral_finsetSum Finset.univ (fun a _ => hi a)]
  apply Finset.sum_congr rfl
  intro a _
  exact (O).fairFibre_sourceTerminalPayoff flags K W p (cost coord r a) a hpos

private theorem physicalCompletedWalk_tendsto (coord : V.Interior ω core ⊕ V.Terminal → ℝ) (r : ℝ) :
    Tendsto (fun n => ∑ q : (G).CompleteSourceTape n,
      (G).sourceTapeWeight q.val * (G).completedEndpointPower r coord q.val) atTop
      (𝓝 (∑ e : (G).sourceArrows, ∑ t : (G).SinkArrow, walkPayoff coord r e t)) := by
  have hground := V.reachesGround ω core (V.orientationFromSigns ω core s)
  have hbal := V.orientationFromSigns_balanced ω core s
  have hun : ∀ t e f, (G).head e = .inr t → (G).head f = .inr t → e = f := by
    intro t e f he hf
    exact Subtype.ext (((V.head_terminal_iff ω core _ t e).mp he).trans
      ((V.head_terminal_iff ω core _ t f).mp hf).symm)
  exact (G).completedEndpointPower_tendsto_labelled hground hbal hun coord r

private theorem tendsto_retarget {α : Type*} {f : α → ℝ} {l : Filter α} {a b : ℝ}
    (h : a = b) (hf : Tendsto f l (𝓝 b)) : Tendsto f l (𝓝 a) := h.symm ▸ hf

include hcore in
/-- A retained fair fibre's full scalar endpoint payoff is the limit of
the completed physical walk sums. Both sums include direct terminal jumps. -/
theorem retainedFairPayoff_is_completedWalk_limit (p r : ℝ)
    (coord : V.Interior ω core ⊕ V.Terminal → ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p ((O).endpointFibre flags K W) ≠ 0) :
    Tendsto (fun n => ∑ q : (G).CompleteSourceTape n,
      (G).sourceTapeWeight q.val * (G).completedEndpointPower r coord q.val) atTop
      (𝓝 (∫ u, ∑ a : (O).Entry, (O).sourceTerminalPayoff (cost coord r a) a u ∂ (posterior p))) := by
  have he := (fairFibre_integral_eq_reportLabelPayoff V ω s core flags hblank p r coord hpos).trans
    (reportLabelPayoff_sum_eq V ω s core flags hblank hcore coord r)
  exact tendsto_retarget he (physicalCompletedWalk_tendsto V ω s core coord r)

end
end LorentzMirror.Moments.CutVolume
