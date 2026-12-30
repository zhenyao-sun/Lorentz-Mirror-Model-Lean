import LorentzMirror.Moments.CompletedExitPayoff
import LorentzMirror.Moments.FiniteExitLaw
import LorentzMirror.Escape.Retention.TerminalConnection

namespace LorentzMirror.Moments.DirectedNetwork

open Retention Filter
open scoped Classical BigOperators Topology Matrix

variable {I T E : Type*} [Fintype I] [Fintype T] [Fintype E]
    (G : DirectedNetwork I T E)

noncomputable section

/-- A terminal with no arriving interior arrow has zero exit probability
for a walk started at an interior vertex. A direct arrow's payoff is
handled at its forced source jump. -/
theorem exitPrefix_sinkPayoff_zero_of_no_interior (hs : G.ReachesSink) (t : T)
    (ht : ∀ e x, G.tail e = .inl x → G.head e ≠ .inr t) :
    ∀ n x, G.exitPrefix (sinkPayoff t) n x = 0 := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    unfold exitPrefix outAverage outFlux
    have hz (e : E) : (if G.tail e = .inl x then
        potential (G.exitPrefix (sinkPayoff t) n) (sinkPayoff t) (G.head e)
        else 0) = 0 := by
      by_cases h : G.tail e = .inl x
      · cases hh : G.head e with
        | inl y => simp [h,hh,potential,ih]
        | inr y =>
          have hn : y ≠ t := fun he => ht e x h (he ▸ hh)
          simp [h,hh,potential,sinkPayoff,hn]
      · simp [h]
    simp [hz]

/-- The count for any labelled source–sink pair is the outgoing walk
projection, including the direct case. -/
theorem completedSource_exitPrefix_tendsto_connectionValue
    (hg : G.ReachesGround) (hb : G.Balanced)
    (hu : ∀ t e f, G.head e = .inr t → G.head f = .inr t → e = f)
    {s t : E} {a b : T} (hs : G.tail s = .inr a) (ht : G.head t = .inr b) :
    Tendsto (fun n => (G.head s).elim (G.exitPrefix (sinkPayoff b) n) (sinkPayoff b)) atTop
      (𝓝 (G.arrowGraph.connectionValue s t)) := by
  cases hS : G.head s with
  | inr z =>
    by_cases he : z = b
    · have hst := hu b s t (he ▸ hS) ht
      simpa [hS, sinkPayoff, he, ArrowGraph.connectionValue,hst] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · have hst : s ≠ t := by intro h; rw [h, ht] at hS; exact he (Sum.inr.inj hS.symm)
      simpa [hS,sinkPayoff,he,ArrowGraph.connectionValue,hst,arrowGraph,interiorOption] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | inl x =>
    have hst : s ≠ t := by intro h; rw [h,ht] at hS; cases hS
    cases hT : G.tail t with
    | inr y =>
      have hzero := G.exitPrefix_sinkPayoff_zero_of_no_interior (G.reachesSink_of_balanced hb hg) b
        (fun e z h hx => by
          rw [hu b e t hx ht,hT] at h
          cases h)
      simpa [hS,hT,hzero,ArrowGraph.connectionValue,hst,arrowGraph,interiorOption] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | inl y =>
      have hxs : G.arrowGraph.head s = some x :=
        (interiorOption_eq_some_iff _ _).2 hS
      have hyt : G.arrowGraph.tail t = some y :=
        (interiorOption_eq_some_iff _ _).2 hT
      simp only [hS, Sum.elim_inl, ArrowGraph.connectionValue, ite_eq_right hst, hxs, hyt]
      rw [G.arrowGraph_laplacian_eq_counting]
      exact G.exitPrefix_tendsto_green hg hb t b y ht hT (fun f hf => hu _ _ _ hf ht) x

/-- All physical sink arrows, with their exact terminal labels. -/
abbrev SinkArrow := {e : E // ∃ t, G.head e = .inr t}
noncomputable instance sinkArrow_fintype : Fintype G.SinkArrow := Fintype.ofFinite _

noncomputable def sinkTerminal (e : G.SinkArrow) : T := e.property.choose

theorem head_sinkTerminal (e : G.SinkArrow) : G.head e.val = .inr (G.sinkTerminal e) :=
  e.property.choose_spec

theorem sinkTerminal_injective (hu : ∀ t e f, G.head e = .inr t → G.head f = .inr t → e = f) :
    Function.Injective G.sinkTerminal := by
  intro a b h
  exact Subtype.ext (hu _ _ _ (G.head_sinkTerminal a) (h ▸ G.head_sinkTerminal b))

private theorem through_has_last {a b : I ⊕ T} {es : List E} (h : G.Through a b es) :
    ∃ e, G.head e = b := by
  induction h with
  | one e _ _ _ hh => exact ⟨e,hh⟩
  | cons _ _ _ _ _ _ _ _ ih => exact ih

/-- Summing the completed physical payoff can be expressed using only
the labelled sink arrows. This avoids assigning any mass to the opposite
terminal side, even when it has the same physical position. -/
theorem completedEndpointPower_eq_labelled_exitPrefix (hs : G.ReachesSink)
    (hu : ∀ t e f, G.head e = .inr t → G.head f = .inr t → e = f)
    (r : ℝ) (coord : I ⊕ T → ℝ) (n : ℕ) :
    (∑ p : G.CompleteSourceTape n, G.sourceTapeWeight p.val *
      G.completedEndpointPower r coord p.val) =
      ∑ s : G.sourceArrows, ∑ t : G.SinkArrow,
        |coord (.inr (G.sinkTerminal t)) - coord (G.tail s.val)|^r *
          (G.head s.val).elim
            (G.exitPrefix (sinkPayoff (G.sinkTerminal t)) n) (sinkPayoff (G.sinkTerminal t)) := by
  rw [G.completedEndpointPower_sum_eq_exitPrefix hs]
  apply Finset.sum_congr rfl
  intro s _
  let g (z : T) := |coord (.inr z) - coord (G.tail s.val)|^r
  have hsum (z : T) (hz : ∃ e, G.head e = .inr z) :
      g z = ∑ t : G.SinkArrow, g (G.sinkTerminal t) * sinkPayoff (G.sinkTerminal t) z := by
    let e : G.SinkArrow := ⟨hz.choose,⟨z,hz.choose_spec⟩⟩
    have he : G.sinkTerminal e = z :=
      Sum.inr.inj ((G.head_sinkTerminal e).symm.trans hz.choose_spec)
    rw [Finset.sum_eq_single e]
    · simp [sinkPayoff,he]
    · intro b _ hbe
      have hne : z ≠ G.sinkTerminal b :=
        fun h => hbe (G.sinkTerminal_injective hu (h.symm.trans he.symm))
      simp [sinkPayoff,hne]
    · simp
  cases h : G.head s.val with
  | inr z =>
    simpa only [h,Sum.elim_inr] using hsum z ⟨s.val,h⟩
  | inl x =>
    simp only [h,Sum.elim_inl]
    rw [← G.completedTrace_expectation hs g]
    simp_rw [← G.completedTrace_expectation hs (sinkPayoff _), Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    let w := ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x) z
    by_cases hw : 0 < w
    · cases htrace : G.completedTrace n z with
      | none => simp
      | some result =>
        obtain ⟨t,es⟩ := result
        obtain ⟨e,hsink⟩ := G.through_has_last (G.completedTrace_through n z x t es hw htrace)
        simp only [htrace,Option.elim_some]
        rw [hsum t ⟨e,hsink⟩, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        dsimp [g]
        ring
    · have hz : w = 0 := le_antisymm (le_of_not_gt hw)
        (ChoiceTape.weight_nonneg _ _ (G.outgoingChoiceWeight_nonneg hs) n _ _)
      change w * _ = ∑ t, g (G.sinkTerminal t) * w *
        (G.completedTrace n z).elim 0 (fun q => sinkPayoff (G.sinkTerminal t) q.1)
      simp [hz]

/-- The full scalar endpoint payoff, including direct terminal arrows,
is the limit of the actual finite completed-walk tape sums. -/
theorem completedEndpointPower_tendsto_labelled (hg : G.ReachesGround) (hb : G.Balanced)
    (hu : ∀ t e f, G.head e = .inr t → G.head f = .inr t → e = f)
    (coord : I ⊕ T → ℝ) (r : ℝ) :
    Tendsto (fun n => ∑ p : G.CompleteSourceTape n, G.sourceTapeWeight p.val *
      G.completedEndpointPower r coord p.val) atTop
      (𝓝 (∑ s : G.sourceArrows, ∑ t : G.SinkArrow,
        G.arrowGraph.connectionValue s.val t.val *
          |coord (.inr (G.sinkTerminal t)) - coord (G.tail s.val)|^r)) := by
  simp_rw [G.completedEndpointPower_eq_labelled_exitPrefix
    (G.reachesSink_of_balanced hb hg) hu r coord]
  apply tendsto_finsetSum
  intro s _
  apply tendsto_finsetSum
  intro t _
  have hs : ∃ a, G.tail s.val = .inr a := by
    simpa only [sourceArrows, Finset.mem_filter, Finset.mem_univ, true_and] using s.property
  obtain ⟨a,ha⟩ := hs
  simpa only [mul_comm (G.arrowGraph.connectionValue s.val t.val)] using
    (G.completedSource_exitPrefix_tendsto_connectionValue hg hb hu ha (G.head_sinkTerminal t)).const_mul
      (|coord (.inr (G.sinkTerminal t)) - coord (G.tail s.val)|^r)

end
end LorentzMirror.Moments.DirectedNetwork
