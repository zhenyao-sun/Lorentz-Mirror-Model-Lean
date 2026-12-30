import LorentzMirror.Homogenization.ChartExitCutoff
import LorentzMirror.Moments.ExitWalk

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

local notation "N" => V.directed ω core O
local notation "A" => physicalPortWalkChart V ω core O

/-- The named endpoint represents exactly the incident physical vertex. -/
theorem physicalArrowEnd_represents (e : V.Arrow ω core O) :
    match (N).head e with
    | .inl x => ∃ q, physicalArrowEnd V ω core O e = .inl (x.val.val,q)
    | .inr t => physicalArrowEnd V ω core O e = .inr t.val.state := by
  let b := V.reverseJump ω core e.val
  change match V.activeTail ω core b with
    | .inl x => ∃ q, finiteDartName V b.val.val = .inl (x.val.val,q)
    | .inr t => finiteDartName V b.val.val = .inr t.val.state
  generalize h : V.activeTail ω core b = y
  cases y with
  | inl x =>
    have hv := physical_vertexSite_activeTail V ω core b
    rw [h] at hv
    change some x.val.val = V.vertexSite (V.tail ω core b) at hv
    cases he : b.val.val with
    | inr t => simp [CutVolume.tail,CutVolume.endpoint,CutVolume.vertexSite,he] at hv
    | inl a =>
      have ha : x.val.val = a.1.val := by
        simpa [CutVolume.tail,CutVolume.endpoint,CutVolume.vertexSite,he] using hv
      exact ⟨a.2, by change Sum.inl (a.1.val,a.2) = _; rw [ha]⟩
  | inr t =>
    rw [(V.activeTail_eq_inr_iff ω core b t).mp h]
    rfl

theorem uniformCoin_exitStep (hs : (N).ReachesSink)
    (x : V.Interior ω core) (p : (V.Interior ω core ⊕ V.Terminal) → ℝ) :
    (∑ u : PortCoin d, ((physicalArrowCoin V ω core O (some x) u).elim 0
      (fun e => p ((N).head e)))) / Fintype.card (PortCoin d) =
      (N).outAverage p x := by
  let read := physicalArrowCoin V ω core O (some x)
  let test (e : Option (V.Arrow ω core O)) := e.elim 0 (fun a => p ((N).head a))
  change (∑ u, test (read u)) / _ = _
  rw [← Fintype.sum_fiberwise read (fun u => test (read u)),Finset.sum_div]
  have he (e : Option (V.Arrow ω core O)) :
      (∑ u : {u : PortCoin d // read u = e}, test (read u.val)) / Fintype.card (PortCoin d) =
        (N).outgoingChoiceWeight (some x) e * test e := by
    have hv (u : {u : PortCoin d // read u = e}) : test (read u.val) = test e :=
      congrArg test u.property
    simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_right_comm, ← Nat.card_eq_fintype_card,
      physicalArrowCoin_probability V ω core O hs]
  simp only [he,Fintype.sum_option, test,Option.elim_none,Option.elim_some,mul_zero,zero_add]
  unfold DirectedNetwork.outAverage DirectedNetwork.outFlux
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases ht : (N).tail e = .inl x <;>
    simp [DirectedNetwork.outgoingChoiceWeight,ht,mul_comm]

/-- The exact real prefix expectation under independent physical port
coins, started either at a named interior dart or at a terminal. -/
theorem chartTape_exitPrefix_eq (hs : (N).ReachesSink) (f : State d → ℝ)
    (n : ℕ) (u : V.Interior ω core ⊕ V.Terminal) (a : PhysicalDart d)
    (h : match u with
      | .inl x => ∃ q, a = .inl (x.val.val,q)
      | .inr t => a = .inr t.val.state) :
    (∑ z : ChoiceTape (PortCoin d) n,
      (chartTapeHead (A) n a z).elim (fun _ => 0) f) /
        Fintype.card (ChoiceTape (PortCoin d) n) =
      DirectedNetwork.potential ((N).exitPrefix (fun t => f t.val.state) n)
        (fun t => f t.val.state) u := by
  let payoff (t : V.Terminal) := f t.val.state
  let g (a : PhysicalDart d) := a.elim (fun _ => 0) f
  induction n generalizing u a with
  | zero =>
    cases u with
    | inl x => obtain ⟨q,rfl⟩ := h; simp [chartTapeHead,DirectedNetwork.exitPrefix,DirectedNetwork.potential]
    | inr t =>
      obtain rfl := h
      change (∑ z : PUnit, f t.val.state) / Fintype.card PUnit = f t.val.state
      simp
  | succ n ih =>
    change (∑ z : PortCoin d × ChoiceTape (PortCoin d) n,
      g (chartTapeHead (A) n ((A).nextHead a z.1) z.2)) /
        ((Fintype.card (PortCoin d × ChoiceTape (PortCoin d) n) : ℕ) : ℝ) = _
    have hc : (Fintype.card (PortCoin d) : ℝ) * Fintype.card (ChoiceTape (PortCoin d) n) =
        (Fintype.card (ChoiceTape (PortCoin d) n) : ℝ) * Fintype.card (PortCoin d) := mul_comm _ _
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, hc, ← div_div,
      Finset.sum_div]
    cases u with
    | inr t =>
      obtain rfl := h
      have hNext (c : PortCoin d) : (A).nextHead (.inr t.val.state) c = .inr t.val.state := rfl
      have hv := ih (.inr t) (.inr t.val.state) (by rfl)
      change (∑ z, g (chartTapeHead (A) n (.inr t.val.state) z)) /
        Fintype.card (ChoiceTape (PortCoin d) n) = f t.val.state at hv
      simp only [hNext,hv,DirectedNetwork.potential,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hn : (Fintype.card (PortCoin d) : ℝ) ≠ 0 := by
        rw [Fintype.card_fin, Nat.cast_ne_zero]
        exact (Nat.factorial_pos _).ne'
      exact mul_div_cancel_left₀ (f t.val.state) hn
    | inl x =>
      obtain ⟨q,rfl⟩ := h
      change _ = (N).outAverage
        (DirectedNetwork.potential ((N).exitPrefix payoff n) payoff) x
      rw [← uniformCoin_exitStep V ω core O hs x
        (DirectedNetwork.potential ((N).exitPrefix payoff n) payoff)]
      congr 1
      refine Finset.sum_congr rfl fun coin _ => ?_
      cases he : physicalArrowCoin V ω core O (some x) coin with
      | none => exact (physicalArrowCoin_live V ω core O hs x coin he).elim
      | some e =>
        change (∑ z : ChoiceTape (PortCoin d) n,
          g (chartTapeHead (A) n ((A).nextHead (.inl (x.val.val,q)) coin) z)) /
            Fintype.card (ChoiceTape (PortCoin d) n) = _
        rw [physicalArrowCoin_nextHead V ω core O x q coin e he]
        exact ih ((N).head e) (physicalArrowEnd V ω core O e)
          (physicalArrowEnd_represents V ω core O e)

/-- The common infinite coin law gives the exact finite exit-prefix
expectation of each real component of the physical outgoing walk. -/
theorem chartExitPrefix_component_integral_eq (hs : (N).ReachesSink) (f : State d → ℂ)
    (L : ℂ → ℝ) (hL : L 0 = 0)
    (n : ℕ) (u : V.Interior ω core ⊕ V.Terminal) (a : PhysicalDart d)
    (h : match u with
      | .inl x => ∃ q, a = .inl (x.val.val,q)
      | .inr t => a = .inr t.val.state) :
    (∫ coins, L (chartExitPrefix (A) a f n coins) ∂walkCoinLaw d) =
      DirectedNetwork.potential ((N).exitPrefix (fun t => L (f t.val.state)) n)
        (fun t => L (f t.val.state)) u := by
  let test (z : ChoiceTape (PortCoin d) n) :=
    (chartTapeHead (A) n a z).elim (fun _ => 0) (fun x => L (f x))
  have he (coins : ℕ → PortCoin d) :
      L (chartExitPrefix (A) a f n coins) = test (chronologicalCoinTape coins n) := by
    unfold chartExitPrefix test
    rw [chartTapeHead_eq_headAt]
    cases (A).headAt a coins n <;> simp [hL]
  simp_rw [he]
  rw [walkCoin_integral_prefix]
  exact chartTape_exitPrefix_eq V ω core O hs (fun x => L (f x)) n u a h

end LorentzMirror.Homogenization
