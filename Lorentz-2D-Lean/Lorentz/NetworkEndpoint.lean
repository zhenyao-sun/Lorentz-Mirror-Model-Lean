module

public import Lorentz.NetworkVoltageTail

@[expose] public section

namespace Lorentz.Network.TraceNetwork

open Lorentz.Adaptive

variable [DecidableEq V] (G : TraceNetwork V D)

/-- A common record type for the filtration at all finite times. -/
def history (s : State V D) (k : ℕ) (ω : V → Fin 3) (v : V) : Option (Fin 3) :=
  if v ∈ (G.run s ω k).seen then some (ω v) else none

theorem history_eq_iff (s : State V D) (k : ℕ) (x y : V → Fin 3) :
    G.history s k x = G.history s k y ↔ (G.observation s k).SameObservation x y := by
  constructor
  · intro h v hv
    have he := congrFun h v
    unfold history at he
    change v ∈ (G.run s x k).seen at hv
    rw [ite_eq_left hv] at he
    split at he
    · exact Option.some.inj he
    · contradiction
  · intro h
    funext v
    have he := (G.observation s k).stable h
    change (G.run s y k).seen = (G.run s x k).seen at he
    unfold history
    rw [he]
    split
    · rename_i hv
      rw [h v hv]
    · rfl

theorem history_refines (s : State V D) (i j : ℕ) (hij : i ≤ j) {x y : V → Fin 3}
    (h : G.history s j x = G.history s j y) : G.history s i x = G.history s i y := by
  apply (G.history_eq_iff s i x y).mpr
  apply ((G.history_eq_iff s j x y).mp h).mono
  change (G.run s x i).seen ⊆ (G.run s x j).seen
  rw [show j = i + (j - i) by omega, G.run_add]
  exact G.initial_seen_subset _ _ _

/-- Test the result of the selected transition against any scalar
function of the history immediately before the transition. -/
theorem nextChoice_test_mean [Fintype V] (s : State V D) (k : ℕ)
    (mass g : (V → Fin 3) → ℝ)
    (hm : (G.observation s k).Determines mass) (hg : (G.observation s k).Determines g)
    (f : State V D → State V D → ℝ) :
    weightedMean mass (fun ω => f (G.run s ω k) (G.run s ω (k + 1)) * g ω) =
      weightedMean mass (fun ω =>
        (∑ c, f (G.run s ω k) (G.advance (G.run s ω k) c)) / 3 * g ω) := by
  let current := fun ω => G.run s ω k
  let site := fun ω => G.freshHead (current ω)
  have hc := G.run_determined s k
  have hsite : (G.observation s k).Determines site := by
    intro x y h
    exact congrArg G.freshHead (hc h)
  let score := fun ω c => f (current ω) (G.advance (current ω) c) * g ω
  have hscore : (G.observation s k).Determines score := by
    intro x y h
    funext c
    dsimp [score, current]
    have he : G.run s x k = G.run s y k := hc h
    rw [he, hg h]
  have hp := weighted_fresh_average (G.observation s k) site hsite
    (fun ω _ h => G.freshHead_not_mem (s := current ω) h) mass hm score hscore
    (fun ω h c => by
      change G.freshHead (current ω) = none at h
      simp [score, advance, h])
  calc
    _ = weightedMean mass (fun ω => score ω (chosenColor site ω)) := rfl
    _ = weightedMean mass (fun ω => (∑ c, score ω c) / 3) := hp
    _ = _ := by
      unfold weightedMean
      apply Finset.sum_congr rfl
      intro ω _
      dsimp only [score, current]
      rw [← Finset.sum_mul]
      ring

end Lorentz.Network.TraceNetwork

namespace Lorentz.Network.Exterior.PortTrace

open Lorentz.Adaptive

variable [Fintype V] [DecidableEq V] [Fintype E] {G : Exterior V E} (T : G.PortTrace)

omit [Fintype V] in
noncomputable def stepDrift (u : V → ℝ) (s : TraceNetwork.State V (Incidence E)) : ℝ :=
  (∑ c, (G.incomingVoltage u (T.trace.advance s c).dart - G.incomingVoltage u s.dart)) / 3

omit [Fintype V] in
def stepStar (u : V → ℝ) (s : TraceNetwork.State V (Incidence E)) : ℝ :=
  if T.trace.freshHead s = none then 0 else
    forwardStar (u (G.depart s.dart)) (u (G.arrive s.dart))
      (fun c => u (G.arrive (T.trace.forward s.dart c)))

omit [Fintype V] in
/-- At a fresh head the star contains each named incident wire end
exactly once, including the incoming end and any parallel wires. -/
theorem stepStar_eq_incidenceSum (u : V → ℝ) (s : TraceNetwork.State V (Incidence E)) :
    T.stepStar u s = if T.trace.freshHead s = none then 0 else
      ∑ d : Incidence E, if G.depart d = G.arrive s.dart then
        (u (G.arrive d) - u (G.arrive s.dart)) ^ 2 else 0 := by
  classical
  by_cases hf : T.trace.freshHead s = none
  · simp [stepStar, hf]
  cases hh : T.trace.freshHead s with
  | none => exact (hf hh).elim
  | some v =>
    have h := T.fresh_head_is_head hh
    have hv := T.head_vertex _ _ h
    let S := Finset.univ.filter (fun d : Incidence E => G.depart d = v)
    have hrev : reverseDart s.dart ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hIm : Finset.univ.image (T.trace.forward s.dart) = S.erase (reverseDart s.dart) := by
      ext d
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, S, Finset.mem_filter]
      rw [T.forward_range _ _ h d]
      tauto
    simp only [stepStar, hh, reduceCtorEq, ite_false, forwardStar, hv, ← Finset.sum_filter]
    change _ = ∑ d ∈ S, (u (G.arrive d) - u v) ^ 2
    have hsum := Finset.sum_erase_add S (fun d => (u (G.arrive d) - u v) ^ 2) hrev
    rw [← hIm, Finset.sum_image (T.forward_injective _ _ h).injOn, arrive_reverse] at hsum
    rw [add_comm]
    exact hsum

omit [Fintype V] in
theorem stepDrift_eq_divergence (u : V → ℝ) (s : TraceNetwork.State V (Incidence E)) :
    T.stepDrift u s = if T.trace.freshHead s = none then 0 else
      -G.divergence u (G.arrive s.dart) / 2 := by
  unfold stepDrift
  cases h : T.trace.freshHead s with
  | none => simp [TraceNetwork.advance, h]
  | some v =>
    simp only [TraceNetwork.advance, h, reduceCtorEq, ite_false, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hv := T.fresh_head_is_head h
    rw [T.head_vertex _ _ hv]
    have hm := T.forward_voltage_mean u s.dart hv
    linarith only [hm]

omit [Fintype V] in
theorem centered_step_sq_mean_le (u : V → ℝ) (s : TraceNetwork.State V (Incidence E)) :
    (∑ c, (G.incomingVoltage u (T.trace.advance s c).dart -
      G.incomingVoltage u s.dart - T.stepDrift u s) ^ 2) / 3 ≤ (3 / 2) * T.stepStar u s := by
  let d := fun c => G.incomingVoltage u (T.trace.advance s c).dart - G.incomingVoltage u s.dart
  let μ := T.stepDrift u s
  have hμ : μ = (d 0 + d 1 + d 2) / 3 := by
    simp [μ, stepDrift, d, Fin.sum_univ_three]
    ring
  have hvar : (∑ c, (d c - μ) ^ 2) / 3 ≤ (∑ c, d c ^ 2) / 3 := by
    simp only [Fin.sum_univ_three]
    rw [hμ]
    ring_nf
    nlinarith [sq_nonneg (d 0 + d 1 + d 2)]
  apply hvar.trans
  cases h : T.trace.freshHead s with
  | none => simp [d, stepStar, TraceNetwork.advance, h]
  | some v =>
    have hv := T.fresh_head_is_head h
    have hhead := T.head_vertex _ _ hv
    have hdep (c : Fin 3) : G.depart (T.trace.forward s.dart c) = G.arrive s.dart :=
      (((T.forward_range _ _ hv _).mp ⟨c, rfl⟩).1).trans hhead.symm
    simpa [d, stepStar, TraceNetwork.advance, h, incomingVoltage, hdep] using
      forwardIncrement_second_moment (u (G.depart s.dart)) (u (G.arrive s.dart))
        (fun c => u (G.arrive (T.trace.forward s.dart c)))

/-- The endpoint estimate for the actual stopped trace. An endpoint
chosen using the whole completion may be any listed fresh head.
The last listed head still contributes a transition to the variance. -/
theorem endpoint_score_le (u : V → ℝ) (s : TraceNetwork.State V (Incidence E))
    (n : ℕ) (m score : (V → Fin 3) → ℝ) (hm : ∀ ω, 0 ≤ m ω)
    (hinit : (StoppedSet.fixed s.seen).Determines m)
    (hscore : ∀ ω, score ω = 0 ∨ ∃ i < n, ∃ j < n,
      T.trace.freshHead (T.trace.run s ω i) ≠ none ∧
      T.trace.freshHead (T.trace.run s ω j) ≠ none ∧
      score ω = (u (G.arrive (T.trace.run s ω i).dart) -
        u (G.arrive (T.trace.run s ω j).dart)) ^ 2) :
    weightedMean m score ≤
      75 * weightedMean m (fun ω => ∑ k ∈ Finset.range n, T.stepStar u (T.trace.run s ω k)) +
      12 * n * weightedMean m (fun ω => ∑ k ∈ Finset.range n, T.stepDrift u (T.trace.run s ω k) ^ 2) := by
  let state := fun k ω => T.trace.run s ω k
  let label := fun k ω => G.incomingVoltage u (state k ω).dart
  let b := fun k ω => T.stepDrift u (state k ω)
  let corr := fun k ω => if T.trace.freshHead (state k ω) = none then 0
    else u (G.arrive (state k ω).dart) - label k ω
  let X := fun k ω => label k ω - label 0 ω - ∑ j ∈ Finset.range k, b j ω
  have hx (k : ℕ) (ω : V → Fin 3) :
      X (k + 1) ω - X k ω = label (k + 1) ω - label k ω - b k ω := by
    dsimp only [X]
    rw [Finset.sum_range_succ]
    ring
  have hmass (k : ℕ) : (T.trace.observation s k).Determines m :=
    StoppedSet.determines_of_subset hinit (fun ω => T.trace.initial_seen_subset s ω k)
  have hX (k : ℕ) : HistoryMeasurable (T.trace.history s k) (X k) := by
    intro ω ω' h
    have hs (j : ℕ) (hj : j ≤ k) : state j ω = state j ω' :=
      T.trace.run_determined s j ((T.trace.history_eq_iff s j ω ω').mp
        (T.trace.history_refines s j k hj h))
    unfold X label b
    rw [hs k le_rfl, hs 0 (Nat.zero_le k)]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hs j ((Finset.mem_range.mp hj).le)]
  have havg (st : TraceNetwork.State V (Incidence E)) :
      (∑ c, (G.incomingVoltage u (T.trace.advance st c).dart -
        G.incomingVoltage u st.dart - T.stepDrift u st)) = 0 := by
    simp only [stepDrift, Fin.sum_univ_three]
    ring
  have hzero (k : ℕ) (g : (V → Fin 3) → ℝ)
      (hg : HistoryMeasurable (T.trace.history s k) g) :
      weightedMean m (fun ω => (X (k + 1) ω - X k ω) * g ω) = 0 := by
    simp_rw [hx]
    have h := T.trace.nextChoice_test_mean s k m g (hmass k)
      (fun {x y} h => hg ((T.trace.history_eq_iff s k x y).mpr h))
      (fun st next => G.incomingVoltage u next.dart - G.incomingVoltage u st.dart - T.stepDrift u st)
    exact h.trans (by simp only [havg, zero_div, zero_mul, weightedMean, mul_zero, Finset.sum_const_zero])
  have hv (k : ℕ) : weightedMean m (fun ω => (X (k + 1) ω - X k ω) ^ 2) ≤
      weightedMean m (fun ω => (3 / 2) * T.stepStar u (state k ω)) := by
    simp_rw [hx]
    have h := T.trace.nextChoice_test_mean s k m (fun _ => 1) (hmass k)
      (fun {_ _} _ => rfl) (fun st next =>
        (G.incomingVoltage u next.dart - G.incomingVoltage u st.dart - T.stepDrift u st) ^ 2)
    simp only [mul_one] at h
    change _ ≤ _
    change weightedMean m (fun ω => (G.incomingVoltage u (T.trace.run s ω (k + 1)).dart -
      G.incomingVoltage u (T.trace.run s ω k).dart - T.stepDrift u (T.trace.run s ω k)) ^ 2) ≤ _
    rw [h]
    exact Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (T.centered_step_sq_mean_le u _) (hm ω)
  have hc (k : ℕ) (ω : V → Fin 3) :
      corr k ω ^ 2 ≤ T.stepStar u (state k ω) / 4 := by
    by_cases h : T.trace.freshHead (state k ω) = none
    · simp [corr, stepStar, h]
    · simp only [corr, h, ite_false, stepStar, forwardStar]
      have hh := incomingLabel_correction (u (G.depart (state k ω).dart))
        (u (G.arrive (state k ω).dart))
      have hn : 0 ≤ ∑ i : Fin 3, (u (G.arrive (T.trace.forward (state k ω).dart i)) -
          u (G.arrive (state k ω).dart)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      unfold label incomingVoltage
      nlinarith only [hh, hn]
  have hbound := weighted_endpoint_score_of_history m hm (T.trace.history s)
    (T.trace.history_refines s) X b corr (fun k ω => label k ω + corr k ω)
    (label 0) score n hX (fun ω => by simp [X]) (fun k _ => hzero k)
    (fun ω k _ => by dsimp [X]; ring) (fun ω => by
      rcases hscore ω with h | ⟨i, hi, j, hj, hfi, hfj, h⟩
      · exact Or.inl h
      · right
        refine ⟨i, hi, j, hj, ?_⟩
        simpa [corr, state, hfi, hfj] using h)
  have hvsum := Finset.sum_le_sum (s := Finset.range n) (fun k _ => hv k)
  have hcsum : weightedMean m (fun ω => ∑ k ∈ Finset.range n, corr k ω ^ 2) ≤
      weightedMean m (fun ω => ∑ k ∈ Finset.range n, T.stepStar u (state k ω) / 4) :=
    Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hc k ω) (hm ω)
  have hsum (a : ℝ) :
      (∑ k ∈ Finset.range n, weightedMean m (fun ω => a * T.stepStar u (state k ω))) =
        a * weightedMean m (fun ω => ∑ k ∈ Finset.range n, T.stepStar u (state k ω)) := by
    simp only [weightedMean, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  rw [hsum] at hvsum
  have hquarter :
      weightedMean m (fun ω => ∑ k ∈ Finset.range n, T.stepStar u (state k ω) / 4) =
        weightedMean m (fun ω => ∑ k ∈ Finset.range n, T.stepStar u (state k ω)) / 4 := by
    unfold weightedMean
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    dsimp only
    rw [← Finset.sum_div, ← mul_div_assoc]
  rw [hquarter] at hcsum
  linarith only [hbound, hvsum, hcsum]

end Lorentz.Network.Exterior.PortTrace
