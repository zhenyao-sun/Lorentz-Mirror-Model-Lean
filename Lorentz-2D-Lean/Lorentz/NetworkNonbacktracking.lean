module

public import Lorentz.NetworkDirichlet
public import Lorentz.NetworkTrace

@[expose] public section

namespace Lorentz.Network.Exterior

open Lorentz.Adaptive

variable {V E : Type*}

def reverseDart (d : Incidence E) : Incidence E := (d.1, !d.2)

def depart (G : Exterior V E) (d : Incidence E) : V :=
  if d.2 then G.head d.1 else G.tail d.1

def arrive (G : Exterior V E) (d : Incidence E) : V := G.depart (reverseDart d)

theorem arrive_reverse (G : Exterior V E) (d : Incidence E) :
    G.arrive (reverseDart d) = G.depart d := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

/-- Each ordinary edge appears exactly twice among directed start
costs, even for loops and parallel wires. -/
theorem sum_dart_step_sq [Fintype E] (G : Exterior V E) (u : V → ℝ) :
    (∑ d : Incidence E, (u (G.arrive d) - u (G.depart d)) ^ 2) =
      2 * variationEnergy G.ordinary u := by
  rw [Fintype.sum_prod_type, variationEnergy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Fintype.sum_bool, arrive, depart, reverseDart, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false, ordinary, Wire.unit, Wire.drop, Endpoint.variation]
  ring

private theorem divergence_eq_ports [Fintype E] [DecidableEq V]
    (G : Exterior V E) (p : V → ℝ) (v : V) :
    G.divergence p v =
      ∑ d : Incidence E, if G.depart d = v then p (G.depart d) - p (G.arrive d) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, depart, arrive, reverseDart, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, divergence, ordinary, Wire.unit, Wire.drop,
    Endpoint.variation]
  have he (e : E) : (if G.head e = v then p (G.head e) - p (G.tail e) else 0) =
      -(if G.head e = v then p (G.tail e) - p (G.head e) else 0) := by
    split_ifs <;> ring
  simp only [Finset.sum_add_distrib]
  have hn : (∑ e, if G.head e = v then p (G.head e) - p (G.tail e) else 0) =
      -(∑ e, if G.head e = v then p (G.tail e) - p (G.head e) else 0) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => he e
  rw [hn]
  ring

noncomputable def incomingVoltage (G : Exterior V E) (p : V → ℝ) (d : Incidence E) : ℝ :=
  incomingLabel (p (G.depart d)) (p (G.arrive d))

/-- Concrete nonbacktracking rules on the named directed wires. A
head marked active has all three other incidences, including any
parallel wires. A terminal or a prescribed stopping set is marked none. -/
structure PortTrace [Fintype E] [DecidableEq V] (G : Exterior V E) where
  trace : TraceNetwork V (Incidence E)
  head_vertex : ∀ d v, trace.head d = some v → G.arrive d = v
  forward_injective : ∀ d v, trace.head d = some v → Function.Injective (trace.forward d)
  forward_range : ∀ d v, trace.head d = some v → ∀ e,
    (∃ c, trace.forward d c = e) ↔ G.depart e = v ∧ e ≠ reverseDart d

namespace PortTrace

variable [Fintype E] [DecidableEq V] {G : Exterior V E} (T : PortTrace G)

/-- The exact Euler drift of the directed nonbacktracking voltage label. -/
theorem forward_voltage_mean (p : V → ℝ) (d : Incidence E) {v : V}
    (hd : T.trace.head d = some v) :
    (∑ c, G.incomingVoltage p (T.trace.forward d c)) / 3 =
      G.incomingVoltage p d - G.divergence p v / 2 := by
  classical
  let S : Finset (Incidence E) := Finset.univ.filter (fun e => G.depart e = v)
  have hrev : reverseDart d ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, T.head_vertex d v hd⟩
  have hIm : Finset.univ.image (T.trace.forward d) = S.erase (reverseDart d) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, S, Finset.mem_filter]
    rw [T.forward_range d v hd e]
    tauto
  have he (c : Fin 3) : G.depart (T.trace.forward d c) = v :=
    ((T.forward_range d v hd _).mp ⟨c, rfl⟩).1
  have hsum : (∑ c, (p v - p (G.arrive (T.trace.forward d c)))) +
      (p v - p (G.depart d)) = G.divergence p v := by
    rw [G.divergence_eq_ports, ← Finset.sum_filter]
    have hres := Finset.sum_erase_add S (fun e => p (G.depart e) - p (G.arrive e)) hrev
    rw [← hIm, Finset.sum_image (T.forward_injective d v hd).injOn] at hres
    have hrev_depart : G.depart (reverseDart d) = v := T.head_vertex d v hd
    simp only [he, hrev_depart, arrive_reverse] at hres
    exact hres
  have hv := T.head_vertex d v hd
  unfold incomingVoltage incomingLabel
  simp only [he, hv]
  have hsum' : 4 * p v - p (G.depart d) - (∑ c, p (G.arrive (T.trace.forward d c))) =
      G.divergence p v := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linarith only [hsum]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [hsum']

theorem fresh_head_is_head {s : TraceNetwork.State V (Incidence E)} {v : V}
    (hv : T.trace.freshHead s = some v) : T.trace.head s.dart = some v := by
  unfold TraceNetwork.freshHead at hv
  cases h : T.trace.head s.dart with
  | none => simp [h] at hv
  | some w =>
    simp only [h, Option.filter_some] at hv
    split at hv
    · exact hv
    · contradiction

private theorem seen_mono_run [Fintype V] (s : TraceNetwork.State V (Incidence E))
    (ω : V → Fin 3) (k : ℕ) : (T.trace.run s ω k).seen ⊆ (T.trace.run s ω (k + 1)).seen :=
  T.trace.advance_seen_mono _ _

/-- Actual finite stopped nonbacktracking test. The initial head is the
source, whose pairing is sampled uniformly. Later fresh samples are
harmonic steps. The test is valid on every conditioned history fiber
represented by a normalized law determined by the initial observation. -/
theorem finite_hit_le_conductance [Fintype V] (p : Equilibrium G source target)
    (s : TraceNetwork.State V (Incidence E)) (hs : T.trace.freshHead s = some source)
    (hstop : ∀ d, G.arrive d ∈ target → T.trace.head d = none)
    (mass : (V → Fin 3) → ℝ) (hmass : ∀ ω, 0 ≤ mass ω) (htotal : ∑ ω, mass ω = 1)
    (hobs : ∀ k, (T.trace.observation s k).Determines mass) (n : ℕ) :
    weightedMean mass (fun ω => if G.arrive (T.trace.run s ω (n + 1)).dart ∈ target then 1 else 0) ≤
      p.conductance := by
  let voltage := G.incomingVoltage p.potential
  let X := fun k ω => voltage (T.trace.run s ω (k + 1)).dart
  have hsrc := T.fresh_head_is_head hs
  have hsource (ω : V → Fin 3) (k : ℕ) : source ∈ (T.trace.run s ω (k + 1)).seen := by
    induction k with
    | zero => simp [TraceNetwork.run, TraceNetwork.step, TraceNetwork.advance, hs]
    | succ k ih => exact T.seen_mono_run s ω (k + 1) ih
  have hstart : weightedMean mass (X 0) ≤ p.conductance / 2 := by
    have h := T.trace.nextChoice_mean s 0 mass (hobs 0) (fun t => voltage t.dart)
    simp only [TraceNetwork.run, TraceNetwork.advance, hs] at h
    change weightedMean mass (X 0) = _ at h
    rw [h]
    unfold weightedMean
    rw [← Finset.sum_mul, htotal, one_mul, T.forward_voltage_mean p.potential s.dart hsrc]
    unfold incomingVoltage incomingLabel
    rw [T.head_vertex s.dart source hsrc, p.source_zero, p.conductance_eq_source]
    linarith only [(p.bounded (G.depart s.dart)).1]
  have hstep (k : ℕ) (_ : k < n) : weightedMean mass (fun ω => X (k + 1) ω - X k ω) = 0 := by
    rw [weightedMean_sub_local]
    have h := T.trace.nextChoice_mean s (k + 1) mass (hobs (k + 1)) (fun t => voltage t.dart)
    change weightedMean mass (X (k + 1)) = _ at h
    rw [h]
    have hp (ω : V → Fin 3) :
        (∑ c, voltage (T.trace.advance (T.trace.run s ω (k + 1)) c).dart) / 3 = X k ω := by
      let vState := T.trace.run s ω (k + 1)
      change (∑ c, voltage (T.trace.advance vState c).dart) / 3 = voltage vState.dart
      cases hh : T.trace.freshHead vState with
      | none => simp [TraceNetwork.advance, hh, nsmul_eq_mul]
      | some v =>
        have hhead := T.fresh_head_is_head hh
        have hn : v ≠ source := fun he =>
          T.trace.freshHead_not_mem hh (he.symm ▸ hsource ω k)
        have ht : v ∉ target := fun hv => by
          have hnone := hstop vState.dart ((T.head_vertex _ _ hhead).symm ▸ hv)
          rw [hnone] at hhead
          contradiction
        simp only [TraceNetwork.advance, hh, voltage]
        rw [T.forward_voltage_mean p.potential vState.dart hhead, p.free_harmonic v hn ht]
        ring
    simp_rw [hp]
    ring
  have hend (ω : V → Fin 3) :
      X n ω = incomingLabel (p.potential (G.depart (T.trace.run s ω (n + 1)).dart))
        (p.potential (G.arrive (T.trace.run s ω (n + 1)).dart)) := rfl
  have hbound (d : Incidence E) : p.potential (G.depart d) - p.potential (G.arrive d) ≤ p.conductance := by
    have h := p.wire_step_le_conductance d.1
    cases hd : d.2
    · exact (le_abs_self _).trans (by
        simpa [depart, arrive, reverseDart, hd, ordinary, Wire.unit, Wire.drop, Endpoint.variation] using h)
    · have he := neg_le_abs ((G.ordinary d.1).drop p.potential)
      simpa [depart, arrive, reverseDart, hd, ordinary, Wire.unit, Wire.drop, Endpoint.variation,
        neg_sub] using he.trans h
  simpa only [decide_eq_true_eq] using
    stopped_conductance_test mass hmass htotal.le X
      (fun ω => decide (G.arrive (T.trace.run s ω (n + 1)).dart ∈ target))
      (fun ω => p.potential (G.depart (T.trace.run s ω (n + 1)).dart))
      (fun ω => p.potential (G.arrive (T.trace.run s ω (n + 1)).dart))
      n p.conductance_nonneg hstart hstep hend (fun _ => (p.bounded _).2)
      (fun _ => (p.bounded _).1) (fun _ => hbound _) (fun _ h => p.target_one _ (of_decide_eq_true h))

/-- A target test is made before sampling a pairing at its arrival. -/
def stopAt (target : Finset V) : PortTrace G where
  trace :=
    { head := fun d => if G.arrive d ∈ target then none else T.trace.head d
      forward := T.trace.forward }
  head_vertex := by
    intro d v h
    change (if G.arrive d ∈ target then none else T.trace.head d) = some v at h
    split at h
    · simp at h
    · exact T.head_vertex d v h
  forward_injective := by
    intro d v h
    change (if G.arrive d ∈ target then none else T.trace.head d) = some v at h
    split at h
    · simp at h
    · exact T.forward_injective d v h
  forward_range := by
    intro d v h
    change (if G.arrive d ∈ target then none else T.trace.head d) = some v at h
    split at h
    · simp at h
    · exact T.forward_range d v h

theorem stopAt_run_eq_until (target : Finset V) (s : TraceNetwork.State V (Incidence E))
    (ω : V → Fin 3) (k : ℕ)
    (h : ∀ j < k, G.arrive (T.trace.run s ω j).dart ∉ target) :
    (T.stopAt target).trace.run s ω k = T.trace.run s ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [TraceNetwork.run, TraceNetwork.run, ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    let t := T.trace.run s ω k
    have ht := h k (Nat.lt_succ_self k)
    change G.arrive t.dart ∉ target at ht
    change (T.stopAt target).trace.step t ω = T.trace.step t ω
    simp [TraceNetwork.step, TraceNetwork.advance, TraceNetwork.freshHead, stopAt, ht]

theorem stopAt_hits_of_hits (target : Finset V) (s : TraceNetwork.State V (Incidence E))
    (ω : V → Fin 3) {n : ℕ}
    (h : ∃ k ≤ n, G.arrive (T.trace.run s ω k).dart ∈ target) :
    G.arrive ((T.stopAt target).trace.run s ω n).dart ∈ target := by
  let k := Nat.find h
  have hk : k ≤ n := (Nat.find_spec h).1
  have hh : G.arrive (T.trace.run s ω k).dart ∈ target := (Nat.find_spec h).2
  have hp (j : ℕ) (hj : j < k) : G.arrive (T.trace.run s ω j).dart ∉ target :=
    fun hm => Nat.find_min h hj ⟨hj.le.trans hk, hm⟩
  have he := T.stopAt_run_eq_until target s ω k hp
  let t := T.trace.run s ω k
  have hterm : (T.stopAt target).trace.freshHead t = none := by
    change G.arrive t.dart ∈ target at hh
    simp [TraceNetwork.freshHead, stopAt, hh]
  have hpost (l : ℕ) : (T.stopAt target).trace.run s ω (k + l) = t := by
    induction l with
    | zero => exact he
    | succ l ih =>
      rw [show k + (l + 1) = (k + l) + 1 by omega, TraceNetwork.run, ih]
      simp [TraceNetwork.step, TraceNetwork.advance, hterm]
  rw [show n = k + (n - k) by omega, hpost]
  exact hh

noncomputable def voltageLossTarget [Fintype V] (loc : V → Endpoint W) (f : W → ℝ)
    (source : V) : Finset V :=
  Finset.univ.filter (fun v => (loc v).variation f ≤ (loc source).variation f - 3)

/-- A concrete finite traversal, under a fixed revealed record,
has chance at most one third of a three-unit voltage loss. The law may
be the uniform law on that record's fiber. The proof uses its stopped
observations at each step, not an unconditional exposure law. -/
theorem voltage_loss_one_block [Fintype V] [Fintype F]
    (full : Graph W F) {f : W → ℝ} (hf : UnitVoltageBounds full f)
    (patch : E ↪ F) (loc : V → Endpoint W)
    (htail : ∀ e, (full (patch e)).tail = loc (G.tail e))
    (hhead : ∀ e, (full (patch e)).head = loc (G.head e))
    (hweight : ∀ e, (full (patch e)).weight = 1)
    (s : TraceNetwork.State V (Incidence E)) (hs : T.trace.freshHead s = some (G.arrive s.dart))
    (mass : (V → Fin 3) → ℝ) (hmass : ∀ ω, 0 ≤ mass ω) (htotal : ∑ ω, mass ω = 1)
    (n : ℕ)
    (hobs : ∀ k, StoppedSet.Determines
      ((T.stopAt (voltageLossTarget loc f (G.arrive s.dart))).trace.observation s k) mass) :
    weightedMean mass (fun ω => eventWeight
      (∃ k ≤ n + 1, (loc (G.arrive (T.trace.run s ω k).dart)).variation f ≤
        (loc (G.arrive s.dart)).variation f - 3) 1) ≤ 1 / 3 := by
  classical
  let source := G.arrive s.dart
  let target := voltageLossTarget loc f source
  have hdisj : source ∉ target := by
    simp only [target, voltageLossTarget, Finset.mem_filter, Finset.mem_univ, true_and]
    linarith
  obtain ⟨p⟩ := G.exists_equilibrium source target hdisj
  have hvol := p.conductance_le_voltage_loss full hf patch loc htail hhead hweight
    (fun v hv => (Finset.mem_filter.mp hv).2)
  have hstart : (T.stopAt target).trace.freshHead s = some source := by
    change G.arrive s.dart ∉ target at hdisj
    simpa only [TraceNetwork.freshHead, stopAt, ite_eq_right hdisj, source] using hs
  have hterminal (d : Incidence E) (hd : G.arrive d ∈ target) :
      (T.stopAt target).trace.head d = none := by simp [stopAt, hd]
  have ht := (T.stopAt target).finite_hit_le_conductance p s hstart hterminal mass hmass htotal hobs n
  apply le_trans _ (ht.trans hvol)
  apply Finset.sum_le_sum
  intro ω _
  unfold eventWeight
  apply mul_le_mul_of_nonneg_left _ (hmass ω)
  by_cases he : ∃ k ≤ n + 1, (loc (G.arrive (T.trace.run s ω k).dart)).variation f ≤
      (loc source).variation f - 3
  · have hhit : G.arrive ((T.stopAt target).trace.run s ω (n + 1)).dart ∈ target :=
      T.stopAt_hits_of_hits target s ω (by
        obtain ⟨k, hk, h⟩ := he
        exact ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    simp [he, hhit, source]
  · simp [he, source]
    split <;> norm_num


end PortTrace
end Lorentz.Network.Exterior
