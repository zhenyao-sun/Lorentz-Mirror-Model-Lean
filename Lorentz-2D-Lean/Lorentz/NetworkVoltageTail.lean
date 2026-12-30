module

public import Lorentz.NetworkNonbacktracking

@[expose] public section

namespace Lorentz.Network

open Lorentz.Adaptive

namespace TraceNetwork

variable [DecidableEq V] (G : TraceNetwork V D)

theorem initial_seen_subset (s : State V D) (ω : V → Fin 3) (n : ℕ) :
    s.seen ⊆ (G.run s ω n).seen := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact ih.trans (G.advance_seen_mono _ _)

theorem run_add (s : State V D) (ω : V → Fin 3) (j k : ℕ) :
    G.run s ω (j + k) = G.run (G.run s ω j) ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change G.step (G.run s ω (j + k)) ω = _
    rw [ih]
    rfl

theorem run_of_no_fresh (s : State V D) (ω : V → Fin 3) (h : G.freshHead s = none) (k : ℕ) :
    G.run s ω k = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [run, ih, step, advance, h]

end TraceNetwork

namespace Exterior.PortTrace

variable [Fintype V] [DecidableEq V] [Fintype E] {G : Exterior V E} (T : G.PortTrace)

structure LossRecord (V E : Type*) where
  state : TraceNetwork.State V (Incidence E)
  alive : Bool

noncomputable def lossTarget (level : V → ℝ) (source : V) : Finset V :=
  Finset.univ.filter (fun v => level v ≤ level source - 3)

noncomputable def lossStep (level : V → ℝ) (n : ℕ) (s : LossRecord V E) (ω : V → Fin 3) :
    LossRecord V E :=
  if s.alive ∧ T.trace.freshHead s.state = some (G.arrive s.state.dart) then
    let target := lossTarget level (G.arrive s.state.dart)
    let next := (T.stopAt target).trace.run s.state ω (n + 1)
    ⟨next, decide (G.arrive next.dart ∈ target)⟩
  else ⟨s.state, false⟩

noncomputable def lossRun (T : G.PortTrace) (level : V → ℝ) (n : ℕ)
    (s : LossRecord V E) (ω : V → Fin 3) : ℕ → LossRecord V E
  | 0 => s
  | k + 1 => T.lossStep level n (lossRun T level n s ω k) ω

theorem lossStep_seen_subset (level : V → ℝ) (n : ℕ) (s : LossRecord V E) (ω : V → Fin 3) :
    s.state.seen ⊆ (T.lossStep level n s ω).state.seen := by
  unfold lossStep
  split
  · exact TraceNetwork.initial_seen_subset _ _ _ _
  · exact Finset.Subset.refl _

theorem lossStep_agree (level : V → ℝ) (n : ℕ) (s : LossRecord V E) {ω ω' : V → Fin 3}
    (h : AgreeOn (T.lossStep level n s ω).state.seen ω ω') :
    T.lossStep level n s ω = T.lossStep level n s ω' := by
  unfold lossStep at h ⊢
  split_ifs with he
  · rw [ite_eq_left he] at h
    have hr := (T.stopAt (lossTarget level (G.arrive s.state.dart))).trace.run_agree s.state (n + 1) h
    simp only [hr]
  · rfl

theorem lossRun_agree (level : V → ℝ) (n : ℕ) (s : LossRecord V E) (k : ℕ) {ω ω' : V → Fin 3}
    (h : AgreeOn (T.lossRun level n s ω k).state.seen ω ω') :
    T.lossRun level n s ω k = T.lossRun level n s ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change AgreeOn (T.lossStep level n (T.lossRun level n s ω k) ω).state.seen ω ω' at h
    have he := ih (h.mono (T.lossStep_seen_subset level n (T.lossRun level n s ω k) ω))
    simpa only [lossRun, ← he] using T.lossStep_agree level n (T.lossRun level n s ω k) h

noncomputable def lossObservation (level : V → ℝ) (n : ℕ) (s : LossRecord V E) (k : ℕ) :
    StoppedSet (fun _ : V => Fin 3) where
  sites ω := (T.lossRun level n s ω k).state.seen
  stable h := congrArg (fun t => t.state.seen) (T.lossRun_agree level n s k h).symm

noncomputable def aliveScore (T : G.PortTrace) (level : V → ℝ)
    (n : ℕ) (s : LossRecord V E) (k : ℕ) (ω : V → Fin 3) : ℝ :=
  if (T.lossRun level n s ω k).alive then 1 else 0

theorem aliveScore_determined (level : V → ℝ) (n : ℕ) (s : LossRecord V E) (k : ℕ) :
    (T.lossObservation level n s k).Determines (T.aliveScore level n s k) := by
  intro ω ω' h
  unfold aliveScore
  rw [T.lossRun_agree level n s k h]

/-- From each exact revealed fiber, a successful next voltage block
has chance at most one third. Failed blocks cannot restart. -/
theorem lossStep_recordMean_le [Fintype F] (full : Graph W F) {f : W → ℝ}
    (hf : UnitVoltageBounds full f) (patch : E ↪ F) (loc : V → Endpoint W)
    (htail : ∀ e, (full (patch e)).tail = loc (G.tail e))
    (hhead : ∀ e, (full (patch e)).head = loc (G.head e))
    (hweight : ∀ e, (full (patch e)).weight = 1)
    (n : ℕ) (s : LossRecord V E) (k : ℕ) (ref : V → Fin 3) :
    let level := fun v => (loc v).variation f
    weightedMean (recordMass (T.lossObservation level n s k) ref) (T.aliveScore level n s (k + 1)) ≤
      T.aliveScore level n s k ref / 3 := by
  classical
  let level := fun v => (loc v).variation f
  let obs := T.lossObservation level n s k
  let t := T.lossRun level n s ref k
  have hr (ω : V → Fin 3) (hω : ω ∈ recordFiber obs ref) :
      T.lossRun level n s ω k = t := by
    exact (T.lossRun_agree level n s k ((mem_recordFiber obs ref ω).1 hω)).symm
  have he :
      weightedMean (recordMass obs ref) (T.aliveScore level n s (k + 1)) =
        weightedMean (recordMass obs ref) (fun ω => if (T.lossStep level n t ω).alive then 1 else 0) := by
    unfold weightedMean
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hω : ω ∈ recordFiber obs ref
    · simp only [aliveScore, lossRun, hr ω hω]
    · simp [recordMass, hω]
  change weightedMean (recordMass obs ref) (T.aliveScore level n s (k + 1)) ≤ _
  rw [he]
  change _ ≤ (if t.alive then 1 else 0) / 3
  by_cases h : t.alive ∧ T.trace.freshHead t.state = some (G.arrive t.state.dart)
  · have hl : (if t.alive then (1 : ℝ) else 0) / 3 = 1 / 3 := by rw [ite_eq_left h.1]
    rw [hl]
    let target := voltageLossTarget loc f (G.arrive t.state.dart)
    have hmass : ∀ l, StoppedSet.Determines ((T.stopAt target).trace.observation t.state l)
        (recordMass obs ref) := by
      intro l
      apply recordMass_determined
      intro ω
      exact (T.stopAt target).trace.initial_seen_subset t.state ω l
    have hbound := T.voltage_loss_one_block full hf patch loc htail hhead hweight t.state h.2
      (recordMass obs ref) (recordMass_nonneg obs ref) (recordMass_sum obs ref) n hmass
    apply le_trans _ hbound
    unfold weightedMean
    apply Finset.sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (recordMass_nonneg obs ref ω)
    let next := (T.stopAt target).trace.run t.state ω (n + 1)
    change (if (T.lossStep level n t ω).alive then (1 : ℝ) else 0) ≤ _
    unfold lossStep
    rw [ite_eq_left h]
    change (if decide (G.arrive next.dart ∈ target) then (1 : ℝ) else 0) ≤ _
    by_cases hs : G.arrive next.dart ∈ target
    · have hex : ∃ k ≤ n + 1, (loc (G.arrive (T.trace.run t.state ω k).dart)).variation f ≤
          (loc (G.arrive t.state.dart)).variation f - 3 := by
        by_contra hn
        have hnone (j : ℕ) (hj : j ≤ n + 1) : G.arrive (T.trace.run t.state ω j).dart ∉ target :=
          fun ht => hn ⟨j, hj, (Finset.mem_filter.mp ht).2⟩
        have hr := T.stopAt_run_eq_until target t.state ω (n + 1) (fun j hj => hnone j hj.le)
        exact hnone (n + 1) le_rfl (by simpa [next, hr] using hs)
      simp [hs, eventWeight, hex]
    · simp [hs, eventWeight]
      split <;> norm_num
  · have hzero : weightedMean (recordMass obs ref)
        (fun ω => if (T.lossStep level n t ω).alive then (1 : ℝ) else 0) = 0 := by
      simp [lossStep, h, weightedMean]
    rw [hzero]
    split <;> norm_num

theorem lossRun_initial_seen_subset (level : V → ℝ) (n : ℕ)
    (s : LossRecord V E) (ω : V → Fin 3) (k : ℕ) :
    s.state.seen ⊆ (T.lossRun level n s ω k).state.seen := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact ih.trans (T.lossStep_seen_subset level n _ ω)

/-- Recombining the stopped observation fibers gives an exponential
bound under any normalized density determined by the initial record. -/
theorem lossRun_alive_tail [Fintype F] (full : Graph W F) {f : W → ℝ}
    (hf : UnitVoltageBounds full f) (patch : E ↪ F) (loc : V → Endpoint W)
    (htail : ∀ e, (full (patch e)).tail = loc (G.tail e))
    (hhead : ∀ e, (full (patch e)).head = loc (G.head e))
    (hweight : ∀ e, (full (patch e)).weight = 1)
    (n : ℕ) (s : LossRecord V E) (k : ℕ) (m : (V → Fin 3) → ℝ)
    (hm : ∀ ω, 0 ≤ m ω) (htotal : ∑ ω, m ω = 1)
    (hinit : (StoppedSet.fixed s.state.seen).Determines m) :
    let level := fun v => (loc v).variation f
    weightedMean m (T.aliveScore level n s k) ≤ (1 / 3 : ℝ) ^ k := by
  let level := fun v => (loc v).variation f
  let p (j : ℕ) := weightedMean m (T.aliveScore level n s j)
  change p k ≤ _
  apply loss_block_tail p _ _ k
  · unfold p weightedMean aliveScore
    by_cases h : s.alive = true <;> simp [lossRun, h, htotal]
  · intro j
    let obs := T.lossObservation level n s j
    have hm' : obs.Determines m := by
      intro x y h
      exact hinit (h.mono (T.lossRun_initial_seen_subset level n s x j))
    have hd : obs.Determines (fun ω => m ω * T.aliveScore level n s j ω / 3) := by
      intro x y h
      dsimp only
      rw [hm' h, T.aliveScore_determined level n s j h]
    have hs := sum_le_of_recordMean_le obs
      (fun ω => m ω * T.aliveScore level n s (j + 1) ω)
      (fun ω => m ω * T.aliveScore level n s j ω / 3) hd (fun ref => by
        rw [weightedMean_recordMass_mul obs ref m _ hm']
        exact (mul_le_mul_of_nonneg_left
          (T.lossStep_recordMean_le full hf patch loc htail hhead hweight n s j ref) (hm ref)).trans_eq
          (by ring))
    unfold p weightedMean
    rwa [← Finset.sum_div] at hs

private theorem lossRun_add (level : V → ℝ) (n : ℕ) (s : LossRecord V E)
    (ω : V → Fin 3) (j k : ℕ) :
    T.lossRun level n s ω (j + k) = T.lossRun level n (T.lossRun level n s ω j) ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change T.lossStep level n (T.lossRun level n s ω (j + k)) ω = _
    rw [ih]
    rfl

omit [Fintype V] in
theorem stopAt_run_first (target : Finset V) (s : TraceNetwork.State V (Incidence E))
    (ω : V → Fin 3) {j N : ℕ} (hj : j ≤ N)
    (hh : G.arrive (T.trace.run s ω j).dart ∈ target)
    (hp : ∀ k < j, G.arrive (T.trace.run s ω k).dart ∉ target) :
    (T.stopAt target).trace.run s ω N = T.trace.run s ω j := by
  have he := T.stopAt_run_eq_until target s ω j hp
  have hn : (T.stopAt target).trace.freshHead (T.trace.run s ω j) = none := by
    simp [TraceNetwork.freshHead, stopAt, hh]
  rw [show N = j + (N - j) by omega, TraceNetwork.run_add, he,
    TraceNetwork.run_of_no_fresh _ _ _ hn]

/-- A drop of four units per block on the physical trace implies that
all corresponding three-unit tests succeed. Overshoot costs at most
one unit because every ordinary wire has a voltage step at most one. -/
theorem lossRun_alive_of_drop (level : V → ℝ) (ω : V → Fin 3) (n : ℕ)
    (hstep : ∀ s, |level (G.arrive (T.trace.step s ω).dart) - level (G.arrive s.dart)| ≤ 1)
    (k : ℕ) (s : TraceNetwork.State V (Incidence E)) {j : ℕ} (hj : j ≤ n + 1)
    (hdrop : 4 * k ≤ level (G.arrive s.dart) - level (G.arrive (T.trace.run s ω j).dart)) :
    (T.lossRun level n ⟨s, true⟩ ω k).alive = true := by
  induction k generalizing s j with
  | zero => rfl
  | succ k ih =>
    let target := lossTarget level (G.arrive s.dart)
    have h₀ : G.arrive s.dart ∉ target := by
      simp only [target, lossTarget, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    have hfresh : T.trace.freshHead s = some (G.arrive s.dart) := by
      cases hf : T.trace.freshHead s with
      | none =>
        rw [TraceNetwork.run_of_no_fresh _ _ _ hf] at hdrop
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        push_cast at hdrop
        linarith
      | some v => rw [T.head_vertex _ _ (T.fresh_head_is_head hf)]
    have hex : ∃ l ≤ j, G.arrive (T.trace.run s ω l).dart ∈ target := by
      refine ⟨j, le_rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      push_cast at hdrop
      linarith
    let l := Nat.find hex
    have hl := Nat.find_spec hex
    have hmin (i : ℕ) (hi : i < l) : G.arrive (T.trace.run s ω i).dart ∉ target :=
      fun h => Nat.find_min hex hi ⟨hi.le.trans hl.1, h⟩
    have hl₀ : 0 < l := by
      by_contra h
      have hz : l = 0 := by omega
      have hh := hl.2
      change G.arrive (T.trace.run s ω l).dart ∈ target at hh
      rw [hz] at hh
      exact h₀ hh
    let t := T.trace.run s ω l
    have hnext : (T.stopAt target).trace.run s ω (n + 1) = t :=
      T.stopAt_run_first target s ω (hl.1.trans hj) hl.2 hmin
    have hover : level (G.arrive s.dart) - level (G.arrive t.dart) ≤ 4 := by
      have hl' : l - 1 < l := by omega
      have hbefore := hmin (l - 1) hl'
      have hbefore' : ¬level (G.arrive (T.trace.run s ω (l - 1)).dart) ≤
          level (G.arrive s.dart) - 3 := fun h =>
        hbefore (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hstep' := (abs_le.mp (hstep (T.trace.run s ω (l - 1)))).1
      change -(1 : ℝ) ≤ level (G.arrive (T.trace.run s ω (l - 1 + 1)).dart) -
        level (G.arrive (T.trace.run s ω (l - 1)).dart) at hstep'
      rw [show l - 1 + 1 = l by omega] at hstep'
      dsimp only [t]
      linarith
    have hrest : T.trace.run t ω (j - l) = T.trace.run s ω j := by
      rw [← TraceNetwork.run_add, show l + (j - l) = j by omega]
    have hdrop' : 4 * k ≤ level (G.arrive t.dart) - level (G.arrive (T.trace.run t ω (j - l)).dart) := by
      rw [hrest]
      push_cast at hdrop
      linarith only [hdrop, hover]
    have hs1 : T.lossRun level n ⟨s, true⟩ ω 1 = ⟨t, true⟩ := by
      change T.lossStep level n ⟨s, true⟩ ω = _
      unfold lossStep
      rw [ite_eq_left ⟨rfl, hfresh⟩]
      change (⟨(T.stopAt target).trace.run s ω (n + 1),
        decide (G.arrive ((T.stopAt target).trace.run s ω (n + 1)).dart ∈ target)⟩ : LossRecord V E) = _
      rw [hnext, decide_eq_true hl.2]
    rw [show k + 1 = 1 + k by omega, T.lossRun_add, hs1]
    exact ih t (by omega) hdrop'

omit [Fintype V] in
/-- An ordinary step of a two-point or ground unit-current potential
has magnitude at most one. -/
theorem patch_trace_step_abs_le_one [Fintype F] (full : Graph W F) {f : W → ℝ}
    (hf : UnitVoltageBounds full f) (patch : E ↪ F) (loc : V → Endpoint W)
    (htail : ∀ e, (full (patch e)).tail = loc (G.tail e))
    (hhead : ∀ e, (full (patch e)).head = loc (G.head e))
    (hweight : ∀ e, (full (patch e)).weight = 1)
    (s : TraceNetwork.State V (Incidence E)) (ω : V → Fin 3) :
    |(loc (G.arrive (T.trace.step s ω).dart)).variation f -
      (loc (G.arrive s.dart)).variation f| ≤ 1 := by
  cases hh : T.trace.freshHead s with
  | none => simp [TraceNetwork.step, TraceNetwork.advance, hh]
  | some v =>
    let c := chosenColor (fun _ => T.trace.freshHead s) ω
    let d := T.trace.forward s.dart c
    have hhead' := T.fresh_head_is_head hh
    have hdep : G.depart d = v := ((T.forward_range s.dart v hhead' d).1 ⟨c, rfl⟩).1
    have hav := T.head_vertex s.dart v hhead'
    have h := hf.wire_current_le (patch d.1)
    rw [hweight, one_mul, Wire.drop, htail, hhead] at h
    have hd : (T.trace.step s ω).dart = d := by
      simp [TraceNetwork.step, TraceNetwork.advance, hh, d, c, chosenColor]
    rw [hd]
    rw [hav, ← hdep]
    cases hb : d.2
    · simpa [depart, arrive, reverseDart, hb, abs_sub_comm] using h
    · simpa [depart, arrive, reverseDart, hb] using h

/-- Exponential voltage-loss tail on the concrete fresh traversal.
The initial observation can be any fixed stopped record retained in
the starting state. -/
theorem voltage_loss_tail [Fintype F] (full : Graph W F) {f : W → ℝ}
    (hf : UnitVoltageBounds full f) (patch : E ↪ F) (loc : V → Endpoint W)
    (htail : ∀ e, (full (patch e)).tail = loc (G.tail e))
    (hhead : ∀ e, (full (patch e)).head = loc (G.head e))
    (hweight : ∀ e, (full (patch e)).weight = 1)
    (n k : ℕ) (s : TraceNetwork.State V (Incidence E))
    (m : (V → Fin 3) → ℝ) (hm : ∀ ω, 0 ≤ m ω) (htotal : ∑ ω, m ω = 1)
    (hinit : (StoppedSet.fixed s.seen).Determines m) :
    weightedMean m (fun ω => eventWeight (∃ j ≤ n + 1,
      4 * k ≤ (loc (G.arrive s.dart)).variation f -
        (loc (G.arrive (T.trace.run s ω j).dart)).variation f) 1) ≤ (1 / 3 : ℝ) ^ k := by
  classical
  let level := fun v => (loc v).variation f
  apply le_trans _ (T.lossRun_alive_tail full hf patch loc htail hhead hweight n ⟨s, true⟩ k
    m hm htotal hinit)
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (hm ω)
  dsimp only [eventWeight, aliveScore]
  split
  · rename_i hh
    obtain ⟨j, hj, hd⟩ := hh
    rw [ite_eq_left (T.lossRun_alive_of_drop level ω n
      (fun s => T.patch_trace_step_abs_le_one full hf patch loc htail hhead hweight s ω) k s hj hd)]
  · split <;> norm_num

/-- A frozen prior stopped record gives the exact finite law for
restarting a traversal at a state retaining all its observed colors. -/
theorem voltage_loss_tail_on_record [Fintype F] (full : Graph W F) {f : W → ℝ}
    (hf : UnitVoltageBounds full f) (patch : E ↪ F) (loc : V → Endpoint W)
    (htail : ∀ e, (full (patch e)).tail = loc (G.tail e))
    (hhead : ∀ e, (full (patch e)).head = loc (G.head e))
    (hweight : ∀ e, (full (patch e)).weight = 1)
    (n k : ℕ) (s : TraceNetwork.State V (Incidence E))
    (S : StoppedSet (fun _ : V => Fin 3)) (ref : V → Fin 3) (hkeep : S.sites ref ⊆ s.seen) :
    weightedMean (recordMass S ref) (fun ω => eventWeight (∃ j ≤ n + 1,
      4 * k ≤ (loc (G.arrive s.dart)).variation f -
        (loc (G.arrive (T.trace.run s ω j).dart)).variation f) 1) ≤ (1 / 3 : ℝ) ^ k :=
  T.voltage_loss_tail full hf patch loc htail hhead hweight n k s
    (recordMass S ref) (recordMass_nonneg S ref) (recordMass_sum S ref)
    (recordMass_determined S (StoppedSet.fixed s.seen) ref (fun _ => hkeep))

end Exterior.PortTrace
end Lorentz.Network
