module

public import Lorentz.NetworkVoltageTail

@[expose] public section

namespace Lorentz.Network.Exterior.PortTrace

open Lorentz.Network Lorentz.Adaptive

variable [Fintype V] [DecidableEq V] [Fintype E] [Fintype F] {G : Exterior V E}
    (T : G.PortTrace) (full : Graph W F) (patch : E ↪ F) (loc : V → W)
    (htail : ∀ e, (full (patch e)).tail = .free (loc (G.tail e)))
    (hhead : ∀ e, (full (patch e)).head = .free (loc (G.head e)))
    (hweight : ∀ e, (full (patch e)).weight = 1)

include htail hhead hweight

theorem ground_drop_tail (s : TraceNetwork.State V (Incidence E))
    {f : W → ℝ} (hf : IsResponse full (fun g => g (loc (G.arrive s.dart))) f)
    (n k : ℕ) (m : (V → Fin 3) → ℝ)
    (hm : ∀ ω, 0 ≤ m ω) (htotal : ∑ ω, m ω = 1)
    (hinit : (StoppedSet.fixed s.seen).Determines m) :
    weightedMean m (fun ω => eventWeight (∃ j ≤ n + 1,
      4 * k ≤ f (loc (G.arrive s.dart)) - f (loc (G.arrive (T.trace.run s ω j).dart))) 1)
      ≤ (1 / 3 : ℝ) ^ k :=
  T.voltage_loss_tail full (groundResponse_voltageBounds hf) patch (Endpoint.free ∘ loc)
    htail hhead hweight n k s m hm htotal hinit

variable [Fintype W]

/-- Stop before the first pairing at a distant vertex. A later visit
within the inner resistance ball forces a voltage loss of at least
the gap between the two radii. The unit current is selected separately
on each exact stopped record. -/
theorem resistance_excursion_return_tail (hG : IsGrounded full)
    (s : TraceNetwork.State V (Incidence E)) (n k : ℕ) {inner outer : ℝ}
    (hgap : 4 * k ≤ outer - inner)
    (m : (V → Fin 3) → ℝ) (hm : ∀ ω, 0 ≤ m ω) (htotal : ∑ ω, m ω = 1)
    (hinit : (StoppedSet.fixed s.seen).Determines m) :
    let x := loc (G.arrive s.dart)
    let R := effectiveResistance full hG
    weightedMean m (fun ω => eventWeight (∃ i j, i ≤ j ∧ j ≤ n + 1 ∧
      outer ≤ R (loc (G.arrive (T.trace.run s ω i).dart)) x ∧
      R (loc (G.arrive (T.trace.run s ω j).dart)) x ≤ inner) 1) ≤ (1 / 3 : ℝ) ^ k := by
  classical
  let x := loc (G.arrive s.dart)
  let R := effectiveResistance full hG
  let position (t : TraceNetwork.State V (Incidence E)) := loc (G.arrive t.dart)
  let far := Finset.univ.filter (fun v => outer ≤ R (loc v) x)
  let stop := T.stopAt far
  let obs := stop.trace.observation s (n + 1)
  let r : ℝ := (1 / 3 : ℝ) ^ k
  let excursion (ω : V → Fin 3) := ∃ i j, i ≤ j ∧ j ≤ n + 1 ∧
    outer ≤ R (position (T.trace.run s ω i)) x ∧
    R (position (T.trace.run s ω j)) x ≤ inner
  let score (ω : V → Fin 3) := eventWeight (excursion ω) 1
  have hm' : obs.Determines m := by
    intro ref ω h
    exact hinit (h.mono (stop.trace.initial_seen_subset s ref (n + 1)))
  have hfiber (ref : V → Fin 3) : weightedMean (recordMass obs ref) score ≤ r := by
    let t := stop.trace.run s ref (n + 1)
    let y := position t
    let f := unitVoltage full hG y x
    have hf := unitVoltage_isUnitCurrent full hG y x
    have hbound := T.voltage_loss_tail_on_record full hf.voltageBounds patch (Endpoint.free ∘ loc)
      htail hhead hweight n k t obs ref (Finset.Subset.refl _)
    apply le_trans _ hbound
    unfold weightedMean
    apply Finset.sum_le_sum
    intro ω _
    by_cases hω : ω ∈ recordFiber obs ref
    · apply mul_le_mul_of_nonneg_left _ (recordMass_nonneg obs ref ω)
      by_cases he : excursion ω
      · obtain ⟨i, j, hij, hj, hout, hin⟩ := he
        have hex : ∃ l ≤ i, G.arrive (T.trace.run s ω l).dart ∈ far :=
          ⟨i, le_rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩⟩
        let l := Nat.find hex
        have hl := Nat.find_spec hex
        have hmin (a : ℕ) (ha : a < l) : G.arrive (T.trace.run s ω a).dart ∉ far :=
          fun hh => Nat.find_min hex ha ⟨ha.le.trans hl.1, hh⟩
        have hfirst := T.stopAt_run_first far s ω (hl.1.trans (hij.trans hj)) hl.2 hmin
        have hrecord := stop.trace.run_agree s (n + 1) ((mem_recordFiber obs ref ω).mp hω)
        have ht : t = T.trace.run s ω l := hrecord.trans hfirst
        have hrest : T.trace.run t ω (j - l) = T.trace.run s ω j := by
          rw [ht, ← TraceNetwork.run_add, show l + (j - l) = j by omega]
        have hy : outer ≤ R y x := by
          rw [show y = position (T.trace.run s ω l) from congrArg position ht]
          exact (Finset.mem_filter.mp hl.2).2
        let b := position (T.trace.run s ω j)
        have hb : f b - f x ≤ R b x :=
          hf.transfer_drop_le_resistance hG (unitVoltage_isUnitCurrent full hG b x)
        have hy' : R y x = f y - f x := hf.energy_eq
        have hd : 4 * k ≤ f y - f b := by linarith only [hgap, hy, hy', hb, hin]
        have hhit : ∃ a ≤ n + 1, 4 * k ≤ f (position t) - f (position (T.trace.run t ω a)) := by
          refine ⟨j - l, by omega, ?_⟩
          rw [hrest]
          exact hd
        change eventWeight (excursion ω) 1 ≤ eventWeight
          (∃ a ≤ n + 1, 4 * k ≤ f (position t) - f (position (T.trace.run t ω a))) 1
        simp [eventWeight, hhit]
        split <;> norm_num
      · simp [score, eventWeight, he]
        split <;> norm_num
    · simp [recordMass, hω]
  have hs := sum_le_of_recordMean_le obs (fun ω => m ω * score ω) (fun ω => m ω * r)
    (fun _ _ h => congrArg (fun u => u * r) (hm' h)) (fun ref => by
      rw [weightedMean_recordMass_mul obs ref m _ hm']
      exact mul_le_mul_of_nonneg_left (hfiber ref) (hm ref))
  change weightedMean m score ≤ r
  unfold weightedMean
  simpa only [← Finset.sum_mul, htotal, one_mul] using hs

omit [Fintype V] [DecidableEq V] [Fintype E] htail hhead hweight in
theorem effectiveResistance_symm_local (hG : IsGrounded full) (a b : W) :
    effectiveResistance full hG a b = effectiveResistance full hG b a := by
  have ha := unitVoltage_isUnitCurrent full hG a b
  have hb := unitVoltage_isUnitCurrent full hG b a
  unfold effectiveResistance
  rw [ha.energy_eq, hb.energy_eq]
  linarith only [ha.reciprocity hb]

omit htail hhead hweight in
/-- Test a full exploration from one fixed start for either type of
large response. No endpoint or selected arc enters this event. -/
def largeIncidenceEvent (hG : IsGrounded full) (s : TraceNetwork.State V (Incidence E))
    (n : ℕ) (z : ℝ) (f : W → ℝ) (ω : V → Fin 3) : Prop :=
  let x := loc (G.arrive s.dart)
  let pos := fun j => loc (G.arrive (T.trace.run s ω j).dart)
  let R := effectiveResistance full hG
  (∃ i j, i ≤ j ∧ j ≤ n + 1 ∧ z / 64 ≤ R (pos i) x ∧ R (pos j) x ≤ z / 128) ∨
    ∃ j ≤ n + 1, z / 512 ≤ f x - f (pos j)

omit [Fintype V] htail hhead hweight in
theorem incidenceBinEvent_imp_largeIncidenceEvent (hG : IsGrounded full)
    (s : TraceNetwork.State V (Incidence E)) (n : ℕ) (z Y : ℝ)
    (last : ℕ) (hlast : last ≤ n + 1) (f : W → ℝ) (ω : V → Fin 3) :
    let x := loc (G.arrive s.dart)
    let pos := fun j => loc (G.arrive (T.trace.run s ω j).dart)
    let R := effectiveResistance full hG
    incidenceBinEvent {y | ∃ i ≤ last, pos i = y} R x z Y (R x (pos last))
      (f x - f (pos last)) → T.largeIncidenceEvent full loc hG s n z f ω := by
  dsimp only
  let x := loc (G.arrive s.dart)
  let pos := fun j => loc (G.arrive (T.trace.run s ω j).dart)
  intro h
  rcases h with ⟨_, hr, y, ⟨i, hi, hiy⟩, hh⟩ | hg
  · left
    refine ⟨i, last, hi, hlast, ?_, ?_⟩
    · change z / 64 ≤ effectiveResistance full hG (pos i) x
      change pos i = y at hiy
      rwa [effectiveResistance_symm_local full hG (pos i) x, hiy]
    · change effectiveResistance full hG (pos last) x ≤ z / 128
      rwa [effectiveResistance_symm_local full hG (pos last) x]
  · exact Or.inr ⟨last, hlast, hg⟩

/-- The bound for the union event belongs to the fixed start, even when
a selection rule chooses an endpoint after seeing the whole trace. -/
theorem incidence_bin_tail (hG : IsGrounded full) (s : TraceNetwork.State V (Incidence E))
    (n k : ℕ) (z : ℝ) (hk : 4 * k ≤ z / 512)
    (f : W → ℝ) (hf : IsResponse full (fun g => g (loc (G.arrive s.dart))) f)
    (m : (V → Fin 3) → ℝ) (hm : ∀ ω, 0 ≤ m ω) (htotal : ∑ ω, m ω = 1)
    (hinit : (StoppedSet.fixed s.seen).Determines m) :
    weightedMean m (fun ω => eventWeight (T.largeIncidenceEvent full loc hG s n z f ω) 1) ≤
      2 * (1 / 3 : ℝ) ^ k := by
  classical
  let x := loc (G.arrive s.dart)
  let pos := fun ω i => loc (G.arrive (T.trace.run s ω i).dart)
  let R := effectiveResistance full hG
  have hz : 0 ≤ z := by nlinarith only [hk, Nat.cast_nonneg (α := ℝ) k]
  have hgap : 4 * k ≤ z / 64 - z / 128 := by linarith
  let A (ω : V → Fin 3) := ∃ i j, i ≤ j ∧ j ≤ n + 1 ∧
    z / 64 ≤ R (pos ω i) x ∧ R (pos ω j) x ≤ z / 128
  let B (ω : V → Fin 3) := ∃ j ≤ n + 1, 4 * k ≤ f x - f (pos ω j)
  have hA := T.resistance_excursion_return_tail full patch loc htail hhead hweight
    hG s n k hgap m hm htotal hinit
  have hB := T.ground_drop_tail full patch loc htail hhead hweight s hf n k m hm htotal hinit
  calc
    _ ≤ weightedMean m (fun ω => eventWeight (A ω) 1 + eventWeight (B ω) 1) := by
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hm ω)
      dsimp only [eventWeight]
      split
      · rename_i h
        rcases h with ha | ⟨j, hj, hd⟩
        · rw [ite_eq_left (show A ω from ha)]
          split <;> norm_num
        · rw [ite_eq_left (show B ω from ⟨j, hj, hk.trans hd⟩)]
          split <;> norm_num
      · split <;> split <;> norm_num
    _ = weightedMean m (fun ω => eventWeight (A ω) 1) +
        weightedMean m (fun ω => eventWeight (B ω) 1) := by
      simp only [weightedMean, mul_add, Finset.sum_add_distrib]
    _ ≤ _ := by linarith only [hA, hB]

omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype F] [Fintype W] htail hhead hweight in
/-- The large dyadic bins have a summable probability bound uniformly
over all finite trace lengths and all numbers of occupied bins. -/
theorem dyadic_incidence_scale_sum (B : ℕ) :
    (∑ b : Fin B, (4 * (2048 * (2 : ℝ) ^ b.val)) *
      (2 * (1 / 3 : ℝ) ^ ((2 : ℕ) ^ b.val))) ≤ 32768 := by
  rw [Fin.sum_univ_eq_sum_range (fun b => (4 * (2048 * (2 : ℝ) ^ b)) *
    (2 * (1 / 3 : ℝ) ^ ((2 : ℕ) ^ b)))]
  have hgeom (n : ℕ) :
      (∑ b ∈ Finset.range n, (2 / 3 : ℝ) ^ b) = 3 * (1 - (2 / 3 : ℝ) ^ n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ b ∈ Finset.range B, (16384 / 3 : ℝ) * (2 / 3 : ℝ) ^ b := by
      apply Finset.sum_le_sum
      intro b _
      have hp : (1 / 3 : ℝ) ^ ((2 : ℕ) ^ b) ≤ (1 / 3 : ℝ) ^ (b + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) b.lt_two_pow_self
      calc
        _ ≤ (4 * (2048 * (2 : ℝ) ^ b)) * (2 * (1 / 3 : ℝ) ^ (b + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)
        _ = _ := by
          rw [pow_succ, show (2 / 3 : ℝ) = 2 * (1 / 3) by norm_num, mul_pow]
          ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, hgeom]
      have h : 0 ≤ (2 / 3 : ℝ) ^ B := by positivity
      nlinarith only [h]

/-- Sum the actual fixed-start dyadic event bounds. The caller assigns
each realized charge to its fixed start and supplies the pointwise
charge bound, for example by the two-output incidence inequality. -/
theorem weighted_dyadic_incidence_charges_le [Fintype I] (hG : IsGrounded full)
    (B n : ℕ) (start : I → TraceNetwork.State V (Incidence E))
    (f : I → W → ℝ) (hf : ∀ i, IsResponse full (fun g => g (loc (G.arrive (start i).dart))) (f i))
    (m : (V → Fin 3) → ℝ) (hm : ∀ ω, 0 ≤ m ω) (htotal : ∑ ω, m ω = 1)
    (hinit : ∀ i, (StoppedSet.fixed (start i).seen).Determines m)
    (cost : I → ℝ) (hc : ∀ i, 0 ≤ cost i) (charge : I → Fin B → (V → Fin 3) → ℝ) :
    let scale := fun b : Fin B => 2048 * (2 : ℝ) ^ b.val
    (∀ i b ω, charge i b ω ≤ (cost i * (4 * scale b)) *
      eventWeight (T.largeIncidenceEvent full loc hG (start i) n (scale b) (f i) ω) 1) →
    weightedMean m (fun ω => ∑ i, ∑ b, charge i b ω) ≤ 32768 * ∑ i, cost i := by
  classical
  dsimp only
  intro hcharge
  let scale := fun b : Fin B => 2048 * (2 : ℝ) ^ b.val
  let tail := fun b : Fin B => 2 * (1 / 3 : ℝ) ^ ((2 : ℕ) ^ b.val)
  let event := fun i b ω => T.largeIncidenceEvent full loc hG (start i) n (scale b) (f i) ω
  have hp i b : weightedMean m (fun ω => eventWeight (event i b ω) 1) ≤ tail b := by
    have hk : 4 * (((2 : ℕ) ^ b.val : ℕ) : ℝ) ≤ scale b / 512 := by
      push_cast
      dsimp [scale]
      linarith
    exact T.incidence_bin_tail full patch loc htail hhead hweight hG (start i) n
      (2 ^ b.val) (scale b) hk (f i) (hf i) m hm htotal (hinit i)
  have he := weighted_incidence_charges_le m hm cost hc (fun b => 4 * scale b) tail
    (fun _ => by positivity) (fun i b ω => decide (event i b ω)) charge
    (fun i b ω => by simpa only [decide_eq_true_eq, eventWeight] using hcharge i b ω)
    (fun i b => by simpa only [decide_eq_true_eq, eventWeight] using hp i b)
  exact he.trans ((mul_le_mul_of_nonneg_left (dyadic_incidence_scale_sum B)
    (Finset.sum_nonneg fun i _ => hc i)).trans_eq (mul_comm _ _))

end Lorentz.Network.Exterior.PortTrace
