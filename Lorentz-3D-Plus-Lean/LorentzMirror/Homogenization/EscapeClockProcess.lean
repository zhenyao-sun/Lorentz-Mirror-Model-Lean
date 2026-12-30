import LorentzMirror.Homogenization.PhysicalClockLaw
import LorentzMirror.Homogenization.PhysicalPalm
import LorentzMirror.Homogenization.TwoClocks

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- The two positive physical clock distances, in elementary bond
crossings. A missing cut is recorded by zero. -/
noncomputable def physicalClockDistance (ω : Environment d) (a : State d)
    (cut : PhysicalBond d → Bool) (past : Bool) : ℕ :=
  let time (k : ℕ) : ℤ := if past then -((k : ℤ) + 1) else (k : ℤ) + 1
  if h : ∃ k, cut (physicalBond (stateAtInt ω a (time k))) = true then Nat.find h + 1 else 0

theorem physicalClockDistance_eq_of_first (ω : Environment d) (a : State d)
    (cut : PhysicalBond d → Bool) (past : Bool) (m : ℕ)
    (hHit : cut (physicalBond (stateAtInt ω a
      (if past then -((m : ℤ) + 1) else (m : ℤ) + 1))) = true)
    (hPrev : ∀ k < m, cut (physicalBond (stateAtInt ω a
      (if past then -((k : ℤ) + 1) else (k : ℤ) + 1))) = false) :
    physicalClockDistance ω a cut past = m + 1 := by
  have h : ∃ k : ℕ, cut (physicalBond (stateAtInt ω a
      (if past then -((k : ℤ) + 1) else (k : ℤ) + 1))) = true := ⟨m,hHit⟩
  have hm : Nat.find h = m := by
    apply le_antisymm (Nat.find_min' h hHit)
    by_contra! ht
    have hf := hPrev _ ht
    have hc := Nat.find_spec h
    rw [hc] at hf
    cases hf
  unfold physicalClockDistance
  rw [dite_eq_left h,hm]

theorem twoClockEvent_distances (ω : Environment d) (a : State d)
    (cut : PhysicalBond d → Bool) (m n : ℕ) (h : cut ∈ twoClockEvent ω a m n) :
    physicalClockDistance ω a cut true = m + 1 ∧
      physicalClockDistance ω a cut false = n + 1 := by
  obtain ⟨_,hp,hf,hp',hf'⟩ := h
  exact ⟨physicalClockDistance_eq_of_first ω a cut true m hp' hp,
    physicalClockDistance_eq_of_first ω a cut false n hf' hf⟩

theorem physicalClockDistance_first_of_eq (ω : Environment d) (a : State d)
    (cut : PhysicalBond d → Bool) (past : Bool) (m : ℕ)
    (h : physicalClockDistance ω a cut past = m + 1) :
    cut (physicalBond (stateAtInt ω a
      (if past then -((m : ℤ) + 1) else (m : ℤ) + 1))) = true ∧
    ∀ k < m, cut (physicalBond (stateAtInt ω a
      (if past then -((k : ℤ) + 1) else (k : ℤ) + 1))) = false := by
  let t (k : ℕ) : ℤ := if past then -((k : ℤ) + 1) else (k : ℤ) + 1
  let Q (k : ℕ) := cut (physicalBond (stateAtInt ω a (t k))) = true
  have he : ∃ k, Q k := by
    by_contra hn
    change (if hh : ∃ k, Q k then Nat.find hh + 1 else 0) = m + 1 at h
    rw [dite_eq_right hn] at h
    omega
  change (if hh : ∃ k, Q k then Nat.find hh + 1 else 0) = m + 1 at h
  rw [dite_eq_left he] at h
  have hm : Nat.find he = m := by omega
  refine ⟨hm ▸ Nat.find_spec he, fun k hk => ?_⟩
  change cut (physicalBond (stateAtInt ω a (t k))) = false
  cases hc : cut (physicalBond (stateAtInt ω a (t k))) with
  | false => rfl
  | true =>
    have hle := Nat.find_min' he hc
    omega

/-- For a fixed escaping orbit at positive rate, each actual clock
has a first cut almost surely. This includes both disjoint past and
future portions of the two-sided trajectory. -/
theorem ae_physicalClockDistance_pos (ω : Environment d) (a : State d)
    (ha : Nonreturning ω a) (rate : I) (hr : 0 < (rate : ℝ)) :
    ∀ᵐ c ∂latticeCutLaw d rate, ∀ past, 0 < physicalClockDistance ω a c past := by
  filter_upwards [every_nonreturning_orbit_cut_ae ω rate hr] with c hc past
  have h : ∃ k : ℕ, c (physicalBond (stateAtInt ω a
      (if past then -((k : ℤ) + 1) else (k : ℤ) + 1))) = true := by
    cases past with
    | false =>
      obtain ⟨n,hpos,hn⟩ := (hc a ha).1 1
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact ⟨k,by simpa using hn⟩
    | true =>
      obtain ⟨n,hpos,hn⟩ := (hc a ha).2 1
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact ⟨k,by simpa using hn⟩
  unfold physicalClockDistance
  rw [dite_eq_left h]
  omega

/-- Exact independent geometric atom masses under the original
fixed-direction escape law with a root cut. Every frozen measurable
event retains the corresponding escape-law weight. -/
theorem escapedStateCut_twoClock_frozen_atom (a : State d) (p : ℝ) (rate : I)
    (hr : 0 < (rate : ℝ)) (he : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (S : Set (Environment d)) (hS : MeasurableSet S) (m n : ℕ) :
    ProbabilityTheory.cond (cutSampleLaw d p rate) (escapingCutRoot a)
      {z | z.1 ∈ S ∧ z.2 ∈ twoClockEvent z.1 a m n} =
      ProbabilityTheory.cond (environmentLaw d p) {ω | Nonreturning ω a} S * ((ENNReal.ofReal (1 - (rate : ℝ)))^m * ENNReal.ofReal (rate : ℝ)) *
        ((ENNReal.ofReal (1 - (rate : ℝ)))^n * ENNReal.ofReal (rate : ℝ)) := by
  let μ := environmentLaw d p
  let l := ENNReal.ofReal (rate : ℝ)
  let q := ENNReal.ofReal (1 - (rate : ℝ))
  let E := {ω | Nonreturning ω a}
  have hcut : cutSampleLaw d p rate (escapingCutRoot a) = μ E * l := by
    exact escapingCutRoot_weight p rate a
  have hset : escapingCutRoot a ∩ {z : CutSampleSpace d |
      z.1 ∈ S ∧ z.2 ∈ twoClockEvent z.1 a m n} =
      {z | z.1 ∈ E ∩ S ∧ z.2 ∈ twoClockEvent z.1 a m n} := by
    ext z
    simp [escapingCutRoot,twoClockEvent,E]
    tauto
  rw [ProbabilityTheory.cond_apply (measurableSet_escapingCutRoot a), hcut,hset,
    twoClockEvent_frozen_joint p rate a m n ((measurableSet_nonreturning a).inter hS)
      (fun _ h => h.1), ProbabilityTheory.cond_apply (measurableSet_nonreturning a)]
  change (μ E * l)⁻¹ * (μ (E ∩ S) * (q^(m+n) * l^3)) =
    (μ E)⁻¹ * μ (E ∩ S) * (q^m * l) * (q^n * l)
  have h₀ : l ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have htop : l ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_inv (Or.inl he) (Or.inl (measure_ne_top μ E)),pow_add,show l^3 = l*l*l by ring]
  calc
    _ = (l * l⁻¹) * ((μ E)⁻¹ * μ (E ∩ S) * (q^m * l) * (q^n * l)) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel h₀ htop,one_mul]

/-- The same product law is stated directly for the two positive
first-cut distance random variables. -/
theorem escapedStateCut_distances_frozen_atom (a : State d) (p : ℝ) (rate : I)
    (hr : 0 < (rate : ℝ)) (he : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (S : Set (Environment d)) (hS : MeasurableSet S) (m n : ℕ) :
    ProbabilityTheory.cond (cutSampleLaw d p rate) (escapingCutRoot a)
      {z | z.1 ∈ S ∧ physicalClockDistance z.1 a z.2 true = m + 1 ∧
        physicalClockDistance z.1 a z.2 false = n + 1} =
      ProbabilityTheory.cond (environmentLaw d p) {ω | Nonreturning ω a} S * ((ENNReal.ofReal (1 - (rate : ℝ)))^m * ENNReal.ofReal (rate : ℝ)) *
        ((ENNReal.ofReal (1 - (rate : ℝ)))^n * ENNReal.ofReal (rate : ℝ)) := by
  rw [← escapedStateCut_twoClock_frozen_atom a p rate hr he S hS m n]
  rw [ProbabilityTheory.cond_apply (measurableSet_escapingCutRoot a),
    ProbabilityTheory.cond_apply (measurableSet_escapingCutRoot a)]
  congr 2
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz,hS,hp,hf⟩
    obtain ⟨hp',hp⟩ := physicalClockDistance_first_of_eq z.1 a z.2 true m hp
    obtain ⟨hf',hf⟩ := physicalClockDistance_first_of_eq z.1 a z.2 false n hf
    exact ⟨hz,hS,hz.2,hp,hf,hp',hf'⟩
  · rintro ⟨hz,hS,h⟩
    exact ⟨hz,hS,twoClockEvent_distances z.1 a z.2 m n h⟩

theorem escapedRootCut_twoClock_frozen_atom (hd : 0 < d) (p : ℝ) (rate : I)
    (hr : 0 < (rate : ℝ)) (he : environmentLaw d p (escapeEvent hd) ≠ 0)
    (S : Set (Environment d)) (hS : MeasurableSet S) (m n : ℕ) :
    ProbabilityTheory.cond (cutSampleLaw d p rate) (escapingCutRoot (root hd))
      {z | z.1 ∈ S ∧ z.2 ∈ twoClockEvent z.1 (root hd) m n} =
      escapeLaw p hd S * ((ENNReal.ofReal (1 - (rate : ℝ)))^m * ENNReal.ofReal (rate : ℝ)) *
        ((ENNReal.ofReal (1 - (rate : ℝ)))^n * ENNReal.ofReal (rate : ℝ)) :=
  escapedStateCut_twoClock_frozen_atom (root hd) p rate hr he S hS m n

/-- The same product law is stated directly for the two positive
first-cut distance random variables. -/
theorem escapedRootCut_distances_frozen_atom (hd : 0 < d) (p : ℝ) (rate : I)
    (hr : 0 < (rate : ℝ)) (he : environmentLaw d p (escapeEvent hd) ≠ 0)
    (S : Set (Environment d)) (hS : MeasurableSet S) (m n : ℕ) :
    ProbabilityTheory.cond (cutSampleLaw d p rate) (escapingCutRoot (root hd))
      {z | z.1 ∈ S ∧ physicalClockDistance z.1 (root hd) z.2 true = m + 1 ∧
        physicalClockDistance z.1 (root hd) z.2 false = n + 1} =
      escapeLaw p hd S * ((ENNReal.ofReal (1 - (rate : ℝ)))^m * ENNReal.ofReal (rate : ℝ)) *
        ((ENNReal.ofReal (1 - (rate : ℝ)))^n * ENNReal.ofReal (rate : ℝ)) :=
  escapedStateCut_distances_frozen_atom (root hd) p rate hr he S hS m n

/-- The two spatial phase parametrizations in the clock argument
give the identical physical multiplier. -/
theorem physicalClock_phase_scale (p s N : ℝ) (hs : 0 < s) (hN : 0 < N) :
    Real.sqrt (s / N) * Real.sqrt (p / s) = Real.sqrt (p / N) := by
  rw [← Real.sqrt_mul (div_nonneg hs.le hN.le)]
  congr 1
  field_simp

end LorentzMirror.Homogenization
