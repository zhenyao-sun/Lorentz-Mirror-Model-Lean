import LorentzMirror.Homogenization.TerminalObservables
import LorentzMirror.Homogenization.TerminalSurvival
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecificLimits.Normed

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

noncomputable def terminalTime (ω : Environment d) (kept : Set (PhysicalBond d))
    (a : State d) : ℕ :=
  ((terminalReadout ω kept a).map Prod.fst).getD 0

theorem measurable_infiniteTerminalTime (a : State d) :
    Measurable (fun z : CutSampleSpace d => terminalTime z.1 (infiniteKept z.2) a) := by
  letI : MeasurableSpace (Option (ℕ × State d)) := ⊤
  letI : MeasurableSingletonClass (Option (ℕ × State d)) := ⟨fun _ => trivial⟩
  exact (measurable_of_countable (fun z : Option (ℕ × State d) => (z.map Prod.fst).getD 0)).comp
    (measurable_infiniteTerminalReadout a)

theorem measurable_boxTerminalTime (a : State d) (V : Finset (Site d)) :
    Measurable (fun z : CutSampleSpace d =>
      terminalTime z.1 (keptBonds V (cutSet z.2)) a) := by
  letI : MeasurableSpace (Option (ℕ × State d)) := ⊤
  letI : MeasurableSingletonClass (Option (ℕ × State d)) := ⟨fun _ => trivial⟩
  exact (measurable_of_countable (fun z : Option (ℕ × State d) => (z.map Prod.fst).getD 0)).comp
    (measurable_boxTerminalReadout a V)

/-- Whenever the infinite physical-cut traversal has an exit, any finite
box's first exit occurs no later, since the box can only remove bonds. -/
theorem boxTerminalTime_le (ω : Environment d) (cut : PhysicalBond d → Bool)
    (V : Finset (Site d)) {a : State d} {n : ℕ}
    (hn : TerminalTraversal ω (infiniteKept cut) a n) :
    terminalTime ω (keptBonds V (cutSet cut)) a ≤ n := by
  unfold terminalTime
  cases h : terminalReadout ω (keptBonds V (cutSet cut)) a with
  | none => exact Nat.zero_le _
  | some z =>
    rcases z with ⟨m, b⟩
    have ht := terminalReadout_eq_some_iff.mp h |>.1
    change m ≤ n
    by_contra! he
    exact hn.exit (boxKept_subset_infinite cut V (ht.interior n hn.positive he))

/-- A positive mass at one stopped time is bounded by the same geometric
survival bound on the full product space. -/
theorem infiniteTerminalTime_atom_bound (p : ℝ) (rate : I) (a : State d) (N : ℕ) :
    cutSampleLaw d p rate {z | terminalTime z.1 (infiniteKept z.2) a = N + 1} ≤
      ENNReal.ofReal (rate : ℝ) * (ENNReal.ofReal (1 - (rate : ℝ))) ^ N := by
  have hm : MeasurableSet {z : CutSampleSpace d |
      terminalTime z.1 (infiniteKept z.2) a = N + 1} :=
    (measurable_infiniteTerminalTime a) (measurableSet_singleton (N + 1))
  unfold cutSampleLaw
  rw [Measure.prod_apply hm]
  have he (ω : Environment d) :
      Prod.mk ω ⁻¹' {z | terminalTime z.1 (infiniteKept z.2) a = N + 1} ⊆
        {c | c (physicalBond a) = true ∧
          ∀ k, 0 < k → k ≤ N → c (physicalBond (stateAt ω a k)) = false} := by
    intro c hc
    change terminalTime ω (infiniteKept c) a = N + 1 at hc
    unfold terminalTime at hc
    rcases h : terminalReadout ω (infiniteKept c) a with _ | ⟨j, b⟩
    · simp [h] at hc
    · have hJn : j = N + 1 := by simpa [h] using hc
      subst j
      have hT := (terminalReadout_eq_some_iff.mp h).1
      refine ⟨?_, fun k hk hkN => (physicalBond_mem_infiniteKept _ _).mp
        (hT.interior k hk (by omega))⟩
      have hcut := hT.entry
      simpa using hcut
  calc
    _ ≤ ∫⁻ _ : Environment d, ENNReal.ofReal (rate : ℝ) *
        (ENNReal.ofReal (1 - (rate : ℝ))) ^ N ∂environmentLaw d p :=
      lintegral_mono fun ω => (measure_mono (he ω)).trans (root_cut_survival_le ω a rate N)
    _ = _ := by simp

/-- At every fixed positive cut rate, the length of an infinite physical
cut piece has moments of every natural order. -/
theorem infiniteTerminalTime_integrable_pow (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (k : ℕ) :
    Integrable (fun z : CutSampleSpace d => (terminalTime z.1 (infiniteKept z.2) a + 1 : ℝ) ^ k)
      (cutSampleLaw d p rate) := by
  let μ := cutSampleLaw d p rate
  let T (z : CutSampleSpace d) := terminalTime z.1 (infiniteKept z.2) a
  let f (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ k
  have hf (n : ℕ) : 0 ≤ f n := by positivity
  have hTm : Measurable T := measurable_infiniteTerminalTime a
  letI : IsFiniteMeasure (μ.map T) := μ.isFiniteMeasure_map T
  have hm : Measurable (fun z => f (T z)) := (measurable_of_countable f).comp hTm
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all μ
    (fun z => hf (T z)))).mpr ?_⟩
  rw [← lintegral_map (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (f n))) hTm,
    lintegral_countable']
  rw [tsum_eq_zero_add' ENNReal.summable]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ.map T) {0})
  · let r : ℝ := 1 - (rate : ℝ) / 2
    have hr₀ : 0 < r := by dsimp [r]; linarith [rate.property.2]
    have hr₁ : r < 1 := by dsimp [r]; linarith
    have hq : (0 : ℝ) ≤ 1 - (rate : ℝ) := sub_nonneg.mpr rate.property.2
    have hqr : 1 - (rate : ℝ) ≤ r := by dsimp [r]; linarith
    let g (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ k * r ^ n
    have hgs : Summable g := by
      have h := summable_pow_mul_geometric_of_norm_lt_one k
        (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hr₀] using hr₁)
      have hshift := (summable_nat_add_iff 2).mpr h
      have he : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ k * r ^ (n + 2)) =
          fun n => g n * r ^ 2 := by
        funext n
        simp [g, pow_add, mul_assoc]
      rw [he] at hshift
      have hh := hshift.mul_right ((r ^ 2)⁻¹)
      simpa only [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr₀.ne'), mul_one] using hh
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n => ENNReal.ofReal (g n)) fun n => ?_) ?_
    · rw [Measure.map_apply hTm (measurableSet_singleton (n + 1))]
      have hA := infiniteTerminalTime_atom_bound p rate a n
      have hB : μ (T ⁻¹' {n + 1}) ≤ ENNReal.ofReal (r ^ n) := by
        refine hA.trans ?_
        rw [ENNReal.ofReal_pow hr₀.le]
        calc
          _ ≤ 1 * (ENNReal.ofReal (1 - (rate : ℝ))) ^ n := by
            exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal rate.property.2) _
          _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hqr) _
      rw [show f (n + 1) = ((n : ℝ) + 2) ^ k by simp [f]; ring_nf]
      calc
        _ ≤ ENNReal.ofReal (((n : ℝ) + 2) ^ k) * ENNReal.ofReal (r ^ n) :=
          mul_le_mul_right hB _
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [g]; positivity) hgs]
      exact ENNReal.ofReal_lt_top

end LorentzMirror.Homogenization
