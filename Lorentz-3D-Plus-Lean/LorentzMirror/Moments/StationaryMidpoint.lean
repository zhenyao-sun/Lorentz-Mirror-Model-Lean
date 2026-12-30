import LorentzMirror.Homogenization.SpatialStationarity
import LorentzMirror.Foundation.Stationary
import LorentzMirror.Moments.CutClock

namespace LorentzMirror.Moments

open MeasureTheory Homogenization
open scoped BigOperators
open Filter

variable {d : ℕ}

/-- Centered midpoint displacement of the actual directed path. -/
noncomputable def midpointDisplacement (n : ℕ) (z : CenteredState d) : Space d :=
  bondMidpoint (stateAt z.1 (0,z.2) n) - bondMidpoint (0,z.2)

theorem centeredStep_iterate_stateAt (z : CenteredState d) (n : ℕ) :
    let a := stateAt z.1 (0,z.2) n
    centeredStep^[n] z = (translate a.1 z.1, a.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', stateAt_succ]
    rw [ih]
    simp [centeredStep, step, translate_translate, translate]

/-- Midpoint increments add under rerooting by the actual centered
dynamics, including the change of directions at both midpoints. -/
theorem midpointDisplacement_add (z : CenteredState d) (j k : ℕ) :
    midpointDisplacement (j+k) z =
      midpointDisplacement j z + midpointDisplacement k (centeredStep^[j] z) := by
  let a := stateAt z.1 (0,z.2) j
  have hr := centeredStep_iterate_stateAt z j
  change centeredStep^[j] z = (translate a.1 z.1,a.2) at hr
  have hshift := stateAt_shiftState z.1 a.1 (0,a.2) k
  have hroot : shiftState a.1 (0,a.2) = a := by simp [shiftState]
  rw [hroot] at hshift
  have htime : stateAt z.1 (0,z.2) (j+k) = stateAt z.1 a k := by
    unfold a stateAt
    rw [Nat.add_comm, Function.iterate_add_apply]
  rw [hr]
  unfold midpointDisplacement
  simp only [Prod.fst, Prod.snd, htime]
  have hmroot : bondMidpoint a = realSite a.1 + bondMidpoint (0,a.2) :=
    (congrArg bondMidpoint hroot).symm.trans (bondMidpoint_shiftState a.1 (0,a.2))
  rw [← hshift, bondMidpoint_shiftState, hmroot]
  abel

theorem measurable_midpointDisplacement (n : ℕ) : Measurable (midpointDisplacement (d := d) n) := by
  apply measurable_from_prod_countable_left
  intro v
  change Measurable (fun ω : Environment d => bondMidpoint (stateAt ω (0,v) n) - bondMidpoint (0,v))
  exact ((measurable_of_countable (bondMidpoint (d := d))).comp
    (measurable_stateAt (0,v) n)).sub measurable_const

noncomputable def midpointMoment (p r : ℝ) (n : ℕ) : ℝ :=
  ∫ z, ‖midpointDisplacement n z‖^r ∂stationaryEscapeLaw d p

private theorem integrable_midpointPower (p r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    Integrable (fun z : CenteredState d => ‖midpointDisplacement n z‖^r)
      (stationaryEscapeLaw d p) := by
  letI : IsFiniteMeasure (stationaryEscapeLaw d p) := by
    unfold stationaryEscapeLaw
    infer_instance
  have hm := (Real.continuous_rpow_const hr).measurable.comp
    (measurable_midpointDisplacement (d := d) n).norm
  refine (integrable_const (((n : ℝ)+1)^r)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_bondMidpoint_displacement_le z.1 (0,z.2) n) hr

theorem midpointMoment_nonneg (p r : ℝ) (n : ℕ) : 0 ≤ midpointMoment (d := d) p r n :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

/-- Stationarity of the escape-conditioned law gives the two-increment
inequality for the exact physical midpoint powers. -/
theorem midpointMoment_two_increment (p r : ℝ) (hd : 0 < d) (hr : 0 ≤ r) (j k : ℕ) :
    midpointMoment (d := d) p r (j+k) ≤ (2 : ℝ)^r *
      (midpointMoment (d := d) p r j + midpointMoment (d := d) p r k) := by
  let μ := stationaryEscapeLaw d p
  let f (n : ℕ) (z : CenteredState d) := ‖midpointDisplacement n z‖^r
  have hi (n : ℕ) : Integrable (f n) μ := integrable_midpointPower p r hr n
  have hs := (centeredStep_preserves_escape p hd).iterate j
  have hme : MeasurableEmbedding (centeredStep (d := d)) := by
    let e : CenteredState d ≃ᵐ CenteredState d :=
      ⟨centeredStepEquiv d, (centeredStep_preserves_escape p hd).measurable,
        measurable_centeredPrevious d⟩
    exact e.measurableEmbedding
  have hiter : ∀ n, MeasurableEmbedding (centeredStep (d := d)^[n]) := by
    intro n
    induction n with
    | zero => exact MeasurableEmbedding.id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hme.comp ih
  have hshift := hs.integral_comp (hiter j) (f k)
  have hki : Integrable (fun z => f k (centeredStep^[j] z)) μ :=
    hs.integrable_comp_of_integrable (hi k)
  change (∫ z, f (j+k) z ∂μ) ≤ _ * ((∫ z, f j z ∂μ) + ∫ z, f k z ∂μ)
  rw [← hshift, ← integral_add (hi j) hki, ← integral_const_mul]
  apply integral_mono (hi _) (((hi j).add hki).const_mul _)
  intro z
  dsimp [f]
  rw [midpointDisplacement_add]
  let u := midpointDisplacement j z
  let v := midpointDisplacement k (centeredStep^[j] z)
  have hmax : ‖u+v‖ ≤ 2 * max ‖u‖ ‖v‖ :=
    (norm_add_le _ _).trans (by linarith [le_max_left ‖u‖ ‖v‖, le_max_right ‖u‖ ‖v‖])
  refine (Real.rpow_le_rpow (norm_nonneg _) hmax hr).trans ?_
  rw [Real.mul_rpow (by norm_num) ((norm_nonneg u).trans (le_max_left _ _))]
  exact mul_le_mul_of_nonneg_left
    (by rcases le_total ‖u‖ ‖v‖ with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    (by positivity)

/-- The physical stationary midpoint moment at integer times follows
from the annealed two-cut inequality (16) at the admissible cut rates. -/
theorem midpointMoment_41_20_le_of_cut (p : ℝ) (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C)
    (hcut : ∀ l : ℝ, 0 < l → l ≤ p → ∀ n : ℕ,
      l^2 * (∑ j ∈ Finset.range (n+1), (1-l)^j * midpointMoment (d := d) p (41/20) (j+1)) ≤
        C * l^(-(1/40) : ℝ))
    (n : ℕ) (hn : 1 / (2 * (n+2 : ℕ) : ℝ) ≤ p) :
    midpointMoment (d := d) p (41/20) (n+2) ≤
      (8 * (2 : ℝ)^(41/20 : ℝ) * C * (2 : ℝ)^(81/40 : ℝ)) * ((n+2 : ℕ) : ℝ)^(41/40 : ℝ) := by
  apply pointwise_41_20_of_two_cut_moment hC (by positivity) (midpointMoment_nonneg p _)
    _ hcut n hn
  · intro N j _ hj
    have h := midpointMoment_two_increment p (41/20) hd (by norm_num) j (N-j)
    rwa [Nat.add_sub_of_le hj.le] at h


/-- The frozen geometric event is the event of the actual infinite
terminal readout at the specified positive time and directed state. -/
theorem terminalReadout_twoCut_probability (ω : Environment d) (s : State d)
    (hnr : Nonreturning ω s) (rate : unitInterval) (n : ℕ) :
    (latticeCutLaw d rate).real {c |
      terminalReadout ω (infiniteKept c) s = some (n+1, stateAt ω s (n+1))} =
      (rate : ℝ)^2 * (1 - (rate : ℝ))^n := by
  have he :
      {c | terminalReadout ω (infiniteKept c) s = some (n+1, stateAt ω s (n+1))} =
      {c | c (physicalBond (stateAt ω s 0)) = true ∧
        (∀ j : ℕ, 0 < j → j ≤ n → c (physicalBond (stateAt ω s j)) = false) ∧
        c (physicalBond (stateAt ω s (n+1))) = true} := by
    ext c
    simp only [Set.mem_setOf_eq, terminalReadout_eq_some_iff, and_true, stateAt_zero]
    constructor
    · intro h
      refine ⟨?_, fun j hj hjn => ?_, ?_⟩
      · simpa only [physicalBond_mem_infiniteKept, Bool.not_eq_false] using h.entry
      · simpa only [physicalBond_mem_infiniteKept] using h.interior j hj (by omega)
      · simpa only [physicalBond_mem_infiniteKept, Bool.not_eq_false] using h.exit
    · rintro ⟨h0, hm, h1⟩
      exact ⟨by simpa [physicalBond_mem_infiniteKept, h0], by omega,
        by simpa [physicalBond_mem_infiniteKept, h1], fun j hj hjn =>
          (physicalBond_mem_infiniteKept c _).2 (hm j hj (by omega))⟩
  rw [he]
  exact two_cut_clock_real ω s hnr rate n

/-- A frozen first-positive-cut event gives the same exact terminal
readout in any box containing the intermediate crossed bonds. -/
theorem terminalReadout_box_of_infinite {ω : Environment d} {s : State d} {n : ℕ}
    {cut : PhysicalBond d → Bool} {V : Finset (Site d)}
    (h : terminalReadout ω (infiniteKept cut) s = some (n, stateAt ω s n))
    (hbox : ∀ j, 0 < j → j < n →
      (stateAt ω s j).1 ∈ V ∧ (reverseState (stateAt ω s j)).1 ∈ V) :
    terminalReadout ω (Retention.keptBonds V (cutSet cut)) s = some (n, stateAt ω s n) := by
  obtain ⟨ht, _⟩ := terminalReadout_eq_some_iff.mp h
  apply terminalReadout_eq_some_iff.mpr
  refine ⟨⟨fun h => ht.entry (boxKept_subset_infinite cut V h), ht.positive,
    fun h => ht.exit (boxKept_subset_infinite cut V h), ?_⟩, rfl⟩
  intro j hj hjn
  have hu := (physicalBond_mem_infiniteKept cut _).mp (ht.interior j hj hjn)
  exact Retention.physicalBond_mem_keptBonds.mpr
    ⟨by simp [cutSet, hu], hbox j hj hjn⟩

end LorentzMirror.Moments
