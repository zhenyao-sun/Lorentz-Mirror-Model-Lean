import LorentzMirror.Homogenization.BoundaryEnergy
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

noncomputable def rootedCoordinateMean (p : ℝ) (rate : I) (i : Fin d) (v : Port d) : ℝ :=
  ∫ z, infiniteCoordinateAt i 0 v z ∂cutSampleLaw d p rate

theorem measurableSet_rootCut (x : Site d) (v : Port d) :
    MeasurableSet {z : CutSampleSpace d | z.2 (physicalBond (x, v)) = true} :=
  ((measurable_pi_apply (physicalBond (x, v))).comp measurable_snd : Measurable
    (fun z : CutSampleSpace d => z.2 (physicalBond (x, v)))) (measurableSet_singleton true)

theorem infiniteCoordinateAt_eq_on_cut (i : Fin d) (x : Site d) (v : Port d)
    (z : CutSampleSpace d) :
    (if z.2 (physicalBond (x, v)) = true then infiniteCoordinateAt i x v z else 0) =
      infiniteCoordinateAt i x v z := by
  split_ifs with h
  · rfl
  · have hk : physicalBond (reverseState (x, v)) ∈ infiniteKept z.2 := by
      rw [physicalBond_mem_infiniteKept, physicalBond_reverseState]
      exact Bool.eq_false_iff.mpr h
    unfold infiniteCoordinateAt
    dsimp only
    rcases he : terminalReadout z.1 (infiniteKept z.2) (reverseState (x, v)) with
      _ | ⟨n, b⟩
    · rfl
    · exact False.elim ((terminalReadout_eq_some_iff.mp he).1.entry hk)

theorem norm_cutBoxCoordinateAt_domination (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (i : Fin d) (V : Finset (Site d)) (x : Site d) (v : Port d) :
    ∀ᵐ z ∂cutSampleLaw d p rate, ‖cutBoxCoordinateAt i V x v z‖ ≤
      (terminalTime z.1 (infiniteKept z.2) (reverseState (x, v)) + 1 : ℝ) ^ 2 := by
  let a := reverseState (x, v)
  filter_upwards [infiniteTerminalTraversal_prod_ae p rate hr a] with z hz
  unfold cutBoxCoordinateAt
  split_ifs with hc
  · have hc' : z.2 (physicalBond a) = true := by simpa [a] using hc
    obtain ⟨n, hn⟩ := hz hc'
    have ht : terminalTime z.1 (infiniteKept z.2) a = n := by
      unfold terminalTime
      rw [terminalReadout_eq_some_iff.mpr ⟨hn, rfl⟩]
      rfl
    change ‖readoutCoordinateEnergy i a
      (terminalReadout z.1 (keptBonds V (cutSet z.2)) a)‖ ≤ _
    rw [ht]
    refine (norm_readoutCoordinateEnergy_le i _ _ _).trans ?_
    have hb := boxTerminalTime_le z.1 z.2 V hn
    gcongr
  · simpa only [norm_zero] using sq_nonneg
      (terminalTime z.1 (infiniteKept z.2) a + 1 : ℝ)

theorem integral_cutBoxCoordinateAt_le (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (i : Fin d) (V : Finset (Site d)) (x : Site d) (v : Port d) :
    (∫ z, cutBoxCoordinateAt i V x v z ∂cutSampleLaw d p rate) ≤
      ∫ z, (terminalTime z.1 (infiniteKept z.2) (reverseState (x, v)) + 1 : ℝ) ^ 2
        ∂cutSampleLaw d p rate := by
  let B (z : CutSampleSpace d) :=
    (terminalTime z.1 (infiniteKept z.2) (reverseState (x, v)) + 1 : ℝ) ^ 2
  have hb : Integrable B (cutSampleLaw d p rate) :=
    infiniteTerminalTime_integrable_pow p rate hr _ 2
  have hd := norm_cutBoxCoordinateAt_domination p rate hr i V x v
  have hi : Integrable (cutBoxCoordinateAt i V x v) (cutSampleLaw d p rate) :=
    hb.mono' (measurable_cutBoxCoordinateAt i V x v).aestronglyMeasurable hd
  exact integral_mono_ae hi hb (hd.mono fun z hz => (le_abs_self _).trans hz)

/-- On every box containing the specified stopped physical trajectory,
the first exit has exactly the infinite time and label. -/
theorem eventually_finset_terminalReadout_eq (ω : Environment d)
    (cut : PhysicalBond d → Bool) {a : State d} {n : ℕ}
    (h : TerminalTraversal ω (infiniteKept cut) a n) :
    ∀ᶠ V : Finset (Site d) in atTop,
      terminalReadout ω (keptBonds V (cutSet cut)) a =
        terminalReadout ω (infiniteKept cut) a := by
  have hsites (k : Fin n) : ∀ᶠ V : Finset (Site d) in atTop,
      (stateAt ω a k).1 ∈ V ∧ (reverseState (stateAt ω a k)).1 ∈ V := by
    apply eventually_atTop.mpr
    refine ⟨{(stateAt ω a k).1, (reverseState (stateAt ω a k)).1}, fun V hV => ?_⟩
    exact ⟨hV (by simp), hV (by simp)⟩
  filter_upwards [eventually_all.mpr hsites] with V hV
  have hsub := boxKept_subset_infinite cut V
  rw [terminalReadout_eq_some_iff.mpr ⟨h, rfl⟩]
  refine terminalReadout_eq_some_iff.mpr ⟨⟨fun he => h.entry (hsub he), h.positive,
    fun he => h.exit (hsub he), ?_⟩, rfl⟩
  intro k hk hkn
  have hs := hV ⟨k, hkn⟩
  have hb := (physicalBond_mem_infiniteKept _ _).mp (h.interior k hk hkn)
  exact physicalBond_mem_keptBonds.mpr ⟨by simp [cutSet, hb], hs.1, hs.2⟩

/-- Uniform exhaustion at a fixed port. Its quantifier runs over every
finite superset of a sufficiently large observation window. -/
theorem cutBoxCoordinateAt_tendsto_finset (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (i : Fin d) (v : Port d) :
    Tendsto (fun V : Finset (Site d) =>
      ∫ z, cutBoxCoordinateAt i V 0 v z ∂cutSampleLaw d p rate) atTop
      (𝓝 (rootedCoordinateMean p rate i v)) := by
  let a : State d := reverseState (0, v)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => (terminalTime z.1 (infiniteKept z.2) a + 1 : ℝ) ^ 2)
  · exact Eventually.of_forall fun V => (measurable_cutBoxCoordinateAt i V 0 v).aestronglyMeasurable
  · exact Eventually.of_forall fun V => norm_cutBoxCoordinateAt_domination p rate hr i V 0 v
  · exact infiniteTerminalTime_integrable_pow p rate hr a 2
  · filter_upwards [infiniteTerminalTraversal_prod_ae p rate hr a] with z hz
    apply tendsto_nhds_of_eventually_eq
    by_cases hc : z.2 (physicalBond (0, v)) = true
    · obtain ⟨n, hn⟩ := hz (by simpa [a] using hc)
      filter_upwards [eventually_finset_terminalReadout_eq z.1 z.2 hn] with V hV
      simp only [cutBoxCoordinateAt, hc, ite_true, boxCoordinateAt, infiniteCoordinateAt]
      exact congrArg (readoutCoordinateEnergy i a) hV
    · exact Eventually.of_forall fun V => by
        simpa [cutBoxCoordinateAt, hc] using infiniteCoordinateAt_eq_on_cut i 0 v z

end LorentzMirror.Homogenization
