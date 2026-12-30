import LorentzMirror.Homogenization.TerminalLengthMoment
import LorentzMirror.Foundation.Path

open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

local instance rootedEnergyReadoutSpace : MeasurableSpace (Option (ℕ × State d)) := ⊤
local instance rootedEnergyReadoutSingleton : MeasurableSingletonClass (Option (ℕ × State d)) := ⟨fun _ => trivial⟩

/-- Physical midpoint of a terminal bond, defined for either label. -/
noncomputable def bondMidpoint (a : State d) : Space d :=
  (1 / 2 : ℝ) • (realSite a.1 + realSite (reverseState a).1)

@[simp] theorem bondMidpoint_reverse (a : State d) :
    bondMidpoint (reverseState a) = bondMidpoint a := by
  simp [bondMidpoint, add_comm]

theorem bondMidpoint_terminal (V : CutVolume d) (t : V.Terminal) :
    bondMidpoint t.val.state = V.terminalPosition t := by
  unfold bondMidpoint CutVolume.terminalPosition
  change (1 / 2 : ℝ) • (realSite t.val.state.1 +
    realSite (t.val.state.1 + t.val.state.2.displacement)) =
    (1 / 2 : ℝ) • realSite (t.val.state.1 + t.val.state.1 + t.val.state.2.displacement)
  simp only [realSite_add, add_assoc]

theorem norm_bondMidpoint_sub_site (a : State d) :
    ‖bondMidpoint a - realSite a.1‖ = 1 / 2 := by
  have he : bondMidpoint a - realSite a.1 = (1 / 2 : ℝ) • realSite a.2.displacement := by
    simp only [bondMidpoint, reverseState, realSite_add]
    module
  rw [he, norm_smul, norm_realSite_displacement]
  norm_num

theorem norm_stateAt_sub_root_le (ω : Environment d) (a : State d) (n : ℕ) :
    ‖realSite (stateAt ω a n).1 - realSite a.1‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp [stateAt]
  | succ n ih =>
    rw [stateAt_succ]
    change ‖realSite ((stateAt ω a n).1 + (stateAt ω a n).2.displacement) -
      realSite a.1‖ ≤ ((n + 1 : ℕ) : ℝ)
    rw [realSite_add, add_sub_right_comm, Nat.cast_succ]
    exact (norm_add_le _ _).trans (by rw [norm_realSite_displacement]; exact add_le_add_left ih _)

theorem norm_bondMidpoint_displacement_le (ω : Environment d) (a : State d) (n : ℕ) :
    ‖bondMidpoint (stateAt ω a n) - bondMidpoint a‖ ≤ (n : ℝ) + 1 := by
  let b := stateAt ω a n
  have he : bondMidpoint b - bondMidpoint a =
      (bondMidpoint b - realSite b.1) + (realSite b.1 - realSite a.1) +
      (realSite a.1 - bondMidpoint a) := by abel
  change ‖bondMidpoint b - bondMidpoint a‖ ≤ _
  rw [he]
  calc
    _ ≤ (‖bondMidpoint b - realSite b.1‖ + ‖realSite b.1 - realSite a.1‖) +
        ‖realSite a.1 - bondMidpoint a‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_sub_rev (realSite a.1), norm_bondMidpoint_sub_site, norm_bondMidpoint_sub_site]
      linarith [norm_stateAt_sub_root_le ω a n]

/-- The actual squared displacement observable, with zero at a missing label. -/
noncomputable def readoutEnergy (a : State d) : Option (ℕ × State d) → ℝ
  | none => 0
  | some (_, b) => ‖bondMidpoint b - bondMidpoint a‖ ^ 2

theorem readoutEnergy_cutVolume (V : CutVolume d) (ω : Environment d) (t : V.Terminal) :
    readoutEnergy (reverseState t.val.state)
      (terminalReadout ω (keptBonds V.sites V.cuts) (reverseState t.val.state)) =
      ‖V.terminalDisplacement ω t‖ ^ 2 := by
  obtain ⟨n, hn⟩ := terminalReadout_cutVolume V ω t
  rw [hn]
  simp [readoutEnergy, CutVolume.terminalDisplacement, bondMidpoint_terminal]

theorem norm_readoutEnergy_le (ω : Environment d) (kept : Set (PhysicalBond d))
    (a : State d) :
    ‖readoutEnergy a (terminalReadout ω kept a)‖ ≤ (terminalTime ω kept a + 1 : ℝ) ^ 2 := by
  rcases he : terminalReadout ω kept a with _ | ⟨n, b⟩
  · simp [readoutEnergy, terminalTime, he]
  · obtain ⟨_, rfl⟩ := terminalReadout_eq_some_iff.mp he
    simp only [readoutEnergy, terminalTime, he, Option.map_some, Option.getD_some,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_bondMidpoint_displacement_le ω a n) _

theorem infiniteTerminalTraversal_prod_ae (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) :
    ∀ᵐ z ∂cutSampleLaw d p rate, z.2 (physicalBond a) = true →
      ∃ n, TerminalTraversal z.1 (infiniteKept z.2) a n := by
  have hEq (z : CutSampleSpace d) :
      (∃ n, TerminalTraversal z.1 (infiniteKept z.2) a n) ↔
      terminalReadout z.1 (infiniteKept z.2) a ≠ none := by
    constructor
    · rintro ⟨n, hn⟩
      rw [terminalReadout_eq_some_iff.mpr ⟨hn, rfl⟩]
      simp
    · intro h
      cases he : terminalReadout z.1 (infiniteKept z.2) a with
      | none => exact False.elim (h he)
      | some b => exact ⟨b.1, (terminalReadout_eq_some_iff.mp he).1⟩
  have hcut := ((measurable_pi_apply (physicalBond a)).comp measurable_snd : Measurable
    (fun z : CutSampleSpace d => z.2 (physicalBond a))) (measurableSet_singleton true)
  have hM : MeasurableSet {z : CutSampleSpace d | z.2 (physicalBond a) = true →
      ∃ n, TerminalTraversal z.1 (infiniteKept z.2) a n} := by
    simp only [hEq, imp_iff_not_or]
    exact hcut.compl.union ((measurable_infiniteTerminalReadout a)
      (measurableSet_singleton none)).compl
  exact (Measure.ae_prod_iff_ae_ae hM).mpr (ae_of_all _ fun ω =>
    (all_cut_terminals_have_traversal_ae ω rate hpos).mono fun _ hz => hz a)

/-- At fixed positive rate the actual rooted squared terminal displacement
converges in expectation along every exhausting sequence of boxes. -/
theorem cutTerminal_energy_tendsto (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j) :
    Tendsto (fun j => ∫ z : CutSampleSpace d, if z.2 (physicalBond a) = true then
      readoutEnergy a (terminalReadout z.1 (keptBonds (boxes j) (cutSet z.2)) a)
      else 0 ∂cutSampleLaw d p rate) atTop
      (𝓝 (∫ z : CutSampleSpace d, if z.2 (physicalBond a) = true then
        readoutEnergy a (terminalReadout z.1 (infiniteKept z.2) a)
        else 0 ∂cutSampleLaw d p rate)) := by
  have hcut : MeasurableSet {z : CutSampleSpace d | z.2 (physicalBond a) = true} :=
    ((measurable_pi_apply (physicalBond a)).comp measurable_snd : Measurable
      (fun z : CutSampleSpace d => z.2 (physicalBond a))) (measurableSet_singleton true)
  apply tendsto_integral_of_dominated_convergence
    (fun z => (terminalTime z.1 (infiniteKept z.2) a + 1 : ℝ) ^ 2)
  · intro j
    exact ((measurable_of_countable (readoutEnergy a)).comp
      (measurable_boxTerminalReadout a (boxes j)) |>.ite hcut measurable_const).aestronglyMeasurable
  · exact infiniteTerminalTime_integrable_pow p rate hpos a 2
  · intro j
    filter_upwards [infiniteTerminalTraversal_prod_ae p rate hpos a] with z hz
    split
    · rename_i hc
      obtain ⟨n, hn⟩ := hz hc
      have ht : terminalTime z.1 (infiniteKept z.2) a = n := by
        unfold terminalTime
        rw [terminalReadout_eq_some_iff.mpr ⟨hn, rfl⟩]
        rfl
      refine (norm_readoutEnergy_le _ _ _).trans ?_
      rw [ht]
      have hb := boxTerminalTime_le z.1 z.2 (boxes j) hn
      gcongr
    · rw [norm_zero]
      positivity
  · filter_upwards [eventually_boxTerminalReadout_eq_prod_ae p rate hpos a boxes hex] with z hz
    by_cases hc : z.2 (physicalBond a) = true
    · simp only [hc, ite_true]
      exact tendsto_nhds_of_eventually_eq ((hz hc).mono fun _ hj => congrArg (readoutEnergy a) hj)
    · simp [hc]

end LorentzMirror.Homogenization
