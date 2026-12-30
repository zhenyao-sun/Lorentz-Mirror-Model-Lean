import LorentzMirror.Homogenization.RootedGridMeasurable
import LorentzMirror.Homogenization.ChartExitCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Classical unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance terminalScoreFinsetSpace {X : Type*} : MeasurableSpace (Finset X) := ⊤
local instance terminalScoreFinsetSingleton {X : Type*} : MeasurableSingletonClass (Finset X) := ⟨fun _ => trivial⟩
local instance terminalScoreReadoutSpace : MeasurableSpace (Option (ℕ × State d)) := ⊤
local instance terminalScoreReadoutSingleton : MeasurableSingletonClass (Option (ℕ × State d)) := ⟨fun _ => trivial⟩

/-- The true finite terminal readout of a named incoming half on the
actual common digit, marked and cut sample. -/
noncomputable def rootedBoxReadout (a : State d) (n : ℕ) (z : RootedGridSample b d) :=
  terminalReadout (sampleMatching z) (keptBonds (digitRootBox B (sampleDigits z) n)
    (cutSet (sampleCut z))) a

noncomputable def rootedTerminalReadout (a : State d) (z : RootedGridSample b d) :=
  terminalReadout (sampleMatching z) (infiniteKept (sampleCut z)) a

theorem measurable_rootedBoxReadout (a : State d) (n : ℕ) :
    Measurable (rootedBoxReadout (b := b) (B := B) a n) := by
  let Ω := RootedGridSample b d
  let G (q : CutSampleSpace d × Finset (Site d)) :=
    terminalReadout q.1.1 (keptBonds q.2 (cutSet q.1.2)) a
  have hG : Measurable G :=
    measurable_from_prod_countable_left fun Q => measurable_boxTerminalReadout a Q
  exact hG.comp ((measurable_sampleMatching.prodMk measurable_sampleCut).prodMk
    (measurable_sampleBox (B := B) n))

theorem measurable_rootedTerminalReadout (a : State d) :
    Measurable (rootedTerminalReadout (b := b) a) :=
  (measurable_infiniteTerminalReadout a).comp
    (measurable_sampleMatching.prodMk measurable_sampleCut)

/-- The two true readouts stabilize jointly on genuine cuts under the
full digit, mark and cut product, including their returned names. -/
theorem rootedBoxReadout_eventually_eq_joint_ae (a : Fin 2 → State d)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂(gridDigitLaw b d).prod (markedCutSampleLaw d p rate),
      (∀ i, sampleCut z (physicalBond (a i)) = true) →
        ∀ᶠ n in atTop, ∀ i, rootedBoxReadout (B := B) (reverseState (a i)) n z =
          rootedTerminalReadout (reverseState (a i)) z := by
  have hp := markedTerminalReadout_universal_stabilization_ae (d := d) p rate hpos
  have hξ := digitRootBox_exhausts_ae (B := B) (d := d) hb (Nat.pos_of_ne_zero (NeZero.ne B))
  let Z := RootedGridSample b d
  let H (z : Z) : Prop := ∀ i, sampleCut z (physicalBond (a i)) = true
  let E (n : ℕ) (i : Fin 2) : Set Z :=
    {z | rootedBoxReadout (B := B) (reverseState (a i)) n z =
      rootedTerminalReadout (reverseState (a i)) z}
  have hH : MeasurableSet {z | H z} := by
    have he : {z | H z} = ⋂ i : Fin 2, {z : Z | sampleCut z (physicalBond (a i)) = true} := by
      ext z
      simp [H]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      ((measurable_pi_apply (physicalBond (a i))).comp measurable_sampleCut)
        (measurableSet_singleton true)
  have hE (n : ℕ) (i : Fin 2) : MeasurableSet (E n i) :=
    measurableSet_eq_fun (measurable_rootedBoxReadout (B := B) (reverseState (a i)) n)
      (measurable_rootedTerminalReadout (reverseState (a i)))
  change ∀ᵐ z ∂(gridDigitLaw b d).prod (markedCutSampleLaw d p rate),
    H z → ∀ᶠ n in atTop, ∀ i, z ∈ E n i
  have hmeas : MeasurableSet {z | H z → ∀ᶠ n in atTop, ∀ i, z ∈ E n i} := by
    have he : {z | H z → ∀ᶠ n in atTop, ∀ i, z ∈ E n i} =
        {z | H z}ᶜ ∪ ⋃ m : ℕ, ⋂ n : ℕ, ⋂ _ : m ≤ n, ⋂ i : Fin 2, E n i := by
      ext z
      simp [eventually_atTop,imp_iff_not_or]
    rw [he]
    exact hH.compl.union (MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter (hE n))
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  filter_upwards [hξ] with ξ hbox
  filter_upwards [hp] with z hz hcut
  apply eventually_all.mpr
  intro i
  exact hz (reverseState (a i)) (digitRootBox B (sampleDigits (ξ,z)))
    (by
      rw [physicalBond_reverseState]
      exact hcut i) hbox

/-- Scalar product of the two true endpoint payoffs on the specified
physical cut pair, before adjoining its outgoing signs. -/
noncomputable def rootedTrueCross (a : Fin 2 → State d) (f : State d → ℂ)
    (readout : State d → RootedGridSample b d → Option (ℕ × State d))
    (z : RootedGridSample b d) : ℝ :=
  let w (i : Fin 2) := ((readout (reverseState (a i)) z).map (f ∘ Prod.snd)).getD 0
  if ∀ i, sampleCut z (physicalBond (a i)) = true then payoffPair (w 1) (w 0) else 0

private theorem measurable_rootedTrueCross (a : Fin 2 → State d) (f : State d → ℂ)
    (readout : State d → RootedGridSample b d → Option (ℕ × State d))
    (hm : ∀ a, Measurable (readout a)) : Measurable (rootedTrueCross a f readout) := by
  let w (i : Fin 2) (z : RootedGridSample b d) :=
    ((readout (reverseState (a i)) z).map (f ∘ Prod.snd)).getD 0
  have hW (i : Fin 2) : Measurable (w i) :=
    (measurable_of_countable (fun o : Option (ℕ × State d) =>
      (o.map (f ∘ Prod.snd)).getD 0)).comp (hm (reverseState (a i)))
  have hcut (i : Fin 2) : MeasurableSet {z : RootedGridSample b d |
      sampleCut z (physicalBond (a i)) = true} :=
    ((measurable_pi_apply (physicalBond (a i))).comp measurable_sampleCut)
      (measurableSet_singleton true)
  have hc : MeasurableSet {z : RootedGridSample b d | ∀ i, sampleCut z (physicalBond (a i)) = true} := by
    have he : {z : RootedGridSample b d | ∀ i, sampleCut z (physicalBond (a i)) = true} =
        ⋂ i : Fin 2, {z | sampleCut z (physicalBond (a i)) = true} := by
      ext z
      simp
    rw [he]
    exact MeasurableSet.iInter hcut
  have hpair : Measurable (fun z => payoffPair (w 1 z) (w 0 z)) := by
    unfold payoffPair
    fun_prop
  exact hpair.ite hc measurable_const

/-- The true cross term of the rooted scalar converges in expectation
under its full common law. This limit preserves the exact ambient
root normalization. -/
theorem rootedTrueCross_integral_tendsto (a : Fin 2 → State d) (f : State d → ℂ)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    let μ := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate)
    Tendsto (fun n => ∫ z, rootedTrueCross a f (fun a => rootedBoxReadout (B := B) a n) z ∂μ)
      atTop (𝓝 (∫ z, rootedTrueCross a f rootedTerminalReadout z ∂μ)) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  intro μ
  apply tendsto_integral_of_dominated_convergence (fun _ => R^2)
  · intro n
    exact (measurable_rootedTrueCross a f _ (fun a => measurable_rootedBoxReadout (B := B) a n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine ae_of_all _ fun z => ?_
    by_cases hc : ∀ i, sampleCut z (physicalBond (a i)) = true
    · simp only [rootedTrueCross,ite_eq_left hc,Real.norm_eq_abs]
      let w (i : Fin 2) := ((rootedBoxReadout (B := B) (reverseState (a i)) n z).map
        (f ∘ Prod.snd)).getD 0
      have hw (i : Fin 2) : ‖w i‖ ≤ R := by
        unfold w
        cases rootedBoxReadout (B := B) (reverseState (a i)) n z <;> simp [hf,hR]
      change |payoffPair (w 1) (w 0)| ≤ _
      rw [payoffPair_eq_re,pow_two]
      exact (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul,norm_star]
        exact mul_le_mul (hw 1) (hw 0) (norm_nonneg _) hR)
    · simp [rootedTrueCross,hc,pow_nonneg hR]
  · filter_upwards [rootedBoxReadout_eventually_eq_joint_ae (B := B) a hb p rate hpos] with z hz
    by_cases hc : ∀ i, sampleCut z (physicalBond (a i)) = true
    · apply tendsto_nhds_of_eventually_eq
      filter_upwards [hz hc] with n hn
      simp only [rootedTrueCross,ite_eq_left hc,hn 0,hn 1]
    · simp [rootedTrueCross,hc]

end LorentzMirror.Homogenization
