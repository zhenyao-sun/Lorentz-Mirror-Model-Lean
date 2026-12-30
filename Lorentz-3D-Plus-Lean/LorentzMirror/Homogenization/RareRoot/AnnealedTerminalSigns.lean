import LorentzMirror.Homogenization.RareRoot.TerminalSignVariance
import LorentzMirror.Homogenization.RareRoot.DoubleSourceLaw
import LorentzMirror.Homogenization.RareRoot.WeightedCutCount
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

noncomputable def frozenExitLabel (a : State d) (z : CutSampleSpace d) : State d :=
  ((terminalReadout z.1 (infiniteKept z.2) a).map Prod.snd).getD a

theorem measurable_frozenExitLabel (a : State d) : Measurable (frozenExitLabel a) := by
  letI : MeasurableSpace (Option (ℕ × State d)) := ⊤
  letI : DiscreteMeasurableSpace (Option (ℕ × State d)) := ⟨fun _ => trivial⟩
  exact (measurable_of_countable fun z : Option (ℕ × State d) => (z.map Prod.snd).getD a).comp
    (measurable_infiniteTerminalReadout a)

/-- One physical cut's true-exit sign replacement on the full
matching, cut and common-sign experiment. -/
noncomputable def originalTerminalSignResidual (rank : State d → ℕ)
    (a : State d) (payoff : PhysicalBond d → ℂ) (z : DoubleSourceSample d) : ℂ :=
  if z.1.2 (physicalBond a) then
    trueExitDoubleSourceResidual rank a (frozenExitLabel a z.1)
      (frozenExitLabel (reverseState a) z.1) payoff z.2
  else 0

set_option maxHeartbeats 600000 in
theorem measurable_originalTerminalSignResidual (rank : State d → ℕ)
    (a : State d) (payoff : PhysicalBond d → ℂ) :
    Measurable (originalTerminalSignResidual rank a payoff) := by
  let F (w : (State d → Bool) × (State d × State d)) :=
    trueExitDoubleSourceResidual rank a w.2.1 w.2.2 payoff w.1
  have hF : Measurable F := measurable_from_prod_countable_left fun ce =>
    trueExitDoubleSourceResidual_measurable rank a ce.1 ce.2 payoff
  let π (z : DoubleSourceSample d) : (State d → Bool) × (State d × State d) :=
    (z.2,(frozenExitLabel a z.1,frozenExitLabel (reverseState a) z.1))
  have hπ : Measurable π :=
    measurable_snd.prodMk (((measurable_frozenExitLabel a).comp measurable_fst).prodMk
      ((measurable_frozenExitLabel (reverseState a)).comp measurable_fst))
  let g (z : DoubleSourceSample d) := z.1.2 (physicalBond a)
  have hg : Measurable g :=
    (measurable_pi_apply (physicalBond a)).comp (measurable_snd.comp measurable_fst)
  have hG : MeasurableSet {z : DoubleSourceSample d | g z = true} :=
    measurableSet_eq_fun hg measurable_const
  change Measurable (fun z => if g z = true then F (π z) else (0 : ℂ))
  exact Measurable.ite hG (hF.comp hπ) measurable_const

/-- The original law, including Bernoulli cuts, gives the
(O(lambda lvert W
vert)) second-moment bound for the sign replacement
in the terminal mass argument. -/
theorem originalTerminalSignResidual_window_sq_le
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (W : Finset (PhysicalBond d)) (a : PhysicalBond d → State d)
    (ha : ∀ r ∈ W, physicalBond (a r) = r)
    (payoff : PhysicalBond d → PhysicalBond d → ℂ) (hf : ∀ r b, ‖payoff r b‖ ≤ 1)
    (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ∀ v, ‖ℓ v‖ ≤ ‖v‖) :
    (∫ z, (∑ r ∈ W, ℓ (originalTerminalSignResidual rank (a r) (payoff r) z))^2
      ∂doubleSourceSampleLaw d p rate) ≤ 576 * ((W.card : ℝ) * (rate : ℝ)) := by
  let ν := commonSignLaw d
  let μ := cutSampleLaw d p rate
  let _ : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ cutSampleLaw; infer_instance
  let f (z : DoubleSourceSample d) :=
    (∑ r ∈ W, ℓ (originalTerminalSignResidual rank (a r) (payoff r) z))^2
  have hI : Integrable f (μ.prod ν) := by
    have hM : Measurable f :=
      (Finset.measurable_sum _ fun r _ => ℓ.continuous.measurable.comp
        (measurable_originalTerminalSignResidual rank (a r) (payoff r))).pow_const 2
    apply Integrable.of_bound hM.aestronglyMeasurable (((W.card : ℝ) * 12)^2)
    apply ae_of_all
    intro z
    change ‖(∑ r ∈ W, ℓ (originalTerminalSignResidual rank (a r) (payoff r) z))^2‖ ≤ _
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ W, (12 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        apply (hℓ _).trans
        unfold originalTerminalSignResidual
        split
        · exact trueExitDoubleSourceResidual_norm_le _ _ _ _ _ (hf r) _
        · simp
      _ = _ := by simp [nsmul_eq_mul]
  have hR : ∀ᵐ z ∂μ, ∀ r : PhysicalBond d, z.2 (physicalBond (a r)) = true →
      ∃ n m c e, terminalReadout z.1 (infiniteKept z.2) (a r) = some (n,c) ∧
        terminalReadout z.1 (infiniteKept z.2) (reverseState (a r)) = some (m,e) :=
    ae_all_iff.mpr fun r => cutSample_has_readouts_ae p rate hpos (a r)
  have hB : ∀ᵐ z ∂μ, (∫ bits, f (z,bits) ∂ν) ≤ 576 * unforcedCutCount W z.2 := by
    filter_upwards [hR] with z hz
    let C := W.filter fun r => z.2 r = true
    let left (r : PhysicalBond d) := frozenExitLabel (a r) z
    let right (r : PhysicalBond d) := frozenExitLabel (reverseState (a r)) z
    have hlength (r : PhysicalBond d) (hr : r ∈ C) : ∃ n m,
        terminalReadout z.1 (infiniteKept z.2) (a r) = some (n,left r) ∧
        terminalReadout z.1 (infiniteKept z.2) (reverseState (a r)) = some (m,right r) := by
      obtain ⟨hw,ht⟩ := Finset.mem_filter.mp hr
      obtain ⟨n,m,c,e,hc,he⟩ := hz r (by rwa [ha r hw])
      exact ⟨n,m,by simpa [left,frozenExitLabel,hc],by simpa [right,frozenExitLabel,he]⟩
    let n (r : PhysicalBond d) := if h : r ∈ C then (hlength r h).choose else 0
    let m (r : PhysicalBond d) := if h : r ∈ C then (hlength r h).choose_spec.choose else 0
    have hc (r : PhysicalBond d) (hr : r ∈ C) :
        terminalReadout z.1 (infiniteKept z.2) (a r) = some (n r,left r) := by
      simpa only [n,dite_eq_left hr] using (hlength r hr).choose_spec.choose_spec.1
    have he (r : PhysicalBond d) (hr : r ∈ C) :
        terminalReadout z.1 (infiniteKept z.2) (reverseState (a r)) = some (m r,right r) := by
      simpa only [m,dite_eq_left hr] using (hlength r hr).choose_spec.choose_spec.2
    have hcount : unforcedCutCount W z.2 = (C.card : ℝ) := by
      unfold unforcedCutCount cutBit
      rw [show (∑ r ∈ W, if z.2 r = true then (1 : ℝ) else 0) =
          ∑ r ∈ C, (1 : ℝ) from (Finset.sum_filter _ _).symm]
      simp [nsmul_eq_mul]
    have hEq (bits : State d → Bool) : f (z,bits) =
        (∑ r ∈ C, ℓ (trueExitDoubleSourceResidual rank (a r) (left r) (right r) (payoff r) bits))^2 := by
      unfold f C
      rw [Finset.sum_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      by_cases h : z.2 r = true <;>
        simp [left,right,originalTerminalSignResidual,ha r hr,h]
    simp_rw [hEq]
    rw [hcount]
    exact trueExitDoubleSourceResidual_window_sq_le z.1 z.2 rank C a left right n m
      (fun r hr => ha r (Finset.mem_filter.mp hr).1) hc he payoff hf ℓ hℓ
  have hμ : MeasurePreserving (Prod.snd : CutSampleSpace d → _) μ (latticeCutLaw d rate) :=
    measurePreserving_snd
  have hcountInt : Integrable (fun z : CutSampleSpace d => 576 * unforcedCutCount W z.2) μ :=
    (hμ.integrable_comp_of_integrable
      ((unforcedCutCount_memLp W rate).integrable (by norm_num))).const_mul _
  change (∫ z, f z ∂μ.prod ν) ≤ _
  rw [integral_prod f hI]
  refine (integral_mono_ae hI.integral_prod_left hcountInt hB).trans_eq ?_
  have hm : AEStronglyMeasurable (unforcedCutCount W) (μ.map Prod.snd) := by
    rw [hμ.map_eq]
    exact ((unforcedCutCount_memLp W rate).integrable (by norm_num)).aestronglyMeasurable
  have hmap := integral_map hμ.measurable.aemeasurable hm
  rw [hμ.map_eq] at hmap
  rw [integral_const_mul,← hmap,integral_unforcedCutCount]

end LorentzMirror.Homogenization
