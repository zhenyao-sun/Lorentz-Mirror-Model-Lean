import LorentzMirror.Homogenization.RareRoot.AnnealedTerminalSigns
import LorentzMirror.Homogenization.FairSignTransport

open MeasureTheory ProbabilityTheory Set
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

def flipDoubleSourceBits (z : DoubleSourceSample d) : DoubleSourceSample d :=
  (z.1,fun a => !z.2 a)

theorem flipDoubleSourceBits_preserves (p : ℝ) (rate : I) :
    MeasurePreserving (flipDoubleSourceBits (d := d))
      (doubleSourceSampleLaw d p rate) (doubleSourceSampleLaw d p rate) := by
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  exact (MeasurePreserving.id _).prod
    (commonSignLaw_reindex_flip_preserves (Equiv.refl _) (fun _ => true))

private theorem sharedPathForward_flip (rank : State d → ℕ) (bits : State d → Bool)
    (a c : State d) :
    sharedPathForward rank (fun q => !bits q) a c = !sharedPathForward rank bits a c := by
  unfold sharedPathForward
  split <;> rfl

noncomputable def sinkSourceSignResidual (rank : State d → ℕ) (a : State d)
    (value : ℂ) (z : DoubleSourceSample d) : ℂ :=
  let payoff (r : PhysicalBond d) := if r = physicalBond a then value else 0
  originalTerminalSignResidual rank a payoff z -
    originalTerminalSignResidual rank a payoff (flipDoubleSourceBits z)

private theorem exit_ne_reverse_entry (ω : Environment d) {kept : Set (PhysicalBond d)}
    {a c : State d} {n : ℕ} (ht : terminalReadout ω kept a = some (n,c)) :
    c ≠ reverseState a := by
  obtain ⟨_,he⟩ := terminalReadout_eq_some_iff.mp ht
  rw [← he]
  exact stateAtInt_ne_reverse ω a (n : ℤ)

/-- The residual is exactly the sink value minus the same value on
source halves at the physical cut. It vanishes identically when both
halves belong to a single stopped piece. -/
theorem sinkSourceSignResidual_eq_of_readouts
    (rank : State d → ℕ) (hRank : Function.Injective rank) (a : State d)
    (value : ℂ) (z : DoubleSourceSample d) {n m : ℕ} {c e : State d}
    (hcut : z.1.2 (physicalBond a) = true)
    (hc : terminalReadout z.1.1 (infiniteKept z.1.2) a = some (n,c))
    (he : terminalReadout z.1.1 (infiniteKept z.1.2) (reverseState a) = some (m,e)) :
    sinkSourceSignResidual rank a value z =
      (if sharedPathForward rank z.2 (reverseState a) c then -value else value) +
      (if sharedPathForward rank z.2 a e then -value else value) := by
  let ω := z.1.1
  let K := infiniteKept z.1.2
  let payoff (r : PhysicalBond d) := if r = physicalBond a then value else 0
  have h₁ : frozenExitLabel a z.1 = c := by simp [frozenExitLabel,hc]
  have h₂ : frozenExitLabel (reverseState a) z.1 = e := by simp [frozenExitLabel,he]
  change originalTerminalSignResidual rank a payoff z -
    originalTerminalSignResidual rank a payoff (flipDoubleSourceBits z) = _
  simp only [originalTerminalSignResidual,physicalBond_reverseState,hcut,ite_true,h₁,h₂,
    flipDoubleSourceBits]
  by_cases hca : c = a
  · obtain ⟨ht,hend⟩ := terminalReadout_eq_some_iff.mp hc
    have hre : terminalReadout ω K (reverseState a) = some (n,reverseState a) := by
      have hh := terminalReadout_eq_some_iff.mpr ⟨ht.reverse,stateAt_reverse_end ω a n⟩
      simpa only [hend,hca] using hh
    have he' : e = reverseState a := congrArg Prod.snd (Option.some.inj (he.symm.trans hre))
    rw [hca,he',sharedPathForward_reverse rank z.2 hRank (reverseState_ne a)]
    cases sharedPathForward rank z.2 (reverseState a) a <;>
      simp [trueExitDoubleSourceResidual,payoff]
  · have hce : physicalBond c ≠ physicalBond a := fun h => by
      rcases physicalBond_eq_iff.mp h.symm with he | he
      · exact hca he
      · exact exit_ne_reverse_entry ω hc he
    have her : e ≠ reverseState a := by
      intro h
      obtain ⟨ht,hend⟩ := terminalReadout_eq_some_iff.mp he
      have hh := terminalReadout_eq_some_iff.mpr ⟨ht.reverse,stateAt_reverse_end ω (reverseState a) m⟩
      rw [hend,h,reverseState_reverseState,hc] at hh
      exact hca (congrArg Prod.snd (Option.some.inj hh))
    have hee : physicalBond e ≠ physicalBond a := fun h => by
      rcases physicalBond_eq_iff.mp h.symm with h | h
      · exact exit_ne_reverse_entry ω he (by simpa only [reverseState_reverseState] using h)
      · exact her h
    simp only [trueExitDoubleSourceResidual,sharedPathForward_flip,payoff,ite_true,hce,hee,
      ite_false,sub_zero,indicator_apply,mem_ofPred_eq,mem_inter_iff]
    rcases Bool.eq_false_or_eq_true (sharedPathForward rank z.2 (reverseState a) c) with hl | hl <;>
      rcases Bool.eq_false_or_eq_true (sharedPathForward rank z.2 a e) with hr | hr <;>
      simp [hl,hr] <;> ring

/-- Averaging all original path signs replaces the sink sum by the
same values at source terminals, with a second moment proportional
to the original expected number of physical cuts. -/
theorem sinkSourceSignResidual_window_sq_le
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (W : Finset (PhysicalBond d)) (a : PhysicalBond d → State d)
    (ha : ∀ r ∈ W, physicalBond (a r) = r)
    (value : PhysicalBond d → ℂ) (hf : ∀ r, ‖value r‖ ≤ 1)
    (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ∀ v, ‖ℓ v‖ ≤ ‖v‖) :
    (∫ z, (∑ r ∈ W, ℓ (sinkSourceSignResidual rank (a r) (value r) z))^2
      ∂doubleSourceSampleLaw d p rate) ≤ 2304 * ((W.card : ℝ) * (rate : ℝ)) := by
  let μ := doubleSourceSampleLaw d p rate
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ doubleSourceSampleLaw cutSampleLaw; infer_instance
  let payoff (r q : PhysicalBond d) := if q = physicalBond (a r) then value r else 0
  let X (z : DoubleSourceSample d) := ∑ r ∈ W,
    ℓ (originalTerminalSignResidual rank (a r) (payoff r) z)
  let Y (z : DoubleSourceSample d) := X (flipDoubleSourceBits z)
  have hpay (r b : PhysicalBond d) : ‖payoff r b‖ ≤ 1 := by
    dsimp only [payoff]
    split
    · exact hf r
    · simp
  have hN (r : PhysicalBond d) (z : DoubleSourceSample d) :
      ‖originalTerminalSignResidual rank (a r) (payoff r) z‖ ≤ 12 := by
    unfold originalTerminalSignResidual
    split
    · exact trueExitDoubleSourceResidual_norm_le _ _ _ _ _ (hpay r) _
    · simp
  have hX : Measurable X :=
    Finset.measurable_sum _ fun r _ => ℓ.continuous.measurable.comp
      (measurable_originalTerminalSignResidual rank (a r) (payoff r))
  have hnorm (z : DoubleSourceSample d) : ‖X z‖ ≤ (W.card : ℝ) * 12 := by
    exact (norm_sum_le _ _).trans (by
      calc
        _ ≤ ∑ _ ∈ W, (12 : ℝ) :=
          Finset.sum_le_sum fun r _ => (hℓ _).trans (hN r z)
        _ = _ := by simp [nsmul_eq_mul])
  have hXX : Integrable (fun z => (X z)^2) μ := by
    refine Integrable.of_bound (hX.pow_const 2).aestronglyMeasurable (((W.card : ℝ)*12)^2) ?_
    exact ae_of_all _ fun z => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hnorm z) _
  have hflip := flipDoubleSourceBits_preserves (d := d) p rate
  have hYY : Integrable (fun z => (Y z)^2) μ := hflip.integrable_comp_of_integrable hXX
  have hEq : (∫ z, (Y z)^2 ∂μ) = ∫ z, (X z)^2 ∂μ := by
    have hm : AEStronglyMeasurable (fun z => (X z)^2) (μ.map flipDoubleSourceBits) := by
      rw [hflip.map_eq]
      exact hXX.aestronglyMeasurable
    have he := integral_map hflip.measurable.aemeasurable hm
    rw [hflip.map_eq] at he
    exact he.symm
  have hbound := originalTerminalSignResidual_window_sq_le p rate hpos rank W a ha payoff hpay ℓ hℓ
  have hcompare (z : DoubleSourceSample d) :
      (∑ r ∈ W, ℓ (sinkSourceSignResidual rank (a r) (value r) z))^2 ≤
        2 * (X z)^2 + 2 * (Y z)^2 := by
    have he : (∑ r ∈ W, ℓ (sinkSourceSignResidual rank (a r) (value r) z)) = X z - Y z := by
      simp only [sinkSourceSignResidual,map_sub,Finset.sum_sub_distrib,X,Y,payoff]
    rw [he]
    nlinarith [sq_nonneg (X z + Y z)]
  calc
    _ ≤ ∫ z, 2 * (X z)^2 + 2 * (Y z)^2 ∂μ := by
      apply integral_mono _ ((hXX.const_mul 2).add (hYY.const_mul 2)) hcompare
      have hsum : (fun z => (∑ r ∈ W, ℓ (sinkSourceSignResidual rank (a r) (value r) z))^2) =
          (fun z => (X z - Y z)^2) := by
        funext z
        simp only [sinkSourceSignResidual,map_sub,Finset.sum_sub_distrib,X,Y,payoff]
      rw [hsum]
      apply Integrable.mono' ((hXX.const_mul 2).add (hYY.const_mul 2))
        ((hX.sub (hX.comp hflip.measurable)).pow_const 2).aestronglyMeasurable
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        change (X z - Y z)^2 ≤ 2 * (X z)^2 + 2 * (Y z)^2
        nlinarith [sq_nonneg (X z + Y z)]
    _ = 4 * ∫ z, (X z)^2 ∂μ := by
      rw [integral_add (hXX.const_mul 2) (hYY.const_mul 2),integral_const_mul,integral_const_mul,hEq]
      ring
    _ ≤ _ := by
      change (∫ z, (X z)^2 ∂μ) ≤ 576 * ((W.card : ℝ) * (rate : ℝ)) at hbound
      linarith

end LorentzMirror.Homogenization
