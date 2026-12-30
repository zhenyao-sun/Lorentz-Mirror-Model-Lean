import LorentzMirror.Escape.Retention.MarkedMatchingPosterior
import Mathlib.Probability.Independence.Integration

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory ENNReal BigOperators

private theorem posteriorFlag_floor (d : ℕ) {p : ℝ} (hp : p ∈ Set.Ioc 0 1) (m : Matching d) :
    ENNReal.ofReal p*(Fintype.card (Matching d):ℝ≥0∞)⁻¹ ≤
      ((markedSiteLaw d p)[|Prod.snd ⁻¹' {m}]).map (Prod.fst : Bool × Matching d → Bool) {true} := by
  rw [Measure.map_apply measurable_fst (measurableSet_singleton true)]
  refine le_trans ?_ (straightPosteriorFlag_le_markedSite_posterior d hp m)
  unfold straightPosteriorFlag
  rw [markedSiteLaw_cond_mark_given_matching,density_of_mem ⟨hp.1.le,hp.2⟩]
  have hprob : siteLaw d p {Matching.straight d} ≤ 1 := prob_le_one
  have hi : (1:ℝ≥0∞) ≤ (siteLaw d p {Matching.straight d})⁻¹ := by
    simpa using ENNReal.inv_le_inv.mpr hprob
  calc
    _ = 1*(ENNReal.ofReal p*(Fintype.card (Matching d):ℝ≥0∞)⁻¹) := (one_mul _).symm
    _ ≤ _ := by gcongr

private theorem flagWeight_integral_le (ν : Measure Bool) [IsProbabilityMeasure ν] {q : ℝ}
    (hq : 0 ≤ q) (hflag : ENNReal.ofReal q ≤ ν {true}) :
    (∫⁻ b, if b then ENNReal.ofReal (Real.exp (-1)) else 1 ∂ν) ≤
      ENNReal.ofReal (Real.exp (-q/2)) := by
  let e := Real.exp (-1)
  have hexp : e ≤ 1/2 := by
    rw [show e = (Real.exp 1)⁻¹ by simp [e,Real.exp_neg]]
    have h := Real.add_one_le_exp 1
    rw [one_div]
    exact (inv_le_inv₀ (Real.exp_pos 1) (show 0 < (2:ℝ) by norm_num)).mpr (by linarith)
  let T : Set Bool := {true}
  have hT : MeasurableSet T := measurableSet_singleton _
  have hTc : MeasurableSet Tᶜ := hT.compl
  have he : (fun b : Bool => if b then ENNReal.ofReal e else 1) =
      fun b => T.indicator (fun _ => ENNReal.ofReal e) b + Tᶜ.indicator (fun _ => 1) b := by
    funext b
    cases b <;> simp [T]
  change (∫⁻ b, (if b then ENNReal.ofReal e else 1) ∂ν) ≤ _
  rw [he,lintegral_add_left (measurable_const.indicator hT)]
  rw [lintegral_indicator hT,lintegral_indicator hTc,lintegral_const,lintegral_const,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,one_mul]
  have hf : ENNReal.ofReal e*ν T ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hf,measure_ne_top _ _⟩)
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_add hf (measure_ne_top _ _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _),ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hsum : (ν T).toReal+(ν Tᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),measure_add_measure_compl hT,measure_univ]
    rfl
  have hq' : q ≤ (ν T).toReal := by
    have hh := ENNReal.toReal_mono (measure_ne_top ν T) hflag
    simpa [ENNReal.toReal_ofReal hq] using hh
  have hz := mul_le_mul_of_nonneg_right hexp (ENNReal.toReal_nonneg (a := ν T))
  linarith only [Real.add_one_le_exp (-q/2),hsum,hq',hz]

/-- Independent flags with a common lower bound on their true
probabilities have an exponentially small lower tail. -/
theorem probability_flagCut_lowerTail {ι : Type*} [Fintype ι]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)] (sites : Finset ι)
    {q : ℝ} (hq : 0 ≤ q) (hν : ∀ i, ENNReal.ofReal q ≤ ν i {true})
    (a : ℕ) (ha : (a:ℝ) ≤ q*(sites.card:ℝ)/4) :
    Measure.pi ν {flags | (sites.filter fun i => flags i).card ≤ a} ≤
      ENNReal.ofReal (Real.exp (-q*(sites.card:ℝ)/4)) := by
  let μ := Measure.pi ν
  let E := {v : ι → Bool | (sites.filter fun i => v i).card ≤ a}
  let w (b : Bool) := if b then ENNReal.ofReal (Real.exp (-1)) else 1
  let F (v : ι → Bool) := ∏ i ∈ sites, w (v i)
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hw : Measurable w := Measurable.of_discrete
  have hf : Measurable F := by
    unfold F
    exact Finset.measurable_prod _ (fun i _ => hw.comp (measurable_pi_apply i))
  have hW (v : ι → Bool) : F v = ENNReal.ofReal (Real.exp (-(sites.filter fun i => v i).card)) := by
    simp only [F,w]
    rw [Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    congr 2
    ring
  have hI : (∫⁻ v, F v ∂μ) ≤ ENNReal.ofReal (Real.exp (-q*(sites.card:ℝ)/2)) := by
    let X (i : ι) (v : ι → Bool) := w (v i)
    have hX : iIndepFun X μ := iIndepFun_pi (fun _ => hw.aemeasurable)
    have hm (i : ι) : Measurable (X i) := hw.comp (measurable_pi_apply i)
    change (∫⁻ v, ∏ i ∈ sites, X i v ∂μ) ≤ _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun sites X hX hm]
    calc
      _ ≤ ∏ _ ∈ sites, ENNReal.ofReal (Real.exp (-q/2)) := by
        refine Finset.prod_le_prod' fun i _ => ?_
        change (∫⁻ v, w (v i) ∂μ) ≤ _
        rw [← lintegral_map hw (measurable_pi_apply i),Measure.pi_map_eval]
        simpa only [measure_univ,Finset.prod_const_one,one_smul,w] using flagWeight_integral_le (ν i) hq (hν i)
      _ = _ := by
        rw [Finset.prod_const,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
        congr 2
        ring
  have he : μ E ≤ ENNReal.ofReal (Real.exp (a:ℝ)) * ∫⁻ v, F v ∂μ := by
    rw [← lintegral_const_mul _ hf,← Measure.restrict_apply_univ,← mul_one (μ.restrict E Set.univ),
      mul_comm,← lintegral_const,← lintegral_indicator hE]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ E
    · rw [Set.indicator_of_mem hv,hW,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      have hv' : ((sites.filter fun i => v i).card:ℝ) ≤ (a:ℝ) := by exact_mod_cast hv
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact Real.one_le_exp_iff.mpr (by linarith)
    · rw [Set.indicator_of_notMem hv]
      exact zero_le
  change μ E ≤ _
  calc
    _ ≤ ENNReal.ofReal (Real.exp (a:ℝ))*∫⁻ v, F v ∂μ := he
    _ ≤ ENNReal.ofReal (Real.exp (a:ℝ))*ENNReal.ofReal (Real.exp (-q*(sites.card:ℝ)/2)) := by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

/-- After the entire original matching profile defining a chosen
finite set of witnesses has been pinned, the marks on that set still
satisfy an exponential lower-tail bound. The chosen set may vary
with the pinned matching profile. -/
theorem markedMatchingProfile_cut_tail {d : ℕ} {p : ℝ} (hp : p ∈ Set.Ioc 0 1)
    {ambient : Finset (Site d)} (record : ambient → Matching d)
    (sites : Finset ↥ambient) (a : ℕ)
    (ha : (a:ℝ) ≤ (p/(Fintype.card (Matching d):ℝ))*(sites.card:ℝ)/4) :
    let cell := ambient.restrict (π := fun _ => Bool × Matching d) ⁻¹'
      Set.pi Set.univ (fun i => (Prod.snd : Bool × Matching d → Matching d) ⁻¹' {record i})
    ((markedEnvironmentLaw d p)[|cell]) {η | (sites.filter fun i => (η i.val).1).card ≤ a} ≤
      ENNReal.ofReal (Real.exp (-(p/(Fintype.card (Matching d):ℝ))*(sites.card:ℝ)/4)) := by
  intro cell
  let ν (i : ↥ambient) :=
    ((markedSiteLaw d p)[|Prod.snd ⁻¹' {record i}]).map (Prod.fst : Bool × Matching d → Bool)
  haveI hν (i : ↥ambient) : IsProbabilityMeasure (ν i) := by
    unfold ν
    have hpos : markedSiteLaw d p (Prod.snd ⁻¹' {record i}) ≠ 0 := by
      rw [← Measure.map_apply measurable_snd (measurableSet_singleton _),markedSiteLaw_map_matching]
      exact siteLaw_matching_singleton_pos d hp _
    haveI : IsProbabilityMeasure ((markedSiteLaw d p)[|Prod.snd ⁻¹' {record i}]) :=
      cond_isProbabilityMeasure hpos
    exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have hc : 0 < (Fintype.card (Matching d):ℝ) := by exact_mod_cast Fintype.card_pos
  have hf (i : ↥ambient) : ENNReal.ofReal (p/(Fintype.card (Matching d):ℝ)) ≤ ν i {true} := by
    rw [ENNReal.ofReal_div_of_pos hc,ENNReal.ofReal_natCast,div_eq_mul_inv]
    exact posteriorFlag_floor d hp (record i)
  have hproject : Measurable (fun η : Site d → Bool × Matching d => fun i : ↥ambient => (η i.val).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i.val)
  let E := {v : ↥ambient → Bool | (sites.filter fun i => v i).card ≤ a}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  change ((markedEnvironmentLaw d p)[|cell]) ((fun η i => (η i.val).1) ⁻¹' E) ≤ _
  rw [← Measure.map_apply hproject hE,markedMatchingProfile_cond_flags]
  exact probability_flagCut_lowerTail ν sites (div_nonneg hp.1.le hc.le) hf a ha

end LorentzMirror.Retention
