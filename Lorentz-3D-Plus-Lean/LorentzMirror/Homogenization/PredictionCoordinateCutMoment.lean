import LorentzMirror.Homogenization.PredictionOrderedEnergy
import LorentzMirror.Moments.TwoCutBoxComparison

open Filter MeasureTheory Set
open scoped Classical Topology unitInterval ENNReal BigOperators

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d : ℕ}

private theorem boxCoordinate_nonneg (i : Fin d) (V : Finset (Site d))
    (x : Site d) (v : Port d) (z : CutSampleSpace d) :
    0 ≤ boxCoordinateAt i V x v z := readoutCoordinateEnergy_nonneg _ _ _

private theorem cutBoxCoordinate_nonneg (i : Fin d) (V : Finset (Site d))
    (x : Site d) (v : Port d) (z : CutSampleSpace d) :
    0 ≤ cutBoxCoordinateAt i V x v z := by
  unfold cutBoxCoordinateAt
  split
  · exact boxCoordinate_nonneg _ _ _ _ _
  · exact le_rfl

private theorem integral_cutBoxCoordinatePower_tendsto (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (i : Fin d) (v : Port d) :
    Tendsto (fun V : Finset (Site d) =>
      ∫ z, (cutBoxCoordinateAt i V 0 v z)^(41/40 : ℝ) ∂cutSampleLaw d p rate) atTop
      (𝓝 (∫ z, (infiniteCoordinateAt i 0 v z)^(41/40 : ℝ) ∂cutSampleLaw d p rate)) := by
  let a : State d := reverseState (0,v)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => (terminalTime z.1 (infiniteKept z.2) a + 1 : ℝ)^3)
  · exact Eventually.of_forall fun V =>
      ((measurable_cutBoxCoordinateAt i V 0 v).pow_const (41/40 : ℝ)).aestronglyMeasurable
  · refine Eventually.of_forall fun V =>
      (norm_cutBoxCoordinateAt_domination p rate hr i V 0 v).mono fun z hz => ?_
    let T := (terminalTime z.1 (infiniteKept z.2) a + 1 : ℝ)
    have hT : 1 ≤ T := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hnn : 0 ≤ cutBoxCoordinateAt i V 0 v z := by
      unfold cutBoxCoordinateAt boxCoordinateAt
      split
      · exact readoutCoordinateEnergy_nonneg _ _ _
      · exact le_rfl
    rw [Real.norm_of_nonneg hnn] at hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
    refine (Real.rpow_le_rpow hnn hz (by norm_num)).trans ?_
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hT)]
    exact (Real.rpow_le_rpow_of_exponent_le hT (show (2:ℝ)*(41/40:ℝ) ≤ 3 by norm_num)).trans_eq
      (Real.rpow_natCast T 3)
  · exact infiniteTerminalTime_integrable_pow p rate hr a 3
  · filter_upwards [infiniteTerminalTraversal_prod_ae p rate hr a] with z hz
    apply tendsto_nhds_of_eventually_eq
    by_cases hc : z.2 (physicalBond (0,v)) = true
    · obtain ⟨n,hn⟩ := hz (by simpa [a] using hc)
      filter_upwards [eventually_finset_terminalReadout_eq z.1 z.2 hn] with V hV
      simp only [cutBoxCoordinateAt, hc, ite_true, boxCoordinateAt, infiniteCoordinateAt]
      exact congrArg (fun q => (readoutCoordinateEnergy i a q)^(41/40:ℝ)) hV
    · exact Eventually.of_forall fun V => congrArg (fun q : ℝ => q^(41/40:ℝ)) (by
        simpa [cutBoxCoordinateAt, hc] using infiniteCoordinateAt_eq_on_cut i 0 v z)

private theorem integral_cutBoxCoordinatePower_rebase (p : ℝ) (rate : I) (i : Fin d)
    (V : Finset (Site d)) (x : Site d) (v : Port d) :
    (∫ z, (cutBoxCoordinateAt i V x v z)^(41/40 : ℝ) ∂cutSampleLaw d p rate) =
      ∫ z, (cutBoxCoordinateAt i (rebaseBox V x) 0 v z)^(41/40 : ℝ) ∂cutSampleLaw d p rate := by
  have h := translateCutSample_preserves p rate x
  nth_rw 2 [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable
    ((measurable_cutBoxCoordinateAt i (rebaseBox V x) 0 v).pow_const (41/40 : ℝ)).aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun z => congrArg (fun u : ℝ => u^(41/40:ℝ)) ?_
  have hc : physicalBond (x,v) = shiftBond x (physicalBond (0,v)) := by
    rw [← physicalBond_shiftState]
    simp [shiftState]
  unfold cutBoxCoordinateAt
  rw [hc]
  change (if z.2 (shiftBond x (physicalBond (0,v))) = true then boxCoordinateAt i V x v z else 0) =
    if z.2 (shiftBond x (physicalBond (0,v))) = true then
      boxCoordinateAt i (rebaseBox V x) 0 v (translateCutSample x z) else 0
  rw [boxCoordinateAt_rebase]

private theorem finiteCoordinatePower_sum_le (i : Fin d) (V : Finset (Site d))
    (z : FiniteSample V) :
    (∑ x : V, ∑ v : Port d, (finiteCoordinateAt i V x.val v z)^(41/40 : ℝ)) ≤
      2 * sampledTerminalMoment V (41/20 : ℝ) z := by
  let W := sampleVolume V z.2
  let ω := extendSample V z.1
  have he : ∑ t : W.Terminal, (((W.terminalDisplacement ω t) i)^2)^(41/40 : ℝ) =
      ∑ x : V, ∑ v : Port d, (finiteCoordinateAt i V x.val v z)^(41/40 : ℝ) := by
    simp_rw [← readoutCoordinateEnergy_cutVolume]
    change (∑ t : W.Terminal, (finiteCoordinateAt i V t.val.1.val t.val.2 z)^(41/40:ℝ)) = _
    rw [← Fintype.sum_prod_type' (fun (x : V) (v : Port d) => (finiteCoordinateAt i V x.val v z)^(41/40:ℝ))]
    rw [← Finset.sum_subtype (p := W.IsTerminated)
      (Finset.univ.filter W.IsTerminated) (by simp)
      (fun a : W.PortAt => (finiteCoordinateAt i V a.1.val a.2 z)^(41/40:ℝ))]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with h
    · rfl
    · have hk : physicalBond (reverseState a.state) ∈ keptBonds V W.cuts := by
        rw [physicalBond_reverseState]
        exact not_not.mp ((not_congr (W.terminated_iff_not_kept a)).mp h)
      have he : terminalReadout ω (keptBonds V W.cuts) (reverseState a.state) = none := by
        rcases hh : terminalReadout ω (keptBonds V W.cuts) (reverseState a.state) with
          _ | ⟨n,b⟩
        · rfl
        · exact False.elim ((terminalReadout_eq_some_iff.mp hh).1.entry hk)
      change 0 = (readoutCoordinateEnergy i _ (terminalReadout ω (keptBonds V W.cuts)
        (reverseState a.state)))^(41/40:ℝ)
      rw [he]
      simp [readoutCoordinateEnergy,Real.zero_rpow (by norm_num : (41/40:ℝ) ≠ 0)]
  rw [← he]
  change _ ≤ 2 * ((∑ t : W.Terminal, ‖W.terminalDisplacement ω t‖^(41/20 : ℝ)) / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply Finset.sum_le_sum
  intro t _
  rw [← sq_abs,← Real.rpow_natCast_mul (abs_nonneg _)]
  norm_num
  exact Real.rpow_le_rpow (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (W.terminalDisplacement ω t) i) (by norm_num)

private theorem integral_cutBoxCoordinatePower_sum_le (p : ℝ) (rate : I) (i : Fin d)
    (V U : Finset (Site d)) (hU : U ⊆ V) (v : Port d) :
    (∑ x ∈ U, ∫ z, (cutBoxCoordinateAt i V x v z)^(41/40 : ℝ) ∂cutSampleLaw d p rate) ≤
      2 * expectedTerminalMoment V (41/20 : ℝ) p rate := by
  let f (x : V) (w : Port d) (z : FiniteSample V) := (finiteCoordinateAt i V x.val w z)^(41/40:ℝ)
  have hf (x : V) (w : Port d) : Integrable (f x w) (finiteLaw V p rate) :=
    (SimpleFunc.ofFinite (f x w)).integrable_of_isFiniteMeasure
  have hF (x : Site d) (hx : x ∈ V) :
      (∫ z, (cutBoxCoordinateAt i V x v z)^(41/40 : ℝ) ∂cutSampleLaw d p rate) ≤
        ∫ z, f ⟨x,hx⟩ v z ∂finiteLaw V p rate := by
    have hi : Integrable (f ⟨x,hx⟩ v) ((cutSampleLaw d p rate).map (restrictCutSample V)) := by
      rw [restrictCutSample_map]
      exact hf ⟨x,hx⟩ v
    have he := integral_map (measurable_restrictCutSample V).aemeasurable hi.aestronglyMeasurable
    rw [restrictCutSample_map] at he
    rw [he]
    refine integral_mono_of_nonneg
      (ae_of_all _ fun z => Real.rpow_nonneg (cutBoxCoordinate_nonneg i V x v z) _)
      (hi.comp_aemeasurable (measurable_restrictCutSample V).aemeasurable) ?_
    refine ae_of_all _ fun z => ?_
    change (cutBoxCoordinateAt i V x v z)^(41/40:ℝ) ≤
        (finiteCoordinateAt i V x v (restrictCutSample V z))^(41/40:ℝ)
    rw [finiteCoordinateAt_restrict i V hx v]
    unfold cutBoxCoordinateAt
    split
    · rfl
    · rw [Real.zero_rpow (by norm_num : (41/40:ℝ) ≠ 0)]
      exact Real.rpow_nonneg (boxCoordinate_nonneg _ _ _ _ _) _
  calc
    _ ≤ ∑ x ∈ V, ∫ z, (cutBoxCoordinateAt i V x v z)^(41/40 : ℝ) ∂cutSampleLaw d p rate :=
      Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ =>
        integral_nonneg fun _ => Real.rpow_nonneg (cutBoxCoordinate_nonneg _ _ _ _ _) _
    _ ≤ ∑ x : V, ∑ w : Port d, ∫ z, f x w z ∂finiteLaw V p rate := by
      rw [Finset.sum_subtype (p := fun x => x ∈ V) V (fun _ => Iff.rfl)
        (fun x => ∫ z, (cutBoxCoordinateAt i V x v z)^(41/40:ℝ) ∂cutSampleLaw d p rate)]
      apply Finset.sum_le_sum
      intro x _
      exact (hF x.val x.property).trans (Finset.single_le_sum (f := fun w => ∫ z, f x w z ∂_)
        (fun w _ => integral_nonneg fun z => Real.rpow_nonneg (by
          unfold finiteCoordinateAt
          exact readoutCoordinateEnergy_nonneg _ _ _) _) (Finset.mem_univ v))
    _ ≤ _ := by
      have hs (x : V) : (∑ w : Port d, ∫ z, f x w z ∂finiteLaw V p rate) =
          ∫ z, ∑ w : Port d, f x w z ∂finiteLaw V p rate :=
        (integral_finsetSum _ (fun w _ => hf x w)).symm
      simp_rw [hs]
      rw [← integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun w _ => hf x w)]
      rw [expectedTerminalMoment,← integral_const_mul]
      exact integral_mono (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun w _ => hf x w)
        ((integrable_sampledTerminalMoment V (41/20:ℝ) p rate).const_mul 2) (finiteCoordinatePower_sum_le i V)

/-- The finite uniform endpoint estimate controls every actual
infinite-volume coordinate moment at the inherited power. The box
limit removes only the boundary fraction at each fixed cut rate. -/
theorem infiniteCoordinateMoment_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hM : UniformCutMomentEstimate d B b p) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (rate : I), 0 < (rate : ℝ) → (rate : ℝ) ≤ p → ∀ v : Port d,
      (∫ z, (infiniteCoordinateAt i 0 v z)^(41/40 : ℝ) ∂cutSampleLaw d p rate) ≤
        C * (rate : ℝ)^(-(1/40) : ℝ) := by
  obtain ⟨C,hC,hbound⟩ := hM
  refine ⟨2*C, by positivity, fun rate hr hrp v => ?_⟩
  let A := ∫ z, (infiniteCoordinateAt i 0 v z)^(41/40 : ℝ) ∂cutSampleLaw d p rate
  change A ≤ _
  apply le_of_forall_pos_le_add
  intro ε hε
  have ht := integral_cutBoxCoordinatePower_tendsto p rate hr i v
  rw [Metric.tendsto_nhds] at ht
  obtain ⟨W,hW⟩ := eventually_atTop.mp (ht ε hε)
  let Wi := insert v.displacement W
  let k (n : ℕ) := B*b^n
  let U (n : ℕ) := cube d (k n) \ badCubeSites Wi (k n)
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) (tendsto_pow_atTop_atTop_of_one_lt hb)
    exact Nat.le_mul_of_pos_left _ hB
  have hcard (n : ℕ) : ((cube d (k n)).card : ℝ) ≠ 0 := by
    rw [card_cube]
    exact_mod_cast (pow_ne_zero _ (Nat.mul_ne_zero hB.ne' (pow_ne_zero _ (by omega : b ≠ 0))))
  have hfrac : Tendsto (fun n => (U n).card / ((cube d (k n)).card : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((badCubeSites_fraction_tendsto_zero Wi).comp hk)
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have hs : badCubeSites Wi (k n) ⊆ cube d (k n) := Finset.filter_subset _ _
    change 1 - ((badCubeSites Wi (k n)).card : ℝ) / ((cube d (k n)).card : ℝ) = _
    unfold U
    rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs),sub_div,
      div_self (hcard n)]
  have hineq (n : ℕ) :
      ((U n).card / ((cube d (k n)).card : ℝ)) * (A-ε) ≤
        (2*C) * (rate : ℝ)^(-(1/40) : ℝ) := by
    have h₁ (x : Site d) (hx : x ∈ U n) :
        A-ε ≤ ∫ z, (cutBoxCoordinateAt i (cube d (k n)) x v z)^(41/40 : ℝ)
          ∂cutSampleLaw d p rate := by
      have hs : Wi ⊆ rebaseBox (cube d (k n)) x := by
        by_contra h
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,h⟩)
      rw [integral_cutBoxCoordinatePower_rebase]
      have ht := hW (rebaseBox (cube d (k n)) x) (fun y hy => hs (by simp [Wi,hy]))
      rw [Real.dist_eq] at ht
      exact sub_le_iff_le_add.mpr (by linarith [(abs_lt.mp ht).1])
    have hsum := (Finset.sum_le_sum fun x hx => h₁ x hx).trans
      (integral_cutBoxCoordinatePower_sum_le p rate i (cube d (k n)) (U n) Finset.sdiff_subset v)
    have hm := hbound n rate hr hrp
    rw [show (1-(41/20:ℝ)/2) = -(1/40) by norm_num] at hm
    have hpos : 0 < ((cube d (k n)).card : ℝ) := (Nat.cast_nonneg _).lt_of_ne' (hcard n)
    have hsum' := hsum.trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
    have hf := div_le_div_of_nonneg_right hsum' hpos.le
    rw [Finset.sum_const,nsmul_eq_mul,card_cube,Nat.cast_pow] at hf
    rw [card_cube,Nat.cast_pow]
    have hkpos : (0 : ℝ) < (k n : ℝ)^d :=
      pow_pos (Nat.cast_pos.mpr (Nat.mul_pos hB (pow_pos (by omega : 0 < b) _))) _
    convert hf using 1 <;> field_simp [hkpos.ne'] <;> ring
  have hlim := le_of_tendsto (hfrac.mul_const (A-ε)) (Eventually.of_forall hineq)
  rw [one_mul] at hlim
  linarith

end
end LorentzMirror.Homogenization
