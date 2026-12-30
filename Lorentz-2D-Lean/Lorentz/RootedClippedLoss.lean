module

public import Lorentz.RootedRouteSubcut

@[expose] public section

namespace Lorentz.Geometry

open Surgery Function MeasureTheory
open scoped Classical

theorem rootedAnnularRouteFailure_subset_clippedGaps {i choices : ℕ} (hi : 9 ≤ i+1) :
    rootedAnnularRouteFailure i choices ⊆
      ⋃ g : Fin 9, {ω | (rootedClippedPaths (2^(i+1)-1) ω g).card < choices} := by
  intro ω hw
  by_contra hn
  let r := 2^(i+1)-1
  let field := Adaptive.extendFilling (square 0 r) (fun x => ω x)
  have hOpen : field ∈ rootedExitEvent (i+1) :=
    (rootedExitEvent_congr_of_agree_inside (i+1) (fun x hx =>
      (Adaptive.extendFilling_apply (fun x => ω x) ⟨x,hx⟩).symm)).mp hw.1
  obtain ⟨A⟩ := rootedAnnularArms_nonempty (by omega) hOpen
  have hP : choices ≤ (rootedClippedPaths r field A.gap).card := by
    by_contra! h
    rw [rootedClippedPaths_card_extend] at h
    exact hn (Set.mem_iUnion.mpr ⟨A.gap,h⟩)
  rw [rootedClippedPaths_card_eq_oriented] at hP
  apply hw.2
  exact ⟨⟨A,rootedClippedOrientedStarts r field A.gap,hP,
    fun a ha => RootedClippedRoute.evidence hi ((Finset.mem_filter.mp ha).2)⟩⟩

/-- The one-gap lower tail at half the mean for the physical clipped
count. The canonical and oriented counts have the same cardinality. -/
theorem rootedClippedPaths_lower_tail_half_mean (r : ℕ) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (g : Fin 9) (m : ℝ) (hmean : 2*m ≤ ∫ ω, ((rootedClippedPaths r ω g).card : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real {ω | (rootedClippedPaths r ω g).card < ⌈m⌉₊} ≤ Real.exp (-m/768) := by
  let sites := square 0 r
  let C := LocalCounts.windowCount (fun _ : CutStub sites => ()) (fun _ => sites) id
    (fun _ => rootedClippedTraceTest r g)
  have hC (ω : Config) : (rootedClippedPaths r ω g).card = C ω :=
    rootedClippedPaths_card_eq_windowCount r ω g
  have hm : 2*m ≤ ∫ ω, (C ω : ℝ) ∂iidLaw q hq := by simpa only [hC] using hmean
  have htail := LocalCounts.windowCount_lower_tail_half_scale (sites := sites)
    (fun _ : CutStub sites => ()) (fun _ => sites) id (fun _ => rootedClippedTraceTest r g)
    (fun _ _ hx => hx) (fun u v hne => (hne (Subsingleton.elim u v)).elim)
    (fun _ _ he => LocalCounts.stub_eq_of_dart_eq he) q hq (2*m) hm
  have hsub : {ω | (rootedClippedPaths r ω g).card < ⌈m⌉₊} ⊆ {ω | (C ω : ℝ) ≤ (2*m)/2} := by
    intro ω hω
    change (C ω : ℝ) ≤ (2*m)/2
    have hlt : (C ω : ℝ) < m := by
      by_contra! hn
      exact (not_le_of_gt hω) (Nat.ceil_le.mpr (by simpa only [hC] using hn))
    linarith
  have h := (measureReal_mono hsub (measure_ne_top _ _)).trans htail
  simpa only [show -(2*m)/1536 = -m/768 by ring] using h

theorem rootedAnnularRouteFailure_of_clipped_means {i : ℕ} (hi : 9 ≤ i+1)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (m : ℝ)
    (hmean : ∀ g, 2*m ≤ ∫ ω, ((rootedClippedPaths (2^(i+1)-1) ω g).card : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real (rootedAnnularRouteFailure i ⌈m⌉₊) ≤ 9 * Real.exp (-m/768) := by
  calc
    _ ≤ (iidLaw q hq).real (⋃ g : Fin 9, {ω | (rootedClippedPaths (2^(i+1)-1) ω g).card < ⌈m⌉₊}) :=
      measureReal_mono (rootedAnnularRouteFailure_subset_clippedGaps hi) (measure_ne_top _ _)
    _ ≤ ∑ g : Fin 9, (iidLaw q hq).real {ω | (rootedClippedPaths (2^(i+1)-1) ω g).card < ⌈m⌉₊} :=
      measureReal_iUnion_fintype_le _
    _ ≤ 9 * Real.exp (-m/768) := by
      simpa using (Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
        rootedClippedPaths_lower_tail_half_mean _ q hq g m (hmean g))

/-- Uniform coefficient for the clipped-route lower loss bound. -/
noncomputable def clippedRootedLossRate (q c B : ℝ) : ℝ :=
  let A := B*(2:ℝ)^9
  let M := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ)
  let C := 32*9*(2*M*A+4)^2*(finiteEnergy q).toReal^2
  min (c/C) (min (c/768) (M*A/192))

private theorem backwardPackingBound_one_le (q : ℝ) (hq : 0 < q ∧ q < 1) {B : ℝ}
    (hback : ArmCollisionSums.BackwardPackingBound q hq B) : 1 ≤ B := by
  have h := hback 0 0 le_rfl
  apply le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le (one_le_κ q hq 0))
  simpa using h

private theorem clippedRootedLossRate_pos (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B) : 0 < clippedRootedLossRate q c B := by
  have hEnergy : 0 < (finiteEnergy q).toReal := by
    have hpos := lt_min (sub_pos.mpr hq.2) (half_pos hq.1)
    rw [finiteEnergy,ENNReal.toReal_inv,ENNReal.toReal_ofReal hpos.le]
    exact inv_pos.mpr hpos
  have hM : 0 < (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold clippedRootedLossRate
  exact lt_min (div_pos hc (by positivity)) (lt_min (by positivity) (by positivity))

theorem rootedLoss_of_clipped_route_mean (q : ℝ) (hq : 0 < q ∧ q < 1) {i : ℕ}
    (hi : 9 ≤ i+1) {c B : ℝ} (hc : 0 < c)
    (hback : ArmCollisionSums.BackwardPackingBound q hq B)
    (hm : ∀ g : Fin 9, 2*(c*κ q hq (i+1)) ≤
      ∫ ω, ((rootedClippedPaths (2^(i+1)-1) ω g).card : ℝ) ∂iidLaw q hq) :
    let γ := clippedRootedLossRate q c B
    γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - 10 * Real.exp (-γ * κ q hq (i+1))) ≤
      rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
  let A := B * (2 : ℝ)^9
  have hA : 0 < A := mul_pos (zero_lt_one.trans_le (backwardPackingBound_one_le q hq hback))
    (by positivity)
  have hlag := hback (i+1-9) (i+1) (by omega)
  rw [show i+1-(i+1-9) = 9 by omega] at hlag
  have h := rootedLoss_of_route_failure_exp_bound q hq i hi ⌈c*κ q hq (i+1)⌉₊
    hc hA (by positivity : 0 < c/768) (by norm_num : (0:ℝ) ≤ 1)
    (Nat.le_ceil _) hlag (by
      simpa only [one_mul,show -(c*κ q hq (i+1))/768 = -(c/768)*κ q hq (i+1) by ring] using
        rootedAnnularRouteFailure_of_clipped_means hi q hq (c*κ q hq (i+1)) hm)
  simpa only [clippedRootedLossRate,show 9*(1:ℝ)+1=10 by norm_num] using h.2

/-- The route producer only needs its estimate above a fixed packing
threshold. At smaller packing means a larger exponential prefactor
absorbs the entire outer exit probability. -/
theorem rootedLoss_eventually_of_clipped_route_mean_above (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c B K : ℝ} (hc : 0 < c)
    (hback : ArmCollisionSums.BackwardPackingBound q hq B)
    (hmean : ∀ᶠ i : ℕ in Filter.atTop, K ≤ κ q hq (i+1) →
      ∀ g : Fin 9, 2*(c*κ q hq (i+1)) ≤
        ∫ ω, ((rootedClippedPaths (2^(i+1)-1) ω g).card : ℝ) ∂iidLaw q hq) :
    ∃ γ C : ℝ, 0 < γ ∧ ∀ᶠ i : ℕ in Filter.atTop,
      γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - C * Real.exp (-γ * κ q hq (i+1))) ≤
        rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
  let γ := clippedRootedLossRate q c B
  let C := max 10 (Real.exp (γ*K))
  have hγ : 0 < γ := clippedRootedLossRate_pos q hq hc
    (zero_lt_one.trans_le (backwardPackingBound_one_le q hq hback))
  refine ⟨γ,C,hγ,?_⟩
  filter_upwards [hmean,Filter.eventually_ge_atTop (8 : ℕ)] with i hm hi
  let k := κ q hq (i+1)
  have hk : 0 < k := zero_lt_one.trans_le (one_le_κ q hq (i+1))
  by_cases hK : K ≤ k
  · have he := rootedLoss_of_clipped_route_mean q hq (by omega : 9 ≤ i+1) hc hback (hm hK)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)) _)
      (by positivity : 0 ≤ γ/k)).trans he
  · have hE : 1 ≤ C*Real.exp (-γ*k) := by
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (γ*(K-k)) := Real.exp_le_exp.mpr (mul_nonneg hγ.le (sub_nonneg.mpr (le_of_not_ge hK)))
        _ = Real.exp (γ*K) * Real.exp (-γ*k) := by rw [show γ*(K-k) = γ*K + -γ*k by ring,Real.exp_add]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    have hP : rootedExitProb q hq (i+1) ≤ 1 := rootedExitProb_le_one q hq (i+1)
    have hD : 0 ≤ rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
      rw [← measureReal_rootedLoss_eq]
      exact measureReal_nonneg
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ γ/k)
      (sub_nonpos.mpr (hP.trans hE))).trans hD

theorem rootedLoss_eventually_of_clipped_route_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c B : ℝ} (hc : 0 < c)
    (hback : ArmCollisionSums.BackwardPackingBound q hq B)
    (hmean : ∀ᶠ i : ℕ in Filter.atTop, ∀ g : Fin 9, 2*(c*κ q hq (i+1)) ≤
      ∫ ω, ((rootedClippedPaths (2^(i+1)-1) ω g).card : ℝ) ∂iidLaw q hq) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i : ℕ in Filter.atTop,
      γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - 10 * Real.exp (-γ * κ q hq (i+1))) ≤
        rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
  refine ⟨clippedRootedLossRate q c B,clippedRootedLossRate_pos q hq hc
    (zero_lt_one.trans_le (backwardPackingBound_one_le q hq hback)),?_⟩
  filter_upwards [hmean,Filter.eventually_ge_atTop (8 : ℕ)] with i hm hi
  exact rootedLoss_of_clipped_route_mean q hq (by omega) hc hback hm

end Lorentz.Geometry
