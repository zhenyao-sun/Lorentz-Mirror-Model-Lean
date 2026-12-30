import LorentzMirror.Homogenization.SpatialCellVolume

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace LorentzMirror.Homogenization

/-- The actual floor-indexed lower corner of the spatial cell. -/
noncomputable def spatialMeshCorner {d : ℕ} (σ : ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 (fun i => (⌊x i / σ⌋ : ℤ) * σ)

theorem measurable_spatialMeshCorner {d : ℕ} (σ : ℝ) :
    Measurable (spatialMeshCorner (d := d) σ) := by
  apply (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
  exact measurable_pi_iff.mpr fun i =>
    ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
      (Int.measurable_floor.comp (((measurable_pi_apply i).comp
        (WithLp.measurable_ofLp 2 (Fin d → ℝ))).div_const σ))).mul_const σ

/-- A global freezing bound on the actual physical mesh. The bounded
factor may vary arbitrarily with the cell or with the mesh. -/
theorem spatialMeshTest_integral_error {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (A g : Space d → ℂ) (hA : Measurable A) (hAb : ∀ x, ‖A x‖ ≤ 1)
    {C : ℝ≥0} (hg : LipschitzWith C g) (R : ℝ)
    (hR : ∀ x ∉ Metric.closedBall (0 : Space d) R, g x = 0) :
    ‖(∫ x, star (A x) * g x) - (∫ x, star (A x) * g (spatialMeshCorner σ x))‖ ≤
      (C : ℝ) * (Real.sqrt d * σ) *
        volume.real (Metric.closedBall (0 : Space d) (R + Real.sqrt d)) := by
  let S := Metric.closedBall (0 : Space d) (R + Real.sqrt d)
  let ν := (volume : Measure (Space d)).restrict S
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : Space d) _).measure_ne_top
  let F (x : Space d) := star (A x) * g x
  let G (x : Space d) := star (A x) * g (spatialMeshCorner σ x)
  have hcorner (x : Space d) : dist x (spatialMeshCorner σ x) ≤ Real.sqrt d * σ :=
    spatialAnchorCell_dist_corner σ hσ _ x rfl
  have hfz (x : Space d) (hx : x ∉ S) : F x = 0 := by
    have hx' : x ∉ Metric.closedBall (0 : Space d) R := by
      simp only [S,Metric.mem_closedBall,not_le] at hx ⊢
      exact lt_of_le_of_lt (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hx
    simp [F,hR x hx']
  have hgz (x : Space d) (hx : x ∉ S) : G x = 0 := by
    have hx' : spatialMeshCorner σ x ∉ Metric.closedBall (0 : Space d) R := by
      intro h
      apply hx
      apply Metric.mem_closedBall.mpr
      calc
        dist x 0 ≤ dist x (spatialMeshCorner σ x) + dist (spatialMeshCorner σ x) 0 :=
          dist_triangle _ _ _
        _ ≤ Real.sqrt d + R :=
          add_le_add ((hcorner x).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hσ₁))
            (Metric.mem_closedBall.mp h)
        _ = _ := add_comm _ _
    simp [G,hR _ hx']
  have hgI : Integrable g ν := hg.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hFI : Integrable F ν := by
    apply hgI.norm.mono' ((continuous_star.measurable.comp hA).mul hg.continuous.measurable).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖star (A x) * g x‖ ≤ _
      rw [norm_mul,norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) (hAb x)
  have hdiff (x : Space d) : ‖F x - G x‖ ≤ (C : ℝ) * (Real.sqrt d * σ) := by
    change ‖star (A x) * g x - star (A x) * g (spatialMeshCorner σ x)‖ ≤ _
    rw [← mul_sub,norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hAb x)).trans
      ((dist_eq_norm (g x) (g (spatialMeshCorner σ x))) ▸ hg.dist_le_mul_of_le (hcorner x))
  have hDI : Integrable (fun x => F x - G x) ν :=
    Integrable.of_bound
      (((continuous_star.measurable.comp hA).mul hg.continuous.measurable).sub
        ((continuous_star.measurable.comp hA).mul
          (hg.continuous.measurable.comp (measurable_spatialMeshCorner σ)))).aestronglyMeasurable _
      (Eventually.of_forall hdiff)
  have hGI : Integrable G ν := by
    convert hFI.sub hDI using 1
    funext x
    exact (sub_sub_cancel (F x) (G x)).symm
  change ‖(∫ x, F x) - (∫ x, G x)‖ ≤ _
  have hFr : (∫ x, F x) = ∫ x, F x ∂ν := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change F x = S.indicator F x
      by_cases hx : x ∈ S <;> simp [hx,hfz]
  have hGr : (∫ x, G x) = ∫ x, G x ∂ν := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change G x = S.indicator G x
      by_cases hx : x ∈ S <;> simp [hx,hgz]
  rw [hFr,hGr,← integral_sub hFI hGI,← measureReal_restrict_apply_univ]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall hdiff)

/-- The frozen compactly supported test is integrable on the entire
physical space. Each cell integral is its constant value times `σ^d`. -/
theorem spatialMeshTest_integrable {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (g : Space d → ℂ) {C : ℝ≥0} (hg : LipschitzWith C g) (R : ℝ)
    (hR : ∀ x ∉ Metric.closedBall (0 : Space d) R, g x = 0) :
    Integrable (fun x => g (spatialMeshCorner σ x)) := by
  let S := Metric.closedBall (0 : Space d) (R + Real.sqrt d * σ)
  let ν := (volume : Measure (Space d)).restrict S
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : Space d) _).measure_ne_top
  have hcorner (x : Space d) : dist x (spatialMeshCorner σ x) ≤ Real.sqrt d * σ :=
    spatialAnchorCell_dist_corner σ hσ _ x rfl
  have hz (x : Space d) (hx : x ∉ S) : g (spatialMeshCorner σ x) = 0 := by
    apply hR
    intro h
    exact hx (Metric.mem_closedBall.mpr <|
      (dist_triangle x (spatialMeshCorner σ x) 0).trans <|
        (add_le_add (hcorner x) (Metric.mem_closedBall.mp h)).trans (add_comm _ _).le)
  have hIg : Integrable g ν :=
    hg.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hdiff : Integrable (fun x => g (spatialMeshCorner σ x) - g x) ν := by
    refine Integrable.of_bound
      ((hg.continuous.measurable.comp (measurable_spatialMeshCorner σ)).sub
        hg.continuous.measurable).aestronglyMeasurable ((C : ℝ) * (Real.sqrt d * σ)) ?_
    exact Eventually.of_forall fun x =>
      (dist_eq_norm (g (spatialMeshCorner σ x)) (g x)) ▸
        hg.dist_le_mul_of_le ((dist_comm _ _).le.trans (hcorner x))
  have hIf : Integrable (fun x => g (spatialMeshCorner σ x)) ν := by
    convert hdiff.add hIg using 1
    funext x
    exact (sub_add_cancel _ _).symm
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero hIf hz

theorem spatialMeshTest_cell_integral {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (g : Space d → ℂ) (q : Site d) :
    (∫ x in {x : Space d | (fun i => ⌊x i / σ⌋) = q}, g (spatialMeshCorner σ x)) =
      (σ ^ d : ℝ) • g (WithLp.toLp 2 (fun i => (q i : ℝ) * σ)) := by
  let cell := {x : Space d | (fun i => ⌊x i / σ⌋) = q}
  let corner : Space d := WithLp.toLp 2 (fun i => (q i : ℝ) * σ)
  have hm (i : Fin d) : Measurable (fun x : Space d => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  have hc : MeasurableSet cell :=
    (measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ((hm i).div_const σ))
      (measurableSet_singleton q)
  calc
    _ = ∫ _x in cell, g corner := by
      apply setIntegral_congr_fun hc
      intro x hx
      have hq : (fun i => ⌊x i / σ⌋) = q := hx
      apply congrArg g
      exact congrArg (fun r : Site d => WithLp.toLp 2 (fun i => (r i : ℝ) * σ)) hq
    _ = _ := by
      rw [setIntegral_const]
      exact congrArg (fun r : ℝ => r • g corner) (spatialAnchorCell_volume_real σ hσ q)

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Global mesh passage with the original common multiplier, physical
anchor values, and exact cell weights. -/
theorem spatialAnchorExpectation_mesh_error (L M K slope : ℝ) (rank : State d → ℕ)
    (μ : Measure (RootedSignedSample b d)) [IsProbabilityMeasure μ]
    (f : State d → ℂ) (p : Port d) {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (Z : RootedSignedSample b d → ℂ) (hZ : ∀ z, ‖Z z‖ ≤ 1) (hf : ∀ a, ‖f a‖ ≤ 1)
    (g : Space d → ℂ) {C : ℝ≥0} (hg : LipschitzWith C g) (R : ℝ)
    (hR : ∀ x ∉ Metric.closedBall (0 : Space d) R, g x = 0) :
    ‖(∫ x, star (spatialAnchorExpectation (B := B) L M K slope rank μ f p σ Z x) * g x) -
      ∑' q : Site d, star (∫ z, Z z * spatialAnchorValue (B := B) L M K slope rank f p q z ∂μ) *
        ((σ ^ d : ℝ) • g (WithLp.toLp 2 (fun i => (q i : ℝ) * σ)))‖ ≤
      (C : ℝ) * (Real.sqrt d * σ) *
        volume.real (Metric.closedBall (0 : Space d) (R + Real.sqrt d)) := by
  have hbridge := spatialAnchorExpectation_cell_integrals (B := B) L M K slope rank
    μ volume f p σ Z hZ hf (fun x => g (spatialMeshCorner σ x)) (spatialMeshTest_integrable hσ g hg R hR)
  simp_rw [spatialMeshTest_cell_integral hσ g] at hbridge
  rw [← hbridge]
  exact spatialMeshTest_integral_error hσ hσ₁ _ g
    (measurable_spatialAnchorExpectation (B := B) L M K slope rank μ f p σ Z)
    (norm_spatialAnchorExpectation_le (B := B) L M K slope rank μ f p σ Z hZ hf) hg R hR

/-- In the actual mixed anchor pairing, evaluating a compactly supported
Lipschitz test on the mesh gives the same limit as integrating the test. -/
theorem spatialAnchorExpectation_mesh_sub_tendsto_zero (L M K slope : ℝ)
    (rank : State d → ℕ) (μ : ℕ → Measure (RootedSignedSample b d))
    [∀ n, IsProbabilityMeasure (μ n)] (f : ℕ → State d → ℂ) (p : Port d)
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n) (hlim : Tendsto σ atTop (𝓝 0))
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n z, ‖Z n z‖ ≤ 1)
    (hf : ∀ n a, ‖f n a‖ ≤ 1) (g : Space d → ℂ) {C : ℝ≥0}
    (hg : LipschitzWith C g) (R : ℝ)
    (hR : ∀ x ∉ Metric.closedBall (0 : Space d) R, g x = 0) :
    Tendsto (fun n =>
      (∫ x, star (spatialAnchorExpectation (B := B) L M K slope rank (μ n) (f n) p (σ n) (Z n) x) * g x) -
        ∑' q : Site d, star (∫ z, Z n z * spatialAnchorValue (B := B) L M K slope rank (f n) p q z ∂μ n) *
          ((σ n ^ d : ℝ) • g (WithLp.toLp 2 (fun i => (q i : ℝ) * σ n)))) atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [hlim.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn
    exact spatialAnchorExpectation_mesh_error (B := B) L M K slope rank (μ n) (f n) p
      (hσ n) hn (Z n) (hZ n) (hf n) g hg R hR
  · simpa only [mul_zero,zero_mul] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul hlim)).mul
        (tendsto_const_nhds (x := volume.real (Metric.closedBall (0 : Space d) (R + Real.sqrt d))))

/-- The total volume of finitely many physical mesh cells whose lower
corners lie in a fixed ball is bounded independently of the mesh. -/
theorem spatialMeshCellCount_bound {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (Q : Finset (Site d)) (R : ℝ)
    (hQ : ∀ q ∈ Q, (WithLp.toLp 2 (fun i => (q i : ℝ) * σ) : Space d) ∈ Metric.closedBall 0 R) :
    (σ ^ d : ℝ) * Q.card ≤ volume.real (Metric.closedBall (0 : Space d) (R + Real.sqrt d)) := by
  let C (q : Site d) := {x : Space d | (fun i => ⌊x i / σ⌋) = q}
  let S := Metric.closedBall (0 : Space d) (R + Real.sqrt d)
  have hC (q : Site d) : MeasurableSet (C q) :=
    (measurable_pi_iff.mpr fun i => Int.measurable_floor.comp
      (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).div_const σ))
      (measurableSet_singleton q)
  have hd : Set.PairwiseDisjoint (↑Q : Set (Site d)) C := by
    intro q _ r _ hqr
    exact Set.disjoint_left.mpr fun x hx hy =>
      hqr ((show (fun i => ⌊x i / σ⌋) = q from hx).symm.trans hy)
  have hsub : (⋃ q ∈ Q, C q) ⊆ S := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := Set.mem_iUnion₂.mp hx
    let c : Space d := WithLp.toLp 2 (fun i => (q i : ℝ) * σ)
    apply Metric.mem_closedBall.mpr
    calc
      dist x 0 ≤ dist x c + dist c 0 := dist_triangle _ _ _
      _ ≤ Real.sqrt d + R := add_le_add
        ((spatialAnchorCell_dist_corner σ hσ q x hxq).trans
          (mul_le_of_le_one_right (Real.sqrt_nonneg _) hσ₁))
        (Metric.mem_closedBall.mp (hQ q hq))
      _ = _ := add_comm _ _
  have hmeasure : volume (⋃ q ∈ Q, C q) = ENNReal.ofReal ((σ ^ d : ℝ) * Q.card) := by
    rw [measure_biUnion_finset hd (fun q _ => hC q)]
    simp_rw [C,spatialAnchorCell_volume σ hσ]
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm,ENNReal.ofReal_mul (pow_nonneg hσ.le d)]
    simp
  have hs : (volume : Measure (Space d)) S ≠ ∞ := (isCompact_closedBall _ _).measure_ne_top
  have hh := measure_mono (μ := (volume : Measure (Space d))) hsub
  rw [hmeasure] at hh
  exact ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hs).mpr hh).trans_eq'
    (ENNReal.toReal_ofReal (by positivity))

end LorentzMirror.Homogenization
