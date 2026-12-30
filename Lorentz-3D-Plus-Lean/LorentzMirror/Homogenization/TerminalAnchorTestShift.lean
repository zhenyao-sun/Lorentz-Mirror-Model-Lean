import LorentzMirror.Homogenization.TerminalAnchorAverage

open MeasureTheory Set Filter
open scoped Classical BigOperators Topology NNReal

namespace LorentzMirror.Homogenization
noncomputable section
variable {d : ℕ}

/-- The raw physical step field with the exact original cell chart. -/
def terminalAnchorField (U : Site d → ℂ) (mesh : ℝ) (x : Space d) : ℂ :=
  U (terminalAnchorIndex mesh x)

theorem measurable_terminalAnchorField (U : Site d → ℂ) (mesh : ℝ) :
    Measurable (terminalAnchorField U mesh) :=
  (measurable_of_countable U).comp (measurable_terminalAnchorIndex mesh)

theorem terminalAnchorIndex_add_meshPoint {mesh : ℝ} (hm : 0 < mesh)
    (r : Site d) (x : Space d) :
    terminalAnchorIndex mesh (x + terminalMassMeshPoint mesh r) = terminalAnchorIndex mesh x + r := by
  funext i
  change ⌊(x i+mesh*(r i:ℝ))/mesh⌋ = ⌊x i/mesh⌋+r i
  rw [add_div]
  rw [show mesh*(r i:ℝ)/mesh = (r i:ℝ) by field_simp]
  exact Int.floor_add_intCast _ _

theorem terminalAnchorWindow_translate (N : ℕ) (q : Site d) :
    terminalAnchorWindow N q =
      (terminalAnchorWindow N 0).map (Equiv.addLeft q).toEmbedding := by
  ext x
  rw [mem_terminalAnchorWindow]
  constructor
  · intro hx
    refine Finset.mem_map.mpr ⟨x-q,?_,?_⟩
    · rw [mem_terminalAnchorWindow]
      simpa using hx
    · change q+(x-q) = x
      abel
  · rintro hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hx
    rw [mem_terminalAnchorWindow] at hr
    simpa using hr

theorem terminalAnchorAverageField_eq_translates (U : Site d → ℂ) {mesh δ : ℝ}
    (hm : 0 < mesh) (x : Space d) :
    let N := ⌊δ/mesh⌋₊
    terminalAnchorAverageField U mesh δ x =
      ((2*(N:ℝ)+1)^d)⁻¹ • ∑ r ∈ terminalAnchorWindow N 0,
        terminalAnchorField U mesh (x + terminalMassMeshPoint mesh r) := by
  intro N
  unfold terminalAnchorAverageField terminalAnchorAverage
  rw [terminalAnchorWindow_translate,Finset.sum_map]
  apply congrArg (fun v : ℂ => ((2*(N:ℝ)+1)^d)⁻¹ • v)
  exact Finset.sum_congr rfl fun r _ => by
    rw [terminalAnchorField,terminalAnchorIndex_add_meshPoint hm]
    rfl

/-- Discrete averaging moves exactly from the anchor field onto the test
under the Lebesgue pairing, including the physical translations. -/
theorem integral_terminalAnchorAverageField_test_eq (U : Site d → ℂ)
    (hU : ∀ q, ‖U q‖ ≤ 1) {mesh δ : ℝ} (hm : 0 < mesh)
    (φ : Space d → ℂ) (hφ : Integrable φ) :
    let N := ⌊δ/mesh⌋₊
    (∫ x, φ x * terminalAnchorAverageField U mesh δ x) =
      ((2*(N:ℝ)+1)^d)⁻¹ • ∑ r ∈ terminalAnchorWindow N 0,
        ∫ x, φ (x - terminalMassMeshPoint mesh r) * terminalAnchorField U mesh x := by
  intro N
  let F := terminalAnchorField U mesh
  have hF : Measurable F := measurable_terminalAnchorField U mesh
  have hFb (x : Space d) : ‖F x‖ ≤ 1 := hU _
  have hInt (r : Site d) : Integrable (fun x => φ x * F (x+terminalMassMeshPoint mesh r)) := by
    have h := hφ.bdd_mul (c := 1) (f := fun x => F (x+terminalMassMeshPoint mesh r))
      (hF.comp (measurable_id.add_const _)).aestronglyMeasurable
      (ae_of_all _ fun x => hFb _)
    simpa only [mul_comm] using h
  have he (x : Space d) : φ x * terminalAnchorAverageField U mesh δ x =
      ((2*(N:ℝ)+1)^d)⁻¹ • ∑ r ∈ terminalAnchorWindow N 0,
        φ x * F (x+terminalMassMeshPoint mesh r) := by
    rw [terminalAnchorAverageField_eq_translates U hm]
    simp only [Algebra.mul_smul_comm, Finset.mul_sum, F]
    rfl
  simp_rw [he]
  rw [integral_smul,integral_finsetSum _ (fun r _ => hInt r)]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  let a := terminalMassMeshPoint mesh r
  change (∫ x, φ x * F (x+a)) = ∫ x, φ (x-a)*F x
  rw [← integral_add_right_eq_self (fun x => φ (x-a)*F x) a]
  simp only [add_sub_cancel_right]

/-- Averaging an anchor field changes its integrated test by at most
the corresponding maximum L¹ translation error of the test itself. -/
theorem norm_integral_terminalAnchorAverageField_test_sub_le (U : Site d → ℂ)
    (hU : ∀ q, ‖U q‖ ≤ 1) {mesh δ : ℝ} (hm : 0 < mesh)
    (φ : Space d → ℂ) (hφ : Integrable φ)
    (R : ℝ)
    (hR : ∀ r ∈ terminalAnchorWindow ⌊δ/mesh⌋₊ 0,
      (∫ x, ‖φ (x-terminalMassMeshPoint mesh r)-φ x‖) ≤ R) :
    ‖(∫ x, φ x * terminalAnchorAverageField U mesh δ x) -
      ∫ x, φ x * terminalAnchorField U mesh x‖ ≤ R := by
  let N := ⌊δ/mesh⌋₊
  let S := terminalAnchorWindow N (0 : Site d)
  let C := (2*(N:ℝ)+1)^d
  let F := terminalAnchorField U mesh
  let J := ∫ x, φ x*F x
  have hC : 0 < C := by dsimp [C]; positivity
  have hcard : (S.card:ℝ) = C := by simp [S,C,terminalAnchorWindow_card]
  have hJ : J = C⁻¹ • ∑ _r ∈ S, J := by
    symm
    simp only [Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,hcard,smul_smul,inv_mul_cancel₀ hC.ne',one_smul]
  have hF : Measurable F := measurable_terminalAnchorField U mesh
  have hInt (r : Site d) :
      Integrable (fun x => (φ (x - terminalMassMeshPoint mesh r) - φ x) * F x) := by
    have hs : Integrable (fun x => φ (x-terminalMassMeshPoint mesh r)) := by
      simpa only [Function.comp_def,sub_eq_add_neg] using
        (measurePreserving_add_right volume (-terminalMassMeshPoint mesh r)).integrable_comp_of_integrable hφ
    have h := (hs.sub hφ).bdd_mul (c := 1) hF.aestronglyMeasurable (ae_of_all _ fun x => hU _)
    simpa only [Pi.sub_apply,mul_comm] using h
  rw [integral_terminalAnchorAverageField_test_eq U hU hm φ hφ]
  change ‖C⁻¹ • ∑ r ∈ S, (∫ x, φ (x-terminalMassMeshPoint mesh r)*F x) - J‖ ≤ R
  rw [hJ,← smul_sub,← Finset.sum_sub_distrib]
  have hf (r : Site d) :
      ‖(∫ x, φ (x-terminalMassMeshPoint mesh r)*F x) - J‖ ≤
        ∫ x, ‖φ (x-terminalMassMeshPoint mesh r)-φ x‖ := by
    let a := terminalMassMeshPoint mesh r
    have hs : Integrable (fun x => φ (x-a)) := by
      simpa only [Function.comp_def,sub_eq_add_neg] using
        (measurePreserving_add_right volume (-a)).integrable_comp_of_integrable hφ
    have hi (f : Space d → ℂ) (hf : Integrable f) : Integrable (fun x => f x*F x) := by
      simpa only [mul_comm] using
        hf.bdd_mul (c := 1) hF.aestronglyMeasurable (ae_of_all _ fun _ => hU _)
    unfold J
    rw [← integral_sub (hi _ hs) (hi _ hφ)]
    simp only [← sub_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hInt r).norm (hs.sub hφ).norm ?_)
    intro x
    change ‖(φ (x-a)-φ x)*F x‖ ≤ ‖φ (x-a)-φ x‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hU _)
  rw [norm_smul,Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hC.le)).trans ?_
  calc
    _ ≤ C⁻¹ * ∑ _r ∈ S, R :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => (hf r).trans (hR r hr))
        (inv_nonneg.mpr hC.le)
    _ = _ := by simp [hcard, ← mul_assoc, inv_mul_cancel₀ hC.ne']

/-- Every translation in the actual lattice average has physical
Euclidean length at most the window radius times `√d`. -/
theorem norm_terminalAnchorWindow_offset_le {mesh δ : ℝ} (hm : 0 < mesh)
    (hδ : 0 ≤ δ) (r : Site d) (hr : r ∈ terminalAnchorWindow ⌊δ/mesh⌋₊ 0) :
    ‖terminalMassMeshPoint mesh r‖ ≤ Real.sqrt (d : ℝ) * δ := by
  have hcoord (i : Fin d) : ‖terminalMassMeshPoint mesh r i‖ ≤ δ := by
    rw [mem_terminalAnchorWindow] at hr
    have hr₁ : -((⌊δ / mesh⌋₊ : ℕ) : ℤ) ≤ r i := by simpa using (abs_le.mp (hr i)).1
    have hr₂ : r i ≤ ((⌊δ / mesh⌋₊ : ℕ) : ℤ) := by simpa using (abs_le.mp (hr i)).2
    have hl : -(⌊δ / mesh⌋₊ : ℝ) ≤ (r i : ℝ) := by exact_mod_cast hr₁
    have hu : (r i : ℝ) ≤ (⌊δ / mesh⌋₊ : ℝ) := by exact_mod_cast hr₂
    change ‖mesh * (r i : ℝ)‖ ≤ δ
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hm]
    have hfloor := Nat.floor_le (div_nonneg hδ hm.le)
    calc
      _ ≤ mesh * (⌊δ/mesh⌋₊ : ℝ) := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl,hu⟩) hm.le
      _ ≤ mesh * (δ/mesh) := mul_le_mul_of_nonneg_left hfloor hm.le
      _ = δ := by field_simp
  rw [PiLp.norm_eq_of_L2]
  calc
    _ ≤ Real.sqrt (∑ _ : Fin d, δ^2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _)
    _ = Real.sqrt (d : ℝ) * δ := by simp [Real.sqrt_mul (Nat.cast_nonneg d),Real.sqrt_sq hδ]

/-- The averaging error is uniform in the field and mesh. A local L¹
translation modulus of the deterministic test suffices. -/
theorem norm_integral_terminalAnchorAverageField_test_sub_le_modulus
    (U : Site d → ℂ) (hU : ∀ q, ‖U q‖ ≤ 1) {mesh δ : ℝ}
    (hm : 0 < mesh) (hδ : 0 ≤ δ) (φ : Space d → ℂ) (hφ : Integrable φ)
    (R : ℝ) (hR : ∀ a : Space d, ‖a‖ ≤ Real.sqrt (d : ℝ) * δ →
      (∫ x, ‖φ (x-a)-φ x‖) ≤ R) :
    ‖(∫ x, φ x * terminalAnchorAverageField U mesh δ x) -
      ∫ x, φ x * terminalAnchorField U mesh x‖ ≤ R :=
  norm_integral_terminalAnchorAverageField_test_sub_le U hU hm φ hφ R
    (fun r hr => hR _ (norm_terminalAnchorWindow_offset_le hm hδ r hr))

/-- A bounded-support Lipschitz test pays only a linear cost in the
physical averaging radius, uniformly over the realized anchor field
and over the mesh. -/
theorem norm_integral_terminalAnchorAverageField_test_sub_le_lipschitz
    (U : Site d → ℂ) (hU : ∀ q, ‖U q‖ ≤ 1) {mesh δ : ℝ}
    (hm : 0 < mesh) (hδ : 0 ≤ δ) (hδ₁ : Real.sqrt (d : ℝ) * δ ≤ 1)
    (φ : Space d → ℂ) {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφI : Integrable φ)
    (R : ℝ) (hsupp : ∀ x, R < ‖x‖ → φ x = 0) :
    ‖(∫ x, φ x * terminalAnchorAverageField U mesh δ x) -
      ∫ x, φ x * terminalAnchorField U mesh x‖ ≤
        ((C : ℝ) * (Real.sqrt (d : ℝ)*δ)) * volume.real (Metric.closedBall (0 : Space d) (R+1)) := by
  apply norm_integral_terminalAnchorAverageField_test_sub_le_modulus U hU hm hδ φ hφI
  intro a ha
  let K := Metric.closedBall (0 : Space d) (R+1)
  let c := (C : ℝ) * (Real.sqrt (d : ℝ)*δ)
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hKi : volume K ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hInt : Integrable (K.indicator (fun _ => c)) (volume : Measure (Space d)) := by
    rw [integrable_indicator_iff hK]
    have : IsFiniteMeasure ((volume : Measure (Space d)).restrict K) := ⟨by
      simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hKi⟩
    exact integrable_const _
  have hc (x : Space d) : ‖φ (x-a)-φ x‖ ≤ K.indicator (fun _ => c) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have h := hφ.dist_le_mul (x-a) x
      rw [dist_eq_norm,dist_eq_norm,sub_sub_cancel_left,norm_neg] at h
      exact h.trans (mul_le_mul_of_nonneg_left ha C.coe_nonneg)
    · rw [indicator_of_notMem hx]
      have hx' : R+1 < ‖x‖ := by
        exact lt_of_not_ge (by simpa [K,Metric.mem_closedBall,dist_zero_right] using hx)
      have htri : ‖x‖ ≤ ‖x-a‖+‖a‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x-a) a
      rw [hsupp x (by linarith),hsupp (x-a) (by linarith [ha.trans hδ₁]),sub_self,norm_zero]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hInt
    (ae_of_all _ hc)).trans_eq ?_
  rw [integral_indicator hK,integral_const,smul_eq_mul,mul_comm]
  simp [measureReal_def, c, K]

end
end LorentzMirror.Homogenization
