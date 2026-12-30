import LorentzMirror.Homogenization.PhysicalFluxCellCylinder

open MeasureTheory Filter
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {b d B : ℕ} [NeZero b] [NeZero B]

private theorem integral_abs_le_of_eLpNorm_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : AEStronglyMeasurable f μ)
    {η : ℝ} (hη : 0 ≤ η) (h : eLpNorm f 1 μ ≤ ENNReal.ofReal η) :
    (∫ x, |f x| ∂μ) ≤ η := by
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm hf, ← eLpNorm_one_eq_lintegral_enorm hf]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hη)

/-- One bounded observation approximates the true sum of current–displacement
products around the entire cell, with the same labels in both observed laws. -/
theorem exists_cellProductDepartureCylinder {Q : Type*} [Fintype Q]
    (L M K h p : ℝ) (rank : State d → ℕ) (rates : ℕ → I)
    (D₀ J₀ : Q → RootedZeroSignedSample b d → ℝ)
    (D J : ℕ → Q → RootedSignedSample b d → ℝ)
    (hD₀ : ∀ q, Measurable (D₀ q)) (hJ₀ : ∀ q, Measurable (J₀ q))
    (hD : ∀ n q, Measurable (D n q)) (hJ : ∀ n q, Measurable (J n q))
    (A U : ℝ≥0∞) (hA : A ≠ ∞) (hU : U ≠ ∞)
    (hDA₀ : ∀ q, eLpNorm (D₀ q) 2 (zeroObservedLaw b d p rank) ≤ A)
    (hJU₀ : ∀ q, eLpNorm (J₀ q) 2 (zeroObservedLaw b d p rank) ≤ U)
    (hDA : ∀ n q, eLpNorm (D n q) 2 (positiveObservedLaw b d p (rates n) rank) ≤ A)
    (hJU : ∀ n q, eLpNorm (J n q) 2 (positiveObservedLaw b d p (rates n) rank) ≤ U)
    (hApprox : ∀ (e : ℝ≥0∞), 0 < e → ∀ q,
      ∃ F G : RealDepartureCylinder b d,
        eLpNorm (D₀ q - F.zeroObserved (B := B) L M K h) 2 (zeroObservedLaw b d p rank) ≤ e ∧
        eLpNorm (J₀ q - G.zeroObserved (B := B) L M K h) 2 (zeroObservedLaw b d p rank) ≤ e ∧
        ∀ᶠ n in atTop,
          eLpNorm (D n q - F.positiveObserved (B := B) L M K h) 2
            (positiveObservedLaw b d p (rates n) rank) ≤ e ∧
          eLpNorm (J n q - G.positiveObserved (B := B) L M K h) 2
            (positiveObservedLaw b d p (rates n) rank) ≤ e)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : RealDepartureCylinder b d, 0 ≤ C.bound ∧
      (∫ z, |(∑ q, D₀ q z * J₀ q z) - C.zeroObserved (B := B) L M K h z|
        ∂zeroObservedLaw b d p rank) ≤ η ∧
      ∀ᶠ n in atTop,
        (∫ z, |(∑ q, D n q z * J n q z) - C.positiveObserved (B := B) L M K h z|
          ∂positiveObservedLaw b d p (rates n) rank) ≤ η := by
  let V : ℝ≥0∞ := (Fintype.card Q : ℝ≥0∞) * (U + (A + 1))
  have hV : V ≠ ∞ := ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.mpr ⟨hU, ENNReal.add_ne_top.mpr ⟨hA, by simp⟩⟩)
  let e (k : ℕ) : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹
  have he₀ : Tendsto e atTop (𝓝 0) := by
    simpa only [e,Nat.cast_succ,Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have heV : Tendsto (fun k => e k * V) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using ((ENNReal.continuous_mul_const hV).tendsto 0).comp he₀
  obtain ⟨k,hk⟩ := (heV.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  have hepos : 0 < e k := by
    simp [e, ENNReal.inv_pos]
  have heone : e k ≤ 1 := by
    unfold e
    simpa only [inv_one] using (ENNReal.inv_le_inv.mpr (show (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) + 1 by simp))
  have hbudget : (Fintype.card Q : ℝ≥0∞) * (e k * U + (A + e k) * e k) ≤ ENNReal.ofReal η := by
    calc
      _ ≤ (Fintype.card Q : ℝ≥0∞) * (e k * U + (A + 1) * e k) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' (add_le_add le_rfl heone) le_rfl))
      _ = e k * V := by unfold V; rw [mul_comm (A+1) (e k), ← mul_add]; ac_rfl
      _ ≤ _ := hk.le
  choose F G hFG using hApprox (e k) hepos
  let C : RealDepartureCylinder b d := RealDepartureCylinder.cellSum (fun q => (F q).mul (G q))
  have hC : 0 ≤ C.bound := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hC,?_,?_⟩
  · let μ := zeroObservedLaw b d p rank
    let f := fun (z : RootedZeroSignedSample b d) => (∑ q, D₀ q z * J₀ q z) -
      C.zeroObserved (B := B) L M K h z
    have hm : Measurable f := (Finset.measurable_sum _ fun q _ =>
      (hD₀ q).mul (hJ₀ q)).sub (C.measurable_zeroObserved (B := B) L M K h)
    refine integral_abs_le_of_eLpNorm_one μ f hm.aestronglyMeasurable hη.le ?_
    simp only [f,C,RealDepartureCylinder.zeroObserved_cellSum,RealDepartureCylinder.zeroObserved_mul]
    exact (RealDepartureCylinder.cellProduct_error_eLpNorm_le μ D₀ J₀
      (fun q => (F q).zeroObserved (B := B) L M K h) (fun q => (G q).zeroObserved (B := B) L M K h)
      (fun q => (hD₀ q).aestronglyMeasurable) (fun q => (hJ₀ q).aestronglyMeasurable)
      (fun q => ((F q).measurable_zeroObserved (B := B) L M K h).aestronglyMeasurable)
      (fun q => ((G q).measurable_zeroObserved (B := B) L M K h).aestronglyMeasurable)
      A U (e k) hDA₀ hJU₀ (fun q => (hFG q).1) (fun q => (hFG q).2.1)).trans hbudget
  · filter_upwards [eventually_all.mpr (fun q => (hFG q).2.2)] with n hn
    let μ := positiveObservedLaw b d p (rates n) rank
    let f := fun (z : RootedSignedSample b d) => (∑ q, D n q z * J n q z) -
      C.positiveObserved (B := B) L M K h z
    have hm : Measurable f := (Finset.measurable_sum _ fun q _ =>
      (hD n q).mul (hJ n q)).sub (C.measurable_positiveObserved (B := B) L M K h)
    refine integral_abs_le_of_eLpNorm_one μ f hm.aestronglyMeasurable hη.le ?_
    simp only [f,C,RealDepartureCylinder.positiveObserved_cellSum,RealDepartureCylinder.positiveObserved_mul]
    exact (RealDepartureCylinder.cellProduct_error_eLpNorm_le μ (D n) (J n)
      (fun q => (F q).positiveObserved (B := B) L M K h) (fun q => (G q).positiveObserved (B := B) L M K h)
      (fun q => (hD n q).aestronglyMeasurable) (fun q => (hJ n q).aestronglyMeasurable)
      (fun q => ((F q).measurable_positiveObserved (B := B) L M K h).aestronglyMeasurable)
      (fun q => ((G q).measurable_positiveObserved (B := B) L M K h).aestronglyMeasurable)
      A U (e k) (hDA n) (hJU n) (fun q => (hn q).1) (fun q => (hn q).2)).trans hbudget

end LorentzMirror.Homogenization
