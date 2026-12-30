module

public import Lorentz.Transport.ResponseSum
public import Lorentz.Transport.OutputEnergy

@[expose] public section

namespace Lorentz.Transport

open Exposure MeasureTheory Network Network.ExposedWire Network.PhysicalEnergy
open scoped ENNReal

variable {inside active : Finset Vertex}

theorem completedRecord_readHidden_integral {ι : Type*} [Fintype ι]
    (R : FreshExposureRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1)
    (f : R.Filling → ℝ) :
    let μ := R.law q hq c hcap
    (∫ a, f (R.readHidden a.1) ∂μ.restrict R.event) =
      (μ R.event).toReal * ∫ x, f x ∂R.uniformFilling := by
  intro μ
  let ν := R.visibleWeight q c • R.clockBranch
  have : IsFiniteMeasure ν := by
    constructor
    rw [show ν Set.univ = R.visibleWeight q c * R.clockBranch Set.univ by rfl]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R.visibleWeight_ne_top q hq c hcap)) (measure_lt_top _ _)
  have hf : Measurable f := measurable_of_finite f
  have hmap : (∫ a, f (R.hiddenAndClock a).1 ∂μ.restrict R.event) =
      ∫ a, f a.1 ∂R.jointLaw q hq c hcap :=
    (integral_map R.measurable_hiddenAndClock.aemeasurable
      (hf.comp measurable_fst).aestronglyMeasurable).symm
  have hmass : R.jointLaw q hq c hcap Set.univ = μ R.event := by
    rw [FreshExposureRecord.jointLaw, Measure.map_apply R.measurable_hiddenAndClock MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  change (∫ a, f (R.hiddenAndClock a).1 ∂μ.restrict R.event) = _
  rw [hmap, ← hmass, R.jointLaw_eq_product q hq c hcap]
  change (∫ a, f a.1 ∂R.uniformFilling.prod ν) =
    ((R.uniformFilling.prod ν) Set.univ).toReal * ∫ x, f x ∂R.uniformFilling
  have hν : (R.uniformFilling.prod ν) Set.univ = ν Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    Measure.map_fst_prod, integral_smul_measure, hν, smul_eq_mul]

theorem completedRecord_filling_average {ι : Type*} [Fintype ι]
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active)
    (f : R.Filling → ℝ) (g : (ExposedVertex inside active → Fin 3) → ℝ)
    (hscore : ∀ color, f (fun a ↦ pairingFillingOfColors color ⟨a.val, hhidden ▸ a.property⟩) =
      g color) :
    (∫ x, f x ∂R.uniformFilling) =
      weightedMean (fun _ : ExposedVertex inside active → Fin 3 ↦
        (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ)⁻¹) g := by
  let E : R.Filling ≃ (↥(inside ∩ active) → Pairing) :=
    (Equiv.subtypeEquivRight (fun v => by rw [hhidden])).arrowCongr (Equiv.refl Pairing)
  have hE (color : ExposedVertex inside active → Fin 3) :
      (f ∘ E.symm) (pairingFillingOfColors color) = g color := hscore color
  have : Nonempty R.Filling := ⟨fun _ ↦ .straight⟩
  rw [FreshExposureRecord.uniformFilling, integral_uniformFinite_eq_average,
    ← E.symm.sum_comp, Fintype.card_congr E]
  change (∑ i, (f ∘ E.symm) i) / _ = _
  rw [← color_average_eq_active_average (f ∘ E.symm)]
  simp only [hE, weightedMean, div_eq_inv_mul, Finset.mul_sum]

set_option maxHeartbeats 400000 in
/-- The response estimate holds under each actual finite output fiber.
Its score uses the same completed physical filling as the selected
incidence records, before any selection-dependent law is imposed. -/
theorem physicalResponse_record_output_le {ι J : Type*} [Fintype ι]
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active)
    (geo : Geometry) (axis : Bool) (hweak : 0 < geo.weak) (K B n : ℕ)
    (records : (ExposedVertex inside active → Fin 3) → Finset J)
    (arc : ∀ color, J → PhysicalResponseArc R.test.field color)
    (load : (ExposedVertex inside active → Fin 3) → J → ℝ)
    (hmulL : ∀ color d, ((records color).filter fun j ↦ (arc color j).left = d).card ≤ K)
    (hmulR : ∀ color d, ((records color).filter fun j ↦ (arc color j).right = d).card ≤ K)
    (hload : ∀ color j, j ∈ records color → 0 ≤ load color j ∧ load color j ≤ responseBinScale B)
    (horizon : ∀ color j, j ∈ records color → (arc color j).length ≤ n + 1)
    (hfoldL : ∀ color j, j ∈ records color → ∃ i ≤ (arc color j).length,
      load color j ≤ 32 * (1 + responseResistance geo axis R.test.field hweak
        ((exterior R.test.field).arrive (arc color j).left)
        (responseArrival R.test.field (arc color j).left color i)))
    (hfoldR : ∀ color j, j ∈ records color → ∃ i ≤ (arc color j).length,
      load color j ≤ 32 * (1 + responseResistance geo axis R.test.field hweak
        ((exterior R.test.field).arrive (arc color j).right)
        (responseArrival R.test.field (arc color j).right color i)))
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1)
    (f : R.Filling → ℝ)
    (hscore : ∀ color, f (fun a ↦ pairingFillingOfColors color ⟨a.val, hhidden ▸ a.property⟩) =
      ∑ j ∈ records color, physicalArcResponse geo axis R.test.field hweak (arc color j) (load color j)) :
    let μ := R.law q hq c hcap
    (∫ a, f (R.readHidden a.1) ∂μ.restrict R.event) ≤
      (147456 * (K : ℝ)) * ∫ a,
        D (inside := inside) (active := active) geo (fill R.nominal.sites R.exterior a.1) ∂μ.restrict R.event := by
  intro μ
  let fphys (color : ExposedVertex inside active → Fin 3) :=
    ∑ j ∈ records color, physicalArcResponse geo axis R.test.field hweak (arc color j) (load color j)
  let e (a : Bool) := subtracted (inside := inside) (active := active)
    geo a R.test.field (minimizer geo a R.test.field)
  have hsum : (∫ x, f x ∂R.uniformFilling) ≤ (147456 * (K : ℝ)) * e axis := by
    rw [completedRecord_filling_average R hhidden f fphys hscore]
    exact physicalResponse_list_mean_le geo axis R.test.field hweak K B n
      records arc load hmulL hmulR hload horizon hfoldL hfoldR
  have henergy : (∫ a, D (inside := inside) (active := active) geo (fill R.nominal.sites R.exterior a.1)
      ∂μ.restrict R.event) =
      (μ R.event).toReal * D (inside := inside) (active := active) geo R.test.field := by
    calc
      _ = ∫ _, D (inside := inside) (active := active) geo R.test.field ∂μ.restrict R.event := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem R.measurableSet_event] with a ha
        exact outputEnergy_D_eq_on_record geo R hhidden a ha
      _ = _ := by rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
  rw [completedRecord_readHidden_integral R q hq c hcap f, henergy]
  have haxis : e axis ≤ D (inside := inside) (active := active) geo R.test.field := by
    change e axis ≤ ∑ a : Bool, e a
    apply Finset.single_le_sum (f := e) _ (Finset.mem_univ axis)
    intro a _
    change 0 ≤ subtracted (inside := inside) (active := active)
      geo a R.test.field (minimizer geo a R.test.field)
    exact subtracted_nonneg geo a R.test.field (minimizer geo a R.test.field)
  calc
    _ ≤ (μ R.event).toReal * ((147456 * (K : ℝ)) * e axis) :=
      mul_le_mul_of_nonneg_left hsum ENNReal.toReal_nonneg
    _ ≤ (μ R.event).toReal * ((147456 * (K : ℝ)) *
        D (inside := inside) (active := active) geo R.test.field) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haxis (by positivity)) ENNReal.toReal_nonneg
    _ = _ := by ring

end Lorentz.Transport
