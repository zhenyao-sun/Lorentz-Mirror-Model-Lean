module

public import Lorentz.Transport.DepthEntry
public import Lorentz.Transport.OutputSupport

@[expose] public section

namespace Lorentz.Transport

open Exposure Network Network.ExposedWire Network.PhysicalEnergy

variable {inside active : Finset Vertex}

noncomputable def outputWireEquiv {ω η : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = η x) :
    Wires inside active ω ≃ Wires inside active η :=
  Equiv.subtypeEquivRight fun i ↦ by rw [otherIndex_agree_inactive h]

theorem outputWireEquiv_end {ω η : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (e : Wires inside active ω) (side : Bool) :
    endEquiv η (outputWireEquiv h e, side) = endEquiv ω (e, side) := by
  apply (endIndex inside active).injective
  change (endIndex inside active)
      ((endIndex inside active).symm (incidenceEnd (otherIndex η) (outputWireEquiv h e, side))) =
    (endIndex inside active)
      ((endIndex inside active).symm (incidenceEnd (otherIndex ω) (e, side)))
  simp only [Equiv.apply_symm_apply]
  cases side
  · rfl
  · change otherIndex η e.val = otherIndex ω e.val
    exact congrFun (otherIndex_agree_inactive h).symm e.val

private theorem outputSubtracted_eq {ω η : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (geo : Geometry) (axis : Bool) (u : LabelVertex inside active → ℝ) :
    subtracted geo axis ω u = subtracted geo axis η u := by
  rw [subtracted_eq, subtracted_eq]
  congr 2
  symm
  rw [← (outputWireEquiv h).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  have ht : tailVertex η (outputWireEquiv h e) = tailVertex ω e :=
    congrArg endVertex (outputWireEquiv_end h e false)
  have hh : headVertex η (outputWireEquiv h e) = headVertex ω e :=
    congrArg endVertex (outputWireEquiv_end h e true)
  simp only [wireCost, wireConstant, ht, hh]

/-- The physical subtracted energy is constant on a completed-output
fiber. Filling or observing the active pairings does not alter any
minimized wire, weak connection, or subtracted terminal term. -/
theorem outputEnergy_D_eq_of_visible {ω η : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = η x) (geo : Geometry) :
    D (inside := inside) (active := active) geo ω = D (inside := inside) (active := active) geo η := by
  apply Finset.sum_congr rfl
  intro axis _
  apply le_antisymm
  · exact (minimizer_le geo axis ω (minimizer geo axis η)).trans_eq (outputSubtracted_eq h geo axis _)
  · exact (minimizer_le geo axis η (minimizer geo axis ω)).trans_eq
      (outputSubtracted_eq h geo axis _).symm

/-- The exact harmonic predicate, and hence the selected minimizing
label, is unchanged by completing active pairings. -/
theorem outputEnergy_minimizer_eq_of_visible {ω η : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = η x) (geo : Geometry) (axis : Bool) :
    minimizer (inside := inside) (active := active) geo axis ω = minimizer geo axis η := by
  have ht (e : Wires inside active ω) :
      tailVertex η (outputWireEquiv h e) = tailVertex ω e :=
    congrArg endVertex (outputWireEquiv_end h e false)
  have hh (e : Wires inside active ω) :
      headVertex η (outputWireEquiv h e) = headVertex ω e :=
    congrArg endVertex (outputWireEquiv_end h e true)
  have hVariation (axis : Bool) (u f : LabelVertex inside active → ℝ) :
      firstVariation (graph geo axis η) u f = firstVariation (graph geo axis ω) u f := by
    simp only [graph,firstVariation_join]
    congr 2
    unfold firstVariation
    rw [← ((outputWireEquiv h).prodCongr (Equiv.refl (Fin 3))).sum_comp]
    apply Finset.sum_congr rfl
    rintro ⟨e,i⟩ _
    have he : ordinaryBlock geo axis η (outputWireEquiv h e,i) =
        ordinaryBlock geo axis ω (e,i) := by
      simp only [ordinaryBlock,ht,hh]
    exact congrArg (fun w : Wire (LabelVertex inside active) ↦ w.weight * w.step u * w.drop f) he
  have hPred : IsHarmonic (graph (inside := inside) (active := active) geo axis ω) =
      IsHarmonic (graph geo axis η) := by
    funext u
    simp only [IsHarmonic,hVariation]
  unfold minimizer
  have hChoose {A : Type} (P Q : A → Prop) (he : P = Q)
      (hP : ∃ x, P x) (hQ : ∃ x, Q x) : hP.choose = hQ.choose := by
    subst Q
    rfl
  exact hChoose _ _ hPred _ _

/-- The ordinary active-star energy in either coordinate agrees after
filling active pairings in the physical graph. -/
theorem outputEnergy_activeStar_eq_of_visible {ω η : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = η x) (geo : Geometry)
    (axis : Bool) (a : Active inside active) :
    activeStar ω (minimizer geo axis ω) a = activeStar η (minimizer geo axis η) a := by
  have ht (e : Wires inside active ω) :
      tailVertex η (outputWireEquiv h e) = tailVertex ω e :=
    congrArg endVertex (outputWireEquiv_end h e false)
  have hh (e : Wires inside active ω) :
      headVertex η (outputWireEquiv h e) = headVertex ω e :=
    congrArg endVertex (outputWireEquiv_end h e true)
  rw [outputEnergy_minimizer_eq_of_visible h geo axis]
  unfold activeStar
  rw [← (outputWireEquiv h).sum_comp]
  exact Finset.sum_congr rfl (fun e _ ↦ by rw [ht,hh]; simp [stepSq,ht,hh])

theorem outputEnergy_H_eq_of_visible {ω η : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = η x) (geo : Geometry)
    (a : Active inside active) : H geo ω a = H geo η a :=
  Finset.sum_congr rfl (fun axis _ ↦ outputEnergy_activeStar_eq_of_visible h geo axis a)

theorem outputEnergy_D_fill_active (ω : Config) (geo : Geometry) (x : ↥(inside ∩ active) → Pairing) :
    D (inside := inside) (active := active) geo (fill (inside ∩ active) ω x) =
      D (inside := inside) (active := active) geo ω :=
  outputEnergy_D_eq_of_visible
    (fun _ hy ↦ fill_visible _ _ _ fun hh ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hh).2) geo

open MeasureTheory
open scoped ENNReal

theorem outputEnergy_D_eq_on_record {ι : Type*} [Fintype ι]
    (geo : Geometry) (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active)
    (a : ExposureOutcome ι R.nominal.sites) (ha : a ∈ R.event) :
    D (inside := inside) (active := active) geo (fill R.nominal.sites R.exterior a.1) =
      D (inside := inside) (active := active) geo R.test.field := by
  obtain ⟨p, hp⟩ := ha.1
  rw [← hp, R.field_completed]
  apply outputEnergy_D_eq_of_visible _ geo
  intro y hy
  exact fill_visible _ _ _ (fun hx ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp (hhidden ▸ hx)).2)

/-- The physical depth-score expectation is charged to the actual energy
integrated under the same completed-output record. -/
theorem physicalDepthRecord_output_energy_le {ι : Type*} [Fintype ι]
    (geo : Geometry) (axis : Bool) (cut : Finset Vertex) (depth : Geometry.CutLine) (region : Set Point)
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active) (n : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1) :
    let μ := R.law q hq c hcap
    (∫ a, physicalDepthRecordScore geo axis cut depth region R hhidden n (R.readHidden a.1)
        ∂μ.restrict R.event) ≤
      (75 * (8 + (n : ℝ) * geo.weak)) *
        ∫ a, D (inside := inside) (active := active) geo (fill R.nominal.sites R.exterior a.1)
          ∂μ.restrict R.event := by
  intro μ
  have he : (∫ a, D (inside := inside) (active := active) geo (fill R.nominal.sites R.exterior a.1)
      ∂μ.restrict R.event) = (μ R.event).toReal * D (inside := inside) (active := active) geo R.test.field := by
    calc
      _ = ∫ _, D (inside := inside) (active := active) geo R.test.field ∂μ.restrict R.event := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem R.measurableSet_event] with a ha
        exact outputEnergy_D_eq_on_record geo R hhidden a ha
      _ = _ := by rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
  rw [he]
  apply (physicalDepthRecord_output_expected_le geo axis cut depth region R hhidden n q hq c hcap).trans_eq
  ring

/-- The actual output score bound on the finite key of a sampled fresh
record, in the form used when summing the completed-output law. -/
theorem physicalDepthFiber_output_energy_le {ι : Type*} [Fintype ι]
    (geo : Geometry) (axis : Bool) (cut : Finset Vertex) (depth : Geometry.CutLine) (region : Set Point)
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active)
    (hactive : R.nominal.hidden = R.observation.activeNominees) (n : ℕ)
    (v : ι ⊕ ι → ℝ) (hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1) :
    let μ := R.law q hq c hcap
    let ν := μ.restrict {a | outputFiber R.test R.exterior a =
      outputFiber R.test R.exterior (R.reference, R.nominal.nominated, v)}
    (∫ a, physicalDepthRecordScore geo axis cut depth region R hhidden n (R.readHidden a.1) ∂ν) ≤
      (75 * (8 + (n : ℝ) * geo.weak)) *
        ∫ a, D (inside := inside) (active := active) geo (fill R.nominal.sites R.exterior a.1) ∂ν := by
  intro μ ν
  have hν : ν = μ.restrict R.event := outputFiber_restrict_eq_record R hactive v hv q hq c hcap
  rw [hν]
  exact physicalDepthRecord_output_energy_le geo axis cut depth region R hhidden n q hq c hcap

end Lorentz.Transport
