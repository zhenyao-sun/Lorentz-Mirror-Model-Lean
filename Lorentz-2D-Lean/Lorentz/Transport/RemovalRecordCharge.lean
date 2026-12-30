module

public import Lorentz.Transport.RemovalRecordStep
public import Lorentz.Transport.ResponseOutput

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Network Network.ExposedWire Network.PhysicalEnergy MeasureTheory
open scoped Classical ENNReal

/-- Total energy of active stars along the actual capped physical
circuits. Both minimizing coordinates contribute. -/
noncomputable def physicalCircuitTotal {inside active : Finset Vertex}
    (ω : Config) (code : Dart ↪ ℕ) (cap : ℕ) (geo : PhysicalEnergy.Geometry) : ℝ :=
  ∑ axis : Bool, physicalCircuitAxisTotal (inside := inside) (active := active) ω code cap geo axis

theorem physicalCircuitVisitMean_eq_average {inside active : Finset Vertex} (ω : Config)
    (code : Dart ↪ ℕ) (cap : ℕ) (geo : PhysicalEnergy.Geometry) (hweak : 0 < geo.weak) :
    (∑ x : Active inside active, physicalCircuitVisitMean ω code cap x * H geo ω x) =
      (∑ colors : ExposedVertex inside active → Fin 3,
        physicalCircuitTotal (inside := inside) (active := active)
          (fillActive inside active ω colors) code cap geo) /
        (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) := by
  unfold H physicalCircuitTotal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Active inside active)))]
  simp_rw [physicalCircuitVisitMean_axis_eq ω code cap geo _ hweak]
  rw [← Finset.sum_div, Finset.sum_comm]

private theorem removalRecordSite_bijective {ι : Type*} [Fintype ι] (R : FreshExposureRecord ι)
    (hhidden : R.nominal.hidden = R.observation.activeNominees) :
    Function.Bijective (removalRecordSite R hhidden) := by
  constructor
  · intro i j he
    have hi := removalRecordSite_nomination R hhidden i
    have hj := removalRecordSite_nomination R hhidden j
    rw [he] at hi
    by_contra hij
    have hij' : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
    rw [R.test_nomination] at hi hj
    exact Finset.disjoint_left.mp (R.nominal.pairwise_disjoint hij')
      ((R.nominal.tile i.val).choices_subset _ (R.choice i.val _ hi))
      ((R.nominal.tile j.val).choices_subset _ (R.choice j.val _ hj))
  · intro x
    have hx : x.val ∈ R.observation.activeNominees := hhidden ▸ x.property
    obtain ⟨i,hi,hx⟩ := (FreshExposureRecord.mem_activeNominees _ _).mp hx
    exact ⟨⟨i,hi⟩,Subtype.ext (Option.some.inj ((removalRecordSite_nomination R hhidden ⟨i,hi⟩).symm.trans hx))⟩

set_option maxHeartbeats 600000 in
/-- The summed single-removal circuit term on a measured fresh branch
is the actual circuit energy integrated under the original exposure
law restricted to that branch. -/
theorem removalRecord_circuit_charge_eq {ι : Type*} [Fintype ι] {inside : Finset Vertex}
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = R.observation.activeNominees)
    (hinside : R.nominal.hidden ⊆ inside) (geo : PhysicalEnergy.Geometry) (hweak : 0 < geo.weak)
    (code : Dart ↪ ℕ) (cap : ℕ) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (p : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites, (R.nominal.tile i).siteMass q mass
        (fill R.nominal.sites R.exterior p) y) ≤ 1) :
    let law := R.law q hq mass hcap
    let active := R.nominal.hidden
    let x (i : R.observation.active) : Active inside active :=
      ⟨(removalRecordSite R hhidden i).val,Finset.mem_inter.mpr
        ⟨hinside (removalRecordSite R hhidden i).property,(removalRecordSite R hhidden i).property⟩⟩
    (law R.event).toReal * (∑ i, physicalCircuitVisitMean R.test.field code cap (x i) *
      H geo R.test.field (x i)) =
      ∫ a, physicalCircuitTotal (inside := inside) (active := active)
        (fill R.nominal.sites R.exterior a.1) code cap geo ∂law.restrict R.event := by
  classical
  intro law active x
  let base := R.test.field
  let V := Active inside active
  have hact : R.nominal.hidden = inside ∩ active := (Finset.inter_eq_right.mpr hinside).symm
  let E : R.observation.active ≃ V :=
    (Equiv.ofBijective (removalRecordSite R hhidden) (removalRecordSite_bijective R hhidden)).trans
      (Equiv.subtypeEquivRight (fun _ ↦ by rw [hact]))
  have hE (i : R.observation.active) : E i = x i := by
    exact Subtype.ext rfl
  let cost (p : R.Filling) := physicalCircuitTotal (inside := inside) (active := active)
    (fill R.nominal.hidden base p) code cap geo
  have hfill (colors : ExposedVertex inside active → Fin 3) :
      cost (fun a ↦ pairingFillingOfColors colors ⟨a.val,hact ▸ a.property⟩) =
        physicalCircuitTotal (inside := inside) (active := active)
          (fillActive inside active base colors) code cap geo := by
    unfold cost
    congr 1
    funext y
    unfold fillActive fill
    by_cases hy : y ∈ R.nominal.hidden
    · rw [dite_eq_left hy,dite_eq_left (hact ▸ hy)]
      simp only [pairingFillingOfColors]
    · rw [dite_eq_right hy,dite_eq_right (fun h ↦ hy (hact.symm ▸ h))]
  have hMean := completedRecord_filling_average R hact cost
    (fun colors ↦ physicalCircuitTotal (inside := inside) (active := active)
      (fillActive inside active base colors) code cap geo) hfill
  have hrecord := completedRecord_readHidden_integral R q hq mass hcap cost
  dsimp only at hrecord
  have hrewrite :
      (∫ a, physicalCircuitTotal (inside := inside) (active := active)
        (fill R.nominal.sites R.exterior a.1) code cap geo ∂law.restrict R.event) =
        ∫ a, cost (R.readHidden a.1) ∂law.restrict R.event := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem R.measurableSet_event] with a ha
    obtain ⟨⟨p,hp⟩,_,_⟩ := ha
    unfold cost base
    rw [← hp,R.readHidden_complete,R.field_completed]
  rw [hrewrite,hrecord,hMean]
  change (R.law q hq mass hcap R.event).toReal *
    (∑ i, physicalCircuitVisitMean base code cap (x i) * H geo base (x i)) =
    (R.law q hq mass hcap R.event).toReal * _
  apply congrArg (fun u : ℝ ↦ (R.law q hq mass hcap R.event).toReal * u)
  unfold weightedMean
  rw [← Finset.mul_sum,mul_comm,← div_eq_mul_inv,
    ← physicalCircuitVisitMean_eq_average (inside := inside) (active := active) base code cap geo hweak]
  have he := E.sum_comp (fun a ↦ physicalCircuitVisitMean base code cap a * H geo base a)
  simpa only [hE] using he


set_option maxHeartbeats 850000 in
/-- First-order drift of the actual physical expected energy on a
measured fresh branch. The remainder comes from the true quadratic
simultaneous-removal probability. -/
theorem removalRecord_actual_step_le {ι : Type*} [Fintype ι] {inside : Finset Vertex}
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = R.observation.activeNominees)
    (hinside : R.test.inside = (inside : Set Vertex))
    (geo : PhysicalEnergy.Geometry) (hweak : 0 < geo.weak) (code : Dart ↪ ℕ) (r : ℕ)
    {h : ℝ} (hh : 0 ≤ h) (hTime : 0 ≤ R.test.time)
    (hα : R.test.alpha ≤ 1/8) (hShort : R.test.threshold (R.test.time+h) ≤ 2 * R.test.threshold R.test.time)
    (hg : ∀ t ∈ Set.Icc R.test.start R.test.time, 0 ≤ R.test.threshold t)
    (hgrowth : ∀ t ∈ Set.Icc R.test.time (R.test.time+h),
      R.test.threshold t ≤ R.test.threshold R.test.time * Real.exp ((t-R.test.time)/2))
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (p : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites, (R.nominal.tile i).siteMass q mass
        (fill R.nominal.sites R.exterior p) y) ≤ 1) :
    let base := R.test.field
    let active := R.nominal.hidden
    let err := (1 / 8 : ℝ) * (1 / 3 : ℝ)^r + 3 / 16 * geo.weak
    let sample (u : ℝ) (a : ExposureOutcome ι R.nominal.sites) :=
      SquareSample.fromExposure R.nominal.sites inside R.exterior Finset.univ
        R.test.distance R.test.threshold R.test.start u R.test.alpha a
    let law := R.law q hq mass hcap
    let t := R.test.time+h
    let B := ∑ z : R.Filling × Finset ι,
      |D (inside := inside) (active := z.2.biUnion (fun i ↦ (R.test.nomination i).toFinset))
          geo (fill R.nominal.hidden base z.1) -
        D (inside := inside) (active := active) geo (fill R.nominal.hidden base z.1)|
    (∫ a, (sample t a).fullEnergy geo R.exterior -
      (sample R.test.time a).fullEnergy geo R.exterior ∂law.restrict R.event) ≤
      (2001*h) *
        (4 * (∫ a, physicalCircuitTotal (inside := inside) (active := active)
            (fill R.nominal.sites R.exterior a.1) code (2*r+3) geo ∂law.restrict R.event) +
          (2*err) * (∫ a, D (inside := inside) (active := active) geo
            (fill R.nominal.sites R.exterior a.1) ∂law.restrict R.event)) +
        ((law R.event).toReal * B * (Fintype.card ι : ℝ)^2) * (2001*h)^2 := by
  classical
  intro base active err sample law t B
  let V := Active inside active
  have hactSub : active ⊆ inside := by
    intro y hy
    change y ∈ R.nominal.hidden at hy
    obtain ⟨i,hi,hn⟩ := (FreshExposureRecord.mem_activeNominees _ _).mp (hhidden ▸ hy)
    have ha := ((R.observation.active_iff i).mp hi).2
    obtain ⟨w,hw,hwN,_⟩ := ha
    have he := Option.some.inj (hn.symm.trans hwN)
    simpa only [hinside,SetLike.mem_coe,← he] using hw
  have hact : R.nominal.hidden = inside ∩ active := (Finset.inter_eq_right.mpr hactSub).symm
  let x (i : R.observation.active) : V :=
    ⟨(removalRecordSite R hhidden i).val,Finset.mem_inter.mpr
      ⟨hactSub (removalRecordSite R hhidden i).property,(removalRecordSite R hhidden i).property⟩⟩
  let E₀ : R.observation.active ≃ V :=
    (Equiv.ofBijective (removalRecordSite R hhidden) (removalRecordSite_bijective R hhidden)).trans
      (Equiv.subtypeEquivRight (fun _ ↦ by rw [hact]))
  have hx (i : R.observation.active) : E₀ i = x i := Subtype.ext rfl
  let jump (i : R.observation.active) :=
    (4 * physicalCircuitVisitMean base code (2*r+3) (x i) + err) * H geo base (x i)
  let E (p : R.Filling) (mask : Finset ι) :=
    D (inside := inside) (active := mask.biUnion (fun i ↦ (R.test.nomination i).toFinset))
        geo (fill R.nominal.hidden base p) -
        D (inside := inside) (active := active) geo (fill R.nominal.hidden base p)
  have ht : R.test.time ≤ t := by dsimp [t]; linarith only [hh]
  have hStep :
      (∫ a, (sample t a).fullEnergy geo R.exterior -
        (sample R.test.time a).fullEnergy geo R.exterior ∂law.restrict R.event) =
      ∫ a, E (R.readHidden a.1) (((R.test.atTime t).observe a.2.2).active) ∂law.restrict R.event := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem R.measurableSet_event] with a ha
    exact removalRecord_actual_increment R hhidden hinside geo a ha ht hα hShort
  let A := (law R.event).toReal
  let C := ∫ a, physicalCircuitTotal (inside := inside) (active := active)
        (fill R.nominal.sites R.exterior a.1) code (2*r+3) geo ∂law.restrict R.event
  let Dmean := ∫ a, D (inside := inside) (active := active) geo
        (fill R.nominal.sites R.exterior a.1) ∂law.restrict R.event
  have hc : A * (∑ i, physicalCircuitVisitMean base code (2*r+3) (x i) * H geo base (x i)) = C :=
    removalRecord_circuit_charge_eq R hhidden hactSub geo hweak code (2*r+3) q hq mass hcap
  have hD : Dmean = A * D (inside := inside) (active := active) geo base := by
    calc
      _ = ∫ _a, D (inside := inside) (active := active) geo base ∂law.restrict R.event := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem R.measurableSet_event] with a ha
        exact outputEnergy_D_eq_on_record geo R hact a ha
      _ = _ := by simp [A,measureReal_def]
  have hsum : (∑ i, H geo base (x i)) ≤ 2 * D (inside := inside) (active := active) geo base := by
    have he := E₀.sum_comp (fun a : V ↦ H geo base a)
    simp only [hx] at he
    rw [he]
    exact sum_H_le_two_D geo base
  have hErr : 0 ≤ err := add_nonneg (by positivity) (mul_nonneg (by norm_num) geo.weak_nonneg)
  have hp : A * (∑ i, jump i) ≤ 4*C + (2*err)*Dmean := by
    simp only [jump,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    have hA : 0 ≤ A := ENNReal.toReal_nonneg
    have he := mul_le_mul_of_nonneg_left hsum (mul_nonneg hA hErr)
    rw [hD]
    linarith only [hc,he]
  rw [hStep]
  have hActual := removalRecord_step_integrated R hhidden hactSub geo code r hh hTime hg hgrowth q hq mass hcap
  change _ ≤ (2001*h) * (4*C + (2*err)*Dmean) +
    (A*B*(Fintype.card ι : ℝ)^2)*(2001*h)^2
  have hActual' : (∫ a, E (R.readHidden a.1) (((R.test.atTime t).observe a.2.2).active)
      ∂law.restrict R.event) ≤ A * ((2001*h)*(∑ i, jump i) + B*(Fintype.card ι : ℝ)^2*(2001*h)^2) := by
    simpa only [jump,err,add_assoc] using hActual
  refine hActual'.trans ?_
  have hz := mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2001) hh)
  linarith only [hz]

end Lorentz.Transport
