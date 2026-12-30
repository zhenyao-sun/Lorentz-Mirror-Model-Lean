module

public import Lorentz.Transport.RemovalFresh
public import Lorentz.Transport.RemovalSiteSum
public import Lorentz.Transport.OutputEnergy

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Network Network.ExposedWire Network.PhysicalEnergy MeasureTheory ProbabilityTheory Surgery
open scoped Classical ENNReal

private theorem uniformFilling_integral_at {ι : Type*} [Fintype ι]
    (R : FreshExposureRecord ι) (y : R.nominal.hidden) (f : Pairing → ℝ) :
    (∫ p, f (p y) ∂R.uniformFilling) = uniformMean (fun c ↦ f (pairingColor c)) := by
  let : Nonempty Pairing := ⟨.straight⟩
  let pLaw : Measure Pairing := uniformOn Set.univ
  let eval : R.Filling → Pairing := Function.eval y
  have hmap : R.uniformFilling.map eval = pLaw := by
    change R.uniformFilling.map (Function.eval y) = _
    rw [R.uniformFilling_eq_pi, Measure.pi_map_eval]
    have hu : (uniformOn (Set.univ : Set Pairing)) Set.univ = 1 := measure_univ
    simp only [hu, Finset.prod_const_one, one_smul,pLaw]
  have heval : Measurable eval := measurable_pi_apply y
  have hf : Measurable f := measurable_of_finite f
  calc
    _ = ∫ p, f p ∂(R.uniformFilling.map eval) :=
      (integral_map heval.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [hmap, integral_uniformFinite_eq_average,
        ← pairingColorEquiv.sum_comp f, show Fintype.card Pairing = 3 by decide]
      norm_num [uniformMean, pairingColorEquiv]

/-- Integrating an actual one-site energy jump over the fresh hidden
filling is exactly the centered average of the removed site's three
pairings. The other hidden sites remain spliced out of all reads. -/
theorem removalRecord_jump_average {ι : Type*} [Fintype ι] {inside active : Finset Vertex}
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active)
    (geo : PhysicalEnergy.Geometry) (x : Active inside active) :
    let base := R.test.field
    (∫ a, D (inside := inside) (active := active.erase x.val) geo (fill R.nominal.hidden base a) -
      D (inside := inside) (active := active) geo (fill R.nominal.hidden base a) ∂R.uniformFilling) =
      uniformMean (fun p ↦ D (inside := inside) (active := active.erase x.val)
          geo (switch base x.val (pairingColor p)) - D (inside := inside) (active := active) geo base) := by
  intro base
  let y : R.nominal.hidden := ⟨x.val,hhidden.symm ▸ x.property⟩
  have hpost (a : R.Filling) (z : Vertex) (hz : z ∈ spliceInterior inside (active.erase x.val)) :
      fill R.nominal.hidden base a z = switch base x.val (a y) z := by
    by_cases he : z = x.val
    · subst z
      rw [switch_at]
      simp [fill, y, y.property]
    · have ha : z ∉ active := fun ha ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_erase.mpr ⟨he,ha⟩)
      rw [switch_eq_of_ne _ _ _ _ he,fill_visible _ _ _]
      intro hh
      exact ha (Finset.mem_inter.mp (hhidden ▸ hh)).2
  have hold (a : R.Filling) (z : Vertex) (hz : z ∈ spliceInterior inside active) :
      fill R.nominal.hidden base a z = base z :=
    fill_visible _ _ _ (fun h ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp (hhidden ▸ h)).2)
  let jump (b : Pairing) := D (inside := inside) (active := active.erase x.val)
      geo (switch base x.val b) - D (inside := inside) (active := active) geo base
  calc
    _ = ∫ a, jump (a y) ∂R.uniformFilling := by
      apply integral_congr_ae
      apply ae_of_all
      intro a
      change D (inside := inside) (active := active.erase x.val) geo (fill R.nominal.hidden base a) -
        D (inside := inside) (active := active) geo (fill R.nominal.hidden base a) = jump (a y)
      rw [outputEnergy_D_eq_of_visible (hpost a) geo,outputEnergy_D_eq_of_visible (hold a) geo]
    _ = _ := uniformFilling_integral_at R y jump

/-- The bound for the actual one-site jump inside any measured fresh
record. It uses the circuit visit count of the frozen physical graph. -/
theorem removalRecord_jump_le {ι : Type*} [Fintype ι] {inside active : Finset Vertex}
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active)
    (geo : PhysicalEnergy.Geometry) (x : Active inside active) (code : Dart ↪ ℕ) (r : ℕ) :
    let base := R.test.field
    (∫ a, D (inside := inside) (active := active.erase x.val) geo (fill R.nominal.hidden base a) -
      D (inside := inside) (active := active) geo (fill R.nominal.hidden base a) ∂R.uniformFilling) ≤
      (4 * physicalCircuitVisitMean base code (2*r+3) x +
        (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r + 3 / 16 * geo.weak) * H geo base x := by
  intro base
  rw [removalRecord_jump_average R hhidden geo x]
  unfold D H
  simp only [← Finset.sum_sub_distrib,uniformMean]
  rw [Finset.sum_comm,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum (fun axis _ ↦ physicalRemoval_mean_of_physical_visits geo axis base x code r)

end Lorentz.Transport
