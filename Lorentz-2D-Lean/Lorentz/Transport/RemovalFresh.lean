module

public import Lorentz.Transport.ForestCircuitCharge
public import Lorentz.ExposureFresh

@[expose] public section

namespace Lorentz.Transport

open Exposure MeasureTheory
open scoped Classical ENNReal

/-- During a short comparison, the later removal event is fixed by the
visible field and the original clocks. A formerly active peer need not
remain potential at the later time. The separation test at the initial
time already excludes it from the enlarged return inspection. -/
theorem freshRecord_laterActive_completed {ι : Type*} [Fintype ι] (R : FreshExposureRecord ι)
    (p : R.Filling) (v : ι ⊕ ι → ℝ)
    (hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active)
    {t : ℝ} (ht : R.test.time ≤ t)
    (hα : R.test.alpha ≤ 1/8)
    (hg : R.test.threshold t ≤ 2 * R.test.threshold R.test.time) (i : ι) :
    ({R.test.atTime t with field := fill R.nominal.hidden R.test.field p} : ClockTest ι).active
        (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i ↔
      (R.test.atTime t).active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i := by
  simp only [ClockTest.active,ClockTest.atTime]
  rw [R.test_distance]
  apply sampledActive_fill_iff
  intro heligible x _ hnom y _ hyx hclose hyhidden
  obtain ⟨j,hj,hjnom⟩ := R.hidden_active y hyhidden
  rw [← R.test_nomination] at hjnom
  have hji : j ≠ i := by
    rintro rfl
    exact hyx (Option.some.inj (hjnom.symm.trans hnom))
  have hjPotential : Potential (fun z ↦ v (.inl z)) R.test.time j :=
    (hv.1 j).mpr ((R.observation.alive_iff j).mpr ((R.observation.active_iff j).mp hj).1.1)
  have hsep := heligible.2 R.test.time ⟨R.start_le_time,ht⟩ j hji hjPotential
  have hsize : R.test.alpha * (R.test.threshold t * Real.exp (-(v (.inr i)))) ≤
      (2 * R.test.alpha) * (R.test.threshold R.test.time * Real.exp (-(v (.inr i)))) := by
    calc
      _ ≤ R.test.alpha * ((2 * R.test.threshold R.test.time) * Real.exp (-(v (.inr i)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le) R.alpha_nonneg
      _ = _ := by ring
  have hfar := nominee_outside_inspection R.radius_ge_one (by linarith only [hα] : 2 * R.test.alpha ≤ 1/4)
    (R.spacing i j hji.symm) (mul_nonneg R.threshold_nonneg (Real.exp_pos _).le) hsep.le
    (R.near i x (by simpa only [R.test_nomination] using hnom))
    (R.near j y (by simpa only [R.test_nomination] using hjnom))
  linarith only [hclose,hsize,hfar]

end Lorentz.Transport
