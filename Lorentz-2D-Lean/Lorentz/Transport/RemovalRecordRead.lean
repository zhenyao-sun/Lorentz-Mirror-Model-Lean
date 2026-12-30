module

public import Lorentz.Transport.RemovalRecordMask
public import Lorentz.Transport.OutputEnergy

@[expose] public section

namespace Lorentz.Transport

open Exposure MeasureTheory Network Network.PhysicalEnergy
open scoped Classical ENNReal

variable {ι : Type*} [Fintype ι]


/-- The old active set read from an actual finite sample is the hidden
set of its fresh record. -/
theorem removalRecord_sample_active_old {inside : Finset Vertex}
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = R.observation.activeNominees)
    (hinside : R.test.inside = (inside : Set Vertex))
    (a : ExposureOutcome ι R.nominal.sites) (ha : a ∈ R.event) :
    (SquareSample.fromExposure R.nominal.sites inside R.exterior Finset.univ
      R.test.distance R.test.threshold R.test.start R.test.time R.test.alpha a).active =
      R.nominal.hidden := by
  classical
  let T : ClockTest ι := {R.test with field := fill R.nominal.sites R.exterior a.1}
  have hn : a.2.1 = T.nomination := ha.2.1.trans R.test_nomination.symm
  have hO := (T.mem_maskEvent_iff_observe a.2.2 _ _).mp ha.2.2
  rw [SquareSample.fromExposure_active_eq, hhidden]
  calc
    _ = (T.observe a.2.2).activeNominees := by
      unfold sampledActiveVertices ClockObservation.activeNominees ClockTest.observe
      simp only [hn,T,ClockTest.active,hinside,Option.toFinset]
      rfl
    _ = _ := by
      unfold ClockObservation.activeNominees
      rw [hO.2]

/-- The finite branch score in the time-step comparison is the actual
change of the two physical energy samples. The later mask can be
computed using the old visible field because its return inspection
misses every hidden peer. -/
theorem removalRecord_actual_increment {inside : Finset Vertex}
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = R.observation.activeNominees)
    (hinside : R.test.inside = (inside : Set Vertex)) (geo : PhysicalEnergy.Geometry)
    (a : ExposureOutcome ι R.nominal.sites) (ha : a ∈ R.event)
    {t : ℝ} (ht : R.test.time ≤ t) (hα : R.test.alpha ≤ 1/8)
    (hg : R.test.threshold t ≤ 2 * R.test.threshold R.test.time) :
    let base := R.test.field
    let sample (u : ℝ) := SquareSample.fromExposure R.nominal.sites inside R.exterior Finset.univ
      R.test.distance R.test.threshold R.test.start u R.test.alpha a
    let active := R.nominal.hidden
    let later := removalRecordFuture R t a.2.2
    let completed := fill R.nominal.hidden base (R.readHidden a.1)
    (sample t).fullEnergy geo R.exterior - (sample R.test.time).fullEnergy geo R.exterior =
      D (inside := inside) (active := later) geo completed -
        D (inside := inside) (active := active) geo completed := by
  classical
  intro base sample active later completed
  obtain ⟨⟨p,hp⟩,hn,hm⟩ := ha
  have hread : R.readHidden a.1 = p := by rw [← hp,R.readHidden_complete]
  have hfield : fill R.nominal.sites R.exterior a.1 = completed := by
    rw [← hp,R.field_completed]
    change fill R.nominal.hidden base p = fill R.nominal.hidden base (R.readHidden a.1)
    rw [hread]
  have hcomp : completed = fill R.nominal.hidden R.test.field p := by
    unfold completed base
    rw [hread]
  have hv : a.2.2 ∈ R.test.maskEvent R.observation.alive R.observation.active := by
    rw [hfield,hcomp] at hm
    rwa [R.maskEvent_completed p] at hm
  have hactive (u : ℝ) : (sample u).active =
      (({R.test.atTime u with field := completed} : ClockTest ι).observe a.2.2).activeNominees := by
    rw [show (sample u).active = _ from SquareSample.fromExposure_active_eq _ _ _ _ _ _ _ _ _ a]
    unfold sampledActiveVertices ClockObservation.activeNominees ClockTest.observe
    simp only [ClockTest.active,ClockTest.atTime]
    simp only [hfield,hn,← R.test_nomination,hinside,Option.toFinset]
    rfl
  have hOld : (sample R.test.time).active = active := by
    change (sample R.test.time).active = R.nominal.hidden
    rw [hactive,hhidden]
    have hEq : {R.test.atTime R.test.time with field := completed} =
        ({R.test with field := completed} : ClockTest ι) := by cases R.test; rfl
    rw [hEq]
    have hmask : a.2.2 ∈ ({R.test with field := completed} : ClockTest ι).maskEvent
        R.observation.alive R.observation.active := by
      rw [hcomp,R.maskEvent_completed]
      exact hv
    have hmask' := (({R.test with field := completed} : ClockTest ι).mem_maskEvent_iff_observe
      a.2.2 _ _).mp hmask
    simp only [ClockObservation.activeNominees,hmask'.2]
  have hNew : (sample t).active = later := by
    rw [hactive]
    have ha' : (({R.test.atTime t with field := completed} : ClockTest ι).observe a.2.2).active =
        ((R.test.atTime t).observe a.2.2).active := by
      ext i
      rw [ClockObservation.active_iff,ClockObservation.active_iff,hcomp]
      exact freshRecord_laterActive_completed R p a.2.2 hv ht hα hg i
    simp only [later,removalRecordFuture,ClockObservation.activeNominees,ha']
  have he (u : ℝ) : (sample u).fullEnergy geo R.exterior =
      1 + D (inside := inside) (active := (sample u).active) geo completed := by
    change 1 + D (inside := inside) (active := (sample u).active) geo ((sample u).field R.exterior) =
      1 + D (inside := inside) (active := (sample u).active) geo completed
    apply congrArg (fun v : ℝ ↦ 1 + v)
    apply outputEnergy_D_eq_of_visible
    intro z hz
    rw [← hfield]
    exact SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ a (Finset.mem_sdiff.mp hz).1
  rw [he t, he R.test.time,hOld,hNew]
  ring

end Lorentz.Transport
