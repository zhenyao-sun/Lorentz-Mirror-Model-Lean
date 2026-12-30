import LorentzMirror.Escape.Retention.PlaneProbeFlights
import Mathlib.MeasureTheory.Measure.Real

namespace LorentzMirror.Retention

open scoped Classical BigOperators ENNReal
open MeasureTheory

/-- Physical row coordinates. The position on its own axis is not
part of a row's label. -/
structure ProbeLine (d : ℕ) where
  axis : Fin d
  base : Site d

def ProbeLine.Contains {d : ℕ} (ℓ : ProbeLine d) (x : Site d) : Prop :=
  ∀ i, i ≠ ℓ.axis → x i = ℓ.base i

/-- Two transverse physical lines meet at most once. -/
theorem ProbeLine.intersection_unique {d : ℕ} (u v : ProbeLine d) (h : u.axis ≠ v.axis)
    {x y : Site d} (hxu : u.Contains x) (hxv : v.Contains x)
    (hyu : u.Contains y) (hyv : v.Contains y) : x = y := by
  funext i
  by_cases hi : i = u.axis
  · have hv : i ≠ v.axis := fun he => h (hi.symm.trans he)
    exact (hxv i hv).trans (hyv i hv).symm
  · exact (hxu i hi).trans (hyu i hi).symm

/-- A monotone fresh flight fragment has at most one forbidden
turn location for each listed transverse physical row. -/
theorem probeFragment_forbidden_count {d : ℕ} {I : Type*} [Fintype I]
    (line : ProbeLine d) (arrive : I ↪ Site d) (hon : ∀ i, line.Contains (arrive i))
    (listed : Finset (ProbeLine d)) :
    (Finset.univ.filter (fun i => ∃ v ∈ listed, line.axis ≠ v.axis ∧
      v.Contains (arrive i))).card ≤ listed.card := by
  classical
  let S := Finset.univ.filter (fun i => ∃ v ∈ listed, line.axis ≠ v.axis ∧
      v.Contains (arrive i))
  let label (i : ↥S) := (Finset.mem_filter.mp i.property).2.choose
  have hlabel (i : ↥S) := (Finset.mem_filter.mp i.property).2.choose_spec
  let pick (i : ↥S) : ↥listed := ⟨label i,(hlabel i).1⟩
  have hinj : Function.Injective pick := by
    intro i j h
    have he : label i = label j := congrArg Subtype.val h
    have hj := (hlabel j).2.2
    change (label j).Contains (arrive j.val) at hj
    rw [← he] at hj
    exact Subtype.ext (arrive.injective
      (line.intersection_unique (label i) (hlabel i).2.1 (hon i.val)
        (hlabel i).2.2 (hon j.val) hj))
  have h := Fintype.card_le_of_injective pick hinj
  simpa only [S,Fintype.card_coe] using h

/-- If a fresh flight has at most two fragments before its cutoff,
there are at most twice as many prohibited turning positions as
listed rows, with the transverse test evaluated separately on each
fragment. -/
theorem probeTwoFragments_forbidden_count {d : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (first second : ProbeLine d) (f : I ↪ Site d) (g : J ↪ Site d)
    (hf : ∀ i, first.Contains (f i)) (hg : ∀ j, second.Contains (g j))
    (listed : Finset (ProbeLine d)) :
    (Finset.univ.filter (fun i => ∃ v ∈ listed, first.axis ≠ v.axis ∧ v.Contains (f i))).card +
    (Finset.univ.filter (fun j => ∃ v ∈ listed, second.axis ≠ v.axis ∧ v.Contains (g j))).card
      ≤ 2*listed.card := by
  have h₁ := probeFragment_forbidden_count first f hf listed
  have h₂ := probeFragment_forbidden_count second g hg listed
  omega

/-- Union bound for the prohibited-turn events in one actual flight
fragment. The bound is conditional on the fragment's starting report
whenever the supplied measure is that conditional fresh law. -/
theorem probeFragment_forbidden_measure {d : ℕ} {I Ω : Type*} [Fintype I]
    [MeasurableSpace Ω] (μ : Measure Ω) (line : ProbeLine d) (arrive : I ↪ Site d)
    (hon : ∀ i, line.Contains (arrive i)) (listed : Finset (ProbeLine d))
    (event : I → Set Ω) (p : ℝ≥0∞) (hp : ∀ i, μ (event i) ≤ p) :
    μ (⋃ i ∈ (Finset.univ.filter (fun i => ∃ v ∈ listed, line.axis ≠ v.axis ∧
      v.Contains (arrive i))), event i) ≤ (listed.card : ℝ≥0∞)*p := by
  classical
  let S := Finset.univ.filter (fun i => ∃ v ∈ listed, line.axis ≠ v.axis ∧ v.Contains (arrive i))
  have hcard : S.card ≤ listed.card := probeFragment_forbidden_count line arrive hon listed
  calc
    _ ≤ ∑ i ∈ S, μ (event i) := measure_biUnion_finset_le S event
    _ ≤ ∑ _ ∈ S, p := Finset.sum_le_sum fun i _ => hp i
    _ = (S.card : ℝ≥0∞)*p := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hcard) le_rfl

end LorentzMirror.Retention
