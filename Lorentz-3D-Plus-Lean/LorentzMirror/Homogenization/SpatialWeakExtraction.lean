import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sequences

open Filter Set
open scoped Topology

namespace LorentzMirror.Homogenization

/-- Simultaneous extraction for the bounded scalar pairings of a countable
product-test family. The same subsequence is used for all tests. -/
theorem spatialPairings_subsequence {Test : Type*} [Countable Test]
    (a : ℕ → Test → ℂ) (C : Test → ℝ)
    (ha : ∀ n t, ‖a n t‖ ≤ C t) :
    ∃ (r : ℕ → ℕ) (l : Test → ℂ), StrictMono r ∧
      ∀ t, Tendsto (fun n => a (r n) t) atTop (𝓝 (l t)) ∧ ‖l t‖ ≤ C t := by
  let S := ∀ t : Test, Metric.closedBall (0 : ℂ) (C t)
  have hcompact (t : Test) : IsCompact (Metric.closedBall (0 : ℂ) (C t)) :=
    isCompact_closedBall _ _
  let (t : Test) : CompactSpace (Metric.closedBall (0 : ℂ) (C t)) :=
    isCompact_iff_compactSpace.mp (hcompact t)
  let x (n : ℕ) : S := fun t => ⟨a n t, by simpa [Metric.mem_closedBall, dist_eq_norm] using ha n t⟩
  obtain ⟨l, r, hr, ht⟩ := CompactSpace.tendsto_subseq x
  refine ⟨r, fun t => (l t).val, hr, fun t => ⟨?_, ?_⟩⟩
  · exact (continuous_subtype_val.comp (continuous_apply t)).continuousAt.tendsto.comp ht
  · have hm : (l t).val ∈ Metric.closedBall (0 : ℂ) (C t) := (l t).property
    rwa [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hm

end LorentzMirror.Homogenization
