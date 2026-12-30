import LorentzMirror.Moments.RetainedReportAnnealing
import LorentzMirror.Moments.CompletedDurationBudget

namespace LorentzMirror.Moments
open MeasureTheory Retention Homogenization DirectedNetwork
open scoped Classical BigOperators unitInterval

noncomputable section
variable {d : ℕ} (sites : Finset (Site d)) (p : ℝ)
  (selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d))

/-- The positive atoms of the actual joint cut and signed report law,
before weighting by the cut configuration. -/
abbrev PositiveMomentReport :=
  {z : Σ c : CutSample sites, MomentReport sites c //
    momentReportLaw sites p z.1 (momentReportFibre sites selectCore z.1 z.2) ≠ 0}

instance : Fintype (PositiveMomentReport sites p selectCore) := Fintype.ofFinite _

variable {sites p selectCore}

namespace PositiveMomentReport
variable (z : PositiveMomentReport sites p selectCore)

abbrev cut := z.val.1
abbrev report := z.val.2
abbrev volume := sampleVolume sites z.cut
abbrev sample := momentReportRepresentative sites p selectCore z.cut z.report z.property
abbrev environment := profileEnvironment z.volume.sites z.sample.1
abbrev core := selectCore z.cut (fun i => (z.sample.1 i).1) (observedActiveBits z.volume z.sample)
abbrev signs := z.volume.pathSignsOfHalfSigns z.environment z.sample.2
abbrev orientation := z.volume.orientationFromSigns z.environment z.core z.signs
abbrev graph := z.volume.directed z.environment z.core z.orientation

def mass (rate : I) : ℝ :=
  (cutLaw sites rate).real {z.cut} *
    (momentReportLaw sites p z.cut).real (momentReportFibre sites selectCore z.cut z.report)

theorem mass_nonneg (rate : I) : 0 ≤ z.mass rate :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem ground : z.graph.ReachesGround :=
  z.volume.reachesGround z.environment z.core z.orientation

theorem balanced : z.graph.Balanced :=
  z.volume.orientationFromSigns_balanced z.environment z.core z.signs

/-- Choose the unique grounded all-ones potential from the graph used
in the actual completed walks. -/
def onesPotential : z.volume.Interior z.environment z.core → ℝ :=
  (z.graph.grounded_existsUnique z.ground (fun _ => 1)).exists.choose

theorem grounded_onesPotential : z.graph.grounded z.onesPotential = (fun _ => 1) :=
  (z.graph.grounded_existsUnique z.ground (fun _ => 1)).exists.choose_spec

theorem forward_duration_le (n : ℕ) :
    (∑ q : z.graph.SourceTape n, z.graph.sourceTapeWeight q *
      (z.graph.sourceContinuationLength q : ℝ)^2) ≤
      4 * (d : ℝ) * sites.card + 4 * (d : ℝ)^2 * ∑ x, z.onesPotential x := by
  obtain ⟨w, hw, hbound⟩ := z.volume.cutSourceContinuationLength_sq_le z.environment z.core z.signs n
  have he := (z.graph.grounded_existsUnique z.ground (fun _ => 1)).unique hw z.grounded_onesPotential
  rwa [he] at hbound

theorem reverse_duration_le (n : ℕ) :
    let R := z.graph.reverseNetwork
    (∑ q : R.SourceTape n, R.sourceTapeWeight q * (R.sourceContinuationLength q : ℝ)^2) ≤
      4 * (d : ℝ) * sites.card + 4 * (d : ℝ)^2 * ∑ x, z.onesPotential x := by
  intro R
  have h := z.graph.reverse_sourceContinuationLength_sq_le z.ground z.balanced (d : ℝ)
    (Nat.cast_nonneg _) (z.volume.orientationFromSigns_outDegree_le z.environment z.core z.signs)
    z.onesPotential z.grounded_onesPotential n
  have hc : (Fintype.card (z.volume.Arrow z.environment z.core z.orientation) : ℝ) ≤
      4 * (d : ℝ) * sites.card := by
    exact_mod_cast z.volume.arrow_count_le z.environment z.core z.orientation
  exact h.trans (add_le_add_left hc _)


variable (rate : I)

/-- A finite sum on positive report atoms is a sum under the exact joint
cut/report weights, with zero contribution from a null fibre. -/
theorem sum_mass_mul (f : PositiveMomentReport sites p selectCore → ℝ) :
    (∑ z, z.mass rate * f z) =
      ∑ c : CutSample sites, (cutLaw sites rate).real {c} *
        ∑ b : MomentReport sites c, (momentReportLaw sites p c).real
          (momentReportFibre sites selectCore c b) *
          if hb : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0
          then f ⟨⟨c,b⟩,hb⟩ else 0 := by
  let A := Σ c : CutSample sites, MomentReport sites c
  let P (z : A) := momentReportLaw sites p z.1 (momentReportFibre sites selectCore z.1 z.2) ≠ 0
  let g (z : A) :=
    (cutLaw sites rate).real {z.1} * (momentReportLaw sites p z.1).real
      (momentReportFibre sites selectCore z.1 z.2) * if h : P z then f ⟨z,h⟩ else 0
  have hsub := Finset.sum_subtype (p := P) (F := inferInstance) (Finset.univ.filter P)
    (fun z => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) g
  have hwhole : ∑ z ∈ (Finset.univ : Finset A).filter P, g z = ∑ z : A, g z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hn
    have h : ¬ P z := fun hp => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
    simp [g,h]
  calc
    _ = ∑ z : PositiveMomentReport sites p selectCore, g z.val := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [g, dite_eq_left (show P z.val from z.property), mass]
    _ = ∑ z : A, g z := hsub.symm.trans hwhole
    _ = _ := by
      simp only [A,g,P,Fintype.sum_sigma,Finset.mul_sum,mul_assoc]

theorem sum_mass : ∑ z : PositiveMomentReport sites p selectCore, z.mass rate = 1 := by
  have hreport (c : CutSample sites) :
      ∑ b : MomentReport sites c, (momentReportLaw sites p c).real
        (momentReportFibre sites selectCore c b) = 1 := by
    let V := sampleVolume sites c
    let f := finiteObservedGrid V (selectCore c)
    change ∑ b : MomentReport sites c, (fairProfileLaw V.sites V.cuts p).real (f ⁻¹' {b}) = 1
    rw [sum_measureReal_preimage_singleton Finset.univ (fun _ _ => MeasurableSet.of_discrete),
      Finset.coe_univ, Set.preimage_univ]
    simp [measureReal_def]
  rw [← show (∑ z : PositiveMomentReport sites p selectCore, z.mass rate * 1) = ∑ z : PositiveMomentReport sites p selectCore, z.mass rate by simp,
    sum_mass_mul]
  have hm (c : CutSample sites) (b : MomentReport sites c) :
      (momentReportLaw sites p c).real (momentReportFibre sites selectCore c b) *
        (if _ : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0 then (1 : ℝ) else 0)
      = (momentReportLaw sites p c).real (momentReportFibre sites selectCore c b) := by
    split_ifs with h
    · simp
    · simp [measureReal_def, not_ne_iff.mp h]
  simp_rw [hm, hreport, mul_one]
  simp [sum_measureReal_singleton]

/-- Both normalized stopped duration budgets reduce to a single
annealed sum of the actual grounded all-ones potential. -/
theorem annealed_duration_le (n : ℕ) :
    let Z := PositiveMomentReport sites p selectCore
    let B := 4 * (d : ℝ) * sites.card + 4 * (d : ℝ)^2 * ∑ z : Z, z.mass rate * ∑ x, z.onesPotential x
    ((∑ z : Z, z.mass rate * ∑ q : z.graph.SourceTape n,
      z.graph.sourceTapeWeight q * (z.graph.sourceContinuationLength q : ℝ)^2) ≤ B) ∧
    ((∑ z : Z, z.mass rate * ∑ q : z.graph.reverseNetwork.SourceTape n,
      z.graph.reverseNetwork.sourceTapeWeight q * (z.graph.reverseNetwork.sourceContinuationLength q : ℝ)^2) ≤ B) := by
  intro Z B
  have hsum :
      (∑ z : Z, z.mass rate * (4 * (d : ℝ) * sites.card + 4 * (d : ℝ)^2 * ∑ x, z.onesPotential x)) =
        B := by
    let K := 4 * (d : ℝ) * sites.card
    let D := 4 * (d : ℝ)^2
    let U (z : Z) := ∑ x, z.onesPotential x
    change (∑ z : Z, z.mass rate * (K + D * U z)) =
      K + D * ∑ z : Z, z.mass rate * U z
    have h (z : Z) : z.mass rate * (K + D * U z) =
        z.mass rate * K + D * (z.mass rate * U z) := by ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_mass, one_mul]
  constructor
  · rw [← hsum]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (z.forward_duration_le n) (z.mass_nonneg rate)
  · rw [← hsum]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (z.reverse_duration_le n) (z.mass_nonneg rate)

end PositiveMomentReport
end
end LorentzMirror.Moments
