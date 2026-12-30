import LorentzMirror.Homogenization.SpatialAnchorObservation
import LorentzMirror.Homogenization.RootedGraphReconstruction
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

open Filter MeasureTheory Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ) (rank : State d → ℕ)

private def anchorGeometry (z : RootedSignedSample b d) : RootedZeroCutSample b d :=
  (z.1.1,z.1.2.1)

private theorem measurable_anchorGeometry : Measurable (anchorGeometry (b := b) (d := d)) :=
  (measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_fst))

local instance spatialAnchorValueOptionSpace : MeasurableSpace (Option (ℕ × Site d)) := ⊤
local instance spatialAnchorValueOptionSingleton : MeasurableSingletonClass (Option (ℕ × Site d)) := ⟨fun _ => trivial⟩

/-- The physical walk value at an actual uncut anchor in the positive
cut-rate chart. The fixed port supplies a name for the initial head. -/
noncomputable def spatialAnchorValue (f : State d → ℂ) (p : Port d) (q : Site d)
    (z : RootedSignedSample b d) : ℂ :=
  let g := anchorGeometry z
  let report := rootedGraphReport (B := B) L M K slope rank z
  let a := zeroCutAnchor (B := B) L M K slope (fun y => (g.2 y).1)
    (fun y => (g.2 y).2) (fun j n => g.1 (j,n)) q
  match a with
  | none => 0
  | some (_, x) => ∫ tape, chartExitPayoff (reportedWalkChart report) (.inl (x,p)) f tape ∂walkCoinLaw d

theorem spatialAnchorValue_eq_of_zeroCutAnchor (f : State d → ℂ) (p : Port d) (q x : Site d)
    (j : ℕ) (z : RootedSignedSample b d)
    (ha : zeroCutAnchor (B := B) L M K slope (fun y => (z.1.2.1 y).1)
      (fun y => (z.1.2.1 y).2) (fun i n => z.1.1 (i,n)) q = some (j,x)) :
    spatialAnchorValue (B := B) L M K slope rank f p q z =
      ∫ tape, chartExitPayoff (reportedWalkChart (rootedGraphReport (B := B) L M K slope rank z))
        (.inl (x,p)) f tape ∂walkCoinLaw d := by
  simp only [spatialAnchorValue,anchorGeometry,ha]

theorem norm_spatialAnchorValue_le (f : State d → ℂ) (p : Port d) (q : Site d)
    (h : ∀ a, ‖f a‖ ≤ 1) (z : RootedSignedSample b d) :
    ‖spatialAnchorValue (B := B) L M K slope rank f p q z‖ ≤ 1 := by
  dsimp only [spatialAnchorValue]
  split
  · simp
  · refine (norm_integral_le_of_norm_le_const (μ := walkCoinLaw d) (C := 1)
      (Eventually.of_forall fun tape => chartExitPayoff_norm_le _ _ _ zero_le_one h tape)).trans ?_
    simp

theorem measurable_spatialAnchorValue (f : State d → ℂ) (p : Port d) (q : Site d) :
    Measurable (spatialAnchorValue (B := B) (b := b) L M K slope rank f p q) := by
  let A (z : RootedSignedSample b d) :=
    let g := anchorGeometry z
    zeroCutAnchor (B := B) L M K slope (fun y => (g.2 y).1)
      (fun y => (g.2 y).2) (fun j n => g.1 (j,n)) q
  have hA : Measurable A :=
    (measurable_zeroCutAnchor (B := B) (b := b) L M K slope q).comp measurable_anchorGeometry
  let F (z : RootedSignedSample b d × Option (ℕ × Site d)) : ℂ :=
    match z.2 with
    | none => 0
    | some (_,x) => ∫ tape, chartExitPayoff
        (reportedWalkChart (rootedGraphReport (B := B) L M K slope rank z.1))
        (.inl (x,p)) f tape ∂walkCoinLaw d
  have hf : Measurable F := by
    apply measurable_from_prod_countable_left
    rintro (_ | ⟨m,x⟩)
    · exact measurable_const
    · exact (measurable_reportedWalkMean_from (fun _ => .inl (x,p)) measurable_const f).comp
        (measurable_rootedGraphReport (B := B) L M K slope rank)
  exact hf.comp (measurable_id.prodMk hA)

/-- The piecewise-constant expected spatial field of the actual physical
anchor values. The same sample multiplier is used at every point. -/
noncomputable def spatialAnchorExpectation (μ : Measure (RootedSignedSample b d))
    (f : State d → ℂ) (p : Port d) (σ : ℝ) (Z : RootedSignedSample b d → ℂ)
    (x : Space d) : ℂ :=
  ∫ z, Z z * spatialAnchorValue (B := B) L M K slope rank f p
    (fun i => ⌊x i / σ⌋) z ∂μ

theorem measurable_spatialAnchorExpectation (μ : Measure (RootedSignedSample b d))
    (f : State d → ℂ) (p : Port d) (σ : ℝ) (Z : RootedSignedSample b d → ℂ) :
    Measurable (spatialAnchorExpectation (B := B) L M K slope rank μ f p σ Z) := by
  let I (q : Site d) := ∫ z, Z z * spatialAnchorValue (B := B) L M K slope rank f p q z ∂μ
  have hm (i : Fin d) : Measurable (fun x : Space d => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  exact (measurable_of_countable I).comp
    (measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ((hm i).div_const σ))

theorem norm_spatialAnchorExpectation_le (μ : Measure (RootedSignedSample b d))
    [IsProbabilityMeasure μ] (f : State d → ℂ) (p : Port d) (σ : ℝ)
    (Z : RootedSignedSample b d → ℂ) (hZ : ∀ z, ‖Z z‖ ≤ 1) (hf : ∀ a, ‖f a‖ ≤ 1)
    (x : Space d) :
    ‖spatialAnchorExpectation (B := B) L M K slope rank μ f p σ Z x‖ ≤ 1 := by
  unfold spatialAnchorExpectation
  refine (norm_integral_le_of_norm_le_const (μ := μ) (C := 1) ?_).trans (by simp)
  exact Eventually.of_forall fun z => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hZ z)).trans
      (norm_spatialAnchorValue_le (B := B) L M K slope rank f p _ hf z)

/-- An exact mixed spatial pairing is the lattice sum with integrated
cell tests. No smoothness or regularity of the anchor values is needed
for this conversion. -/
theorem spatialAnchorExpectation_cell_integrals (μ : Measure (RootedSignedSample b d))
    [IsProbabilityMeasure μ] (ν : Measure (Space d)) (f : State d → ℂ)
    (p : Port d) (σ : ℝ) (Z : RootedSignedSample b d → ℂ)
    (hZ : ∀ z, ‖Z z‖ ≤ 1) (hf : ∀ a, ‖f a‖ ≤ 1) (g : Space d → ℂ)
    (hg : Integrable g ν) :
    (∫ x, star (spatialAnchorExpectation (B := B) L M K slope rank μ f p σ Z x) * g x ∂ν) =
      ∑' q : Site d, star (∫ z, Z z * spatialAnchorValue (B := B) L M K slope rank f p q z ∂μ) *
        (∫ x in {x : Space d | (fun i => ⌊x i / σ⌋) = q}, g x ∂ν) := by
  let index (x : Space d) : Site d := fun i => ⌊x i / σ⌋
  let C (q : Site d) := index ⁻¹' {q}
  let A (x : Space d) := spatialAnchorExpectation (B := B) L M K slope rank μ f p σ Z x
  let I (q : Site d) := ∫ z, Z z * spatialAnchorValue (B := B) L M K slope rank f p q z ∂μ
  have hindex : Measurable index := measurable_pi_iff.mpr fun i =>
    Int.measurable_floor.comp (((measurable_pi_apply i).comp
      (WithLp.measurable_ofLp 2 (Fin d → ℝ))).div_const σ)
  have hC (q : Site d) : MeasurableSet (C q) := hindex (measurableSet_singleton q)
  have hdisj : Pairwise (fun q r => Disjoint (C q) (C r)) := by
    intro q r hne
    exact Set.disjoint_left.mpr fun x hx hy => hne ((show index x = q from hx).symm.trans hy)
  have hcover : ⋃ q, C q = univ := by
    ext x
    simp only [C,mem_iUnion,mem_preimage,mem_singleton_iff,mem_univ,iff_true]
    exact ⟨index x,rfl⟩
  have hA : Measurable A := measurable_spatialAnchorExpectation (B := B) L M K slope rank μ f p σ Z
  have hprod : Integrable (fun x => star (A x) * g x) ν := by
    refine hg.norm.mono' ((continuous_star.measurable.comp hA).aestronglyMeasurable.mul hg.1) ?_
    exact Eventually.of_forall fun x => by
      rw [norm_mul,norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_spatialAnchorExpectation_le (B := B)
        L M K slope rank μ f p σ Z hZ hf x)
  change (∫ x, star (A x) * g x ∂ν) = ∑' q, star (I q) * (∫ x in C q, g x ∂ν)
  calc
    _ = ∫ x in ⋃ q, C q, star (A x) * g x ∂ν := by simp [hcover]
    _ = ∑' q, ∫ x in C q, star (A x) * g x ∂ν :=
      integral_iUnion hC hdisj hprod.integrableOn
    _ = _ := by
      apply tsum_congr
      intro q
      rw [← integral_const_mul]
      apply setIntegral_congr_fun (hC q)
      intro x hx
      have hi : index x = q := hx
      change star (I (index x)) * g x = star (I q) * g x
      rw [hi]

end LorentzMirror.Homogenization
