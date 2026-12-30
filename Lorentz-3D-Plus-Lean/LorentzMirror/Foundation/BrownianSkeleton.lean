import LorentzMirror.Foundation.GaussianSequence
import Mathlib.Probability.BrownianMotion.Basic

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped NNReal

namespace LorentzMirror

namespace BrownianSkeleton

/-- Distinct times appearing in an enumerated prefix. The sequence may repeat times. -/
noncomputable def times (t : ℕ → ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  (Iic n).image t

theorem times_mono (t : ℕ → ℝ≥0) {m n : ℕ} (h : m ≤ n) :
    times t m ⊆ times t n :=
  Finset.image_subset_image (Iic_subset_Iic.2 h)

noncomputable def readPrefix (t : ℕ → ℝ≥0) (n : ℕ) (x : times t n → ℝ) : Prefix ℝ n :=
  fun i => x ⟨t i, Finset.mem_image_of_mem _ i.property⟩

theorem measurable_readPrefix (t : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (readPrefix t n) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- Sample the projective Brownian finite-dimensional law at the prefix times. -/
noncomputable def prefixLaw (t : ℕ → ℝ≥0) (n : ℕ) : Measure (Prefix ℝ n) :=
  (BrownianReal.projectiveFamily (times t n)).map (readPrefix t n)

instance (t : ℕ → ℝ≥0) (n : ℕ) : IsProbabilityMeasure (prefixLaw t n) where
  measure_univ := by
    rw [prefixLaw, Measure.map_apply (measurable_readPrefix _ _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

theorem prefixLaw_consistent (t : ℕ → ℝ≥0) {m n : ℕ} (hmn : m ≤ n) :
    (prefixLaw t n).map (frestrictLe₂ (π := fun _ => ℝ) hmn) = prefixLaw t m := by
  let hsub := times_mono t hmn
  have hP := BrownianReal.isProjectiveMeasureFamily_projectiveFamily
    (times t n) (times t m) hsub
  unfold prefixLaw
  rw [Measure.map_map (measurable_frestrictLe₂ (X := fun _ => ℝ) hmn)
    (measurable_readPrefix t n), hP,
    Measure.map_map (measurable_readPrefix t m) (measurable_restrict₂ hsub)]
  rfl

/-- Actual probability measure realizing the Brownian finite-dimensional laws on this sequence. -/
noncomputable def law (t : ℕ → ℝ≥0) : Measure (ℕ → ℝ) :=
  prefixExtension (prefixLaw t)

instance (t : ℕ → ℝ≥0) : IsProbabilityMeasure (law t) := by
  unfold law
  infer_instance

theorem law_map_prefix (t : ℕ → ℝ≥0) (n : ℕ) :
    (law t).map (frestrictLe (π := fun _ => ℝ) n) = prefixLaw t n :=
  prefixExtension_map (prefixLaw t) (fun n => prefixLaw_consistent t n.le_succ) n

theorem law_map_eval (t : ℕ → ℝ≥0) (i : ℕ) :
    (law t).map (fun x : ℕ → ℝ => x i) = gaussianReal 0 (t i) := by
  let j : Iic i := ⟨i, mem_Iic.2 le_rfl⟩
  let s : times t i := ⟨t i, Finset.mem_image_of_mem _ j.property⟩
  have he : (fun x : ℕ → ℝ => x i) = (fun x : Prefix ℝ i => x j) ∘
      frestrictLe (π := fun _ => ℝ) i := rfl
  rw [he, ← Measure.map_map (measurable_pi_apply j) (measurable_frestrictLe (X := fun _ => ℝ) i),
    law_map_prefix, prefixLaw, Measure.map_map (measurable_pi_apply j) (measurable_readPrefix t i)]
  exact (BrownianReal.measurePreserving_eval_projectiveFamily s).map_eq

theorem law_map_increment (t : ℕ → ℝ≥0) (i j : ℕ) :
    (law t).map (fun x : ℕ → ℝ => x i - x j) = gaussianReal 0 (nndist (t i) (t j)) := by
  let n := max i j
  let i' : Iic n := ⟨i, mem_Iic.2 (le_max_left _ _)⟩
  let j' : Iic n := ⟨j, mem_Iic.2 (le_max_right _ _)⟩
  let s : times t n := ⟨t i, Finset.mem_image_of_mem _ i'.property⟩
  let u : times t n := ⟨t j, Finset.mem_image_of_mem _ j'.property⟩
  let f : Prefix ℝ n → ℝ := fun x => x i' - x j'
  have hm : Measurable f := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have he : (fun x : ℕ → ℝ => x i - x j) = f ∘ frestrictLe (π := fun _ => ℝ) n := rfl
  rw [he, ← Measure.map_map hm (measurable_frestrictLe n),
    law_map_prefix, prefixLaw, Measure.map_map hm (measurable_readPrefix _ _)]
  exact (BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily (times t n) s u).map_eq

theorem law_map_tuple {ι : Type*} (t : ℕ → ℝ≥0) (f : ι → ℕ) (N : ℕ)
    (h : ∀ i, f i ≤ N) [Countable ι] :
    (law t).map (fun x : ℕ → ℝ => fun i => x (f i)) =
      (BrownianReal.projectiveFamily (times t N)).map
        (fun x i => x ⟨t (f i), Finset.mem_image_of_mem _ (mem_Iic.2 (h i))⟩) := by
  let g (x : Prefix ℝ N) (i : ι) := x ⟨f i, mem_Iic.2 (h i)⟩
  have hg : Measurable g := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have he : (fun x : ℕ → ℝ => fun i => x (f i)) =
      g ∘ frestrictLe (π := fun _ => ℝ) N := rfl
  rw [he, ← Measure.map_map hg (measurable_frestrictLe N), law_map_prefix, prefixLaw,
    Measure.map_map hg (measurable_readPrefix _ _)]
  rfl

end BrownianSkeleton

end LorentzMirror
