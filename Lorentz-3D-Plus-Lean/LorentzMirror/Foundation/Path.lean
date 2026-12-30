import LorentzMirror.Foundation.Law
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.LocallyFinite

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace LorentzMirror

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Path (d : ℕ) := C(ℝ≥0, Space d)

noncomputable def realSite (x : Site d) : Space d :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

@[simp] theorem realSite_zero : realSite (0 : Site d) = 0 := by
  ext i
  simp [realSite]

theorem realSite_add (x y : Site d) : realSite (x + y) = realSite x + realSite y := by
  ext i
  simp [realSite, Int.cast_add]

theorem norm_realSite_displacement (v : Port d) :
    ‖realSite v.displacement‖ = 1 := by
  classical
  have h : ‖realSite v.displacement‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rcases v with ⟨i, b⟩
    cases b <;> simp [realSite, Port.displacement, apply_ite, ite_pow]
  nlinarith [norm_nonneg (realSite v.displacement)]

theorem norm_position_le (ω : Environment d) (hd : 0 < d) (n : ℕ) :
    ‖realSite (position ω hd n)‖ ≤ n := by
  induction n with
  | zero => simp [position, root]
  | succ n ih =>
    change ‖realSite (stateAt ω (root hd) (n + 1)).1‖ ≤ _
    rw [stateAt_succ]
    change ‖realSite (position ω hd n + (velocity ω hd n).displacement)‖ ≤ _
    rw [realSite_add]
    calc
      _ ≤ ‖realSite (position ω hd n)‖ + ‖realSite (velocity ω hd n).displacement‖ :=
        norm_add_le _ _
      _ ≤ (n : ℝ) + 1 := by rw [norm_realSite_displacement]; exact add_le_add_left ih _
      _ = _ := by push_cast; rfl

theorem integrable_position_norm_sq (hd : 0 < d) (n : ℕ)
    (μ : Measure (Environment d)) [IsFiniteMeasure μ] :
    Integrable (fun ω => ‖realSite (position ω hd n)‖ ^ 2) μ := by
  have hm := (measurable_of_countable (realSite (d := d))).comp (measurable_position hd n)
  refine (integrable_const ((n : ℝ) ^ 2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  gcongr
  exact norm_position_le ω hd n

section LinearInterpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear interpolation of successive values at nonnegative integer times. -/
noncomputable def linearAt (a : ℕ → E) (t : ℝ≥0) : E :=
  let j := ⌊(t : ℝ)⌋₊
  let r := (t : ℝ) - j
  (1 - r) • a j + r • a (j + 1)

@[simp] theorem linearAt_natCast (a : ℕ → E) (j : ℕ) : linearAt a (j : ℝ≥0) = a j := by
  simp [linearAt]

theorem linearAt_on_cell (a : ℕ → E) (j : ℕ) (t : ℝ≥0)
    (ht : t ∈ Icc (j : ℝ≥0) (j + 1 : ℝ≥0)) :
    linearAt a t = (1 - ((t : ℝ) - j)) • a j + ((t : ℝ) - j) • a (j + 1) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have lower : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
    have upper : (t : ℝ) < (j : ℝ) + 1 := by exact_mod_cast hlt
    have hf : Nat.floor (t : ℝ) = j := (Nat.floor_eq_iff t.property).2 ⟨lower, upper⟩
    unfold linearAt
    rw [hf]
  · have hcast : (j : ℝ≥0) + 1 = ((j + 1 : ℕ) : ℝ≥0) := by push_cast; rfl
    rw [hcast, linearAt_natCast]
    simp

theorem continuous_linearAt (a : ℕ → E) : Continuous (linearAt a) := by
  let cells (j : ℕ) : Set ℝ≥0 := Icc (j : ℝ≥0) (j + 1 : ℝ≥0)
  have cover (t : ℝ≥0) : ∃ j, t ∈ cells j := by
    refine ⟨⌊(t : ℝ)⌋₊, ?_, ?_⟩
    · exact_mod_cast Nat.floor_le t.property
    · exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
  have localFinite : LocallyFinite cells := by
    intro t
    let k := ⌊(t : ℝ)⌋₊ + 1
    have ht : t < (k : ℝ≥0) := by
      dsimp [k]
      exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
    refine ⟨Iio (k : ℝ≥0), Iio_mem_nhds ht, ?_⟩
    apply (Set.finite_Iio k).subset
    rintro j ⟨u, hu, huk⟩
    have hju : (j : ℝ≥0) ≤ u := hu.1
    exact_mod_cast hju.trans_lt huk
  have continuous_cell (j : ℕ) : ContinuousOn (linearAt a) (cells j) := by
    refine ContinuousOn.congr (Continuous.continuousOn ?_) (fun t ht => linearAt_on_cell a j t ht)
    exact ((continuous_const.sub (NNReal.continuous_coe.sub continuous_const)).smul
      continuous_const).add ((NNReal.continuous_coe.sub continuous_const).smul continuous_const)
  rw [continuous_iff_isClosed]
  intro s hs
  have he : linearAt a ⁻¹' s = ⋃ j, cells j ∩ linearAt a ⁻¹' s := by
    ext t
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => let ⟨j, hj⟩ := cover t; ⟨j, hj, h⟩, fun ⟨_, _, h⟩ => h⟩
  rw [he]
  exact (localFinite.subset (fun _ => inter_subset_left)).isClosed_iUnion fun j =>
    (continuous_cell j).preimage_isClosed_of_isClosed isClosed_Icc hs

end LinearInterpolation

/-- The mesh walk in the locally uniform topology on continuous paths. -/
noncomputable def interpolatedPath (p : ℝ) (hd : 0 < d) (n : ℕ)
    (ω : Environment d) : Path d where
  toFun t := Real.sqrt (p / (n : ℝ)) •
    linearAt (fun j => realSite (position ω hd j)) ((n : ℝ≥0) * t)
  continuous_toFun := by
    have htime : Continuous (fun t : ℝ≥0 => (n : ℝ≥0) * t) :=
      continuous_const.mul continuous_id
    exact (continuous_const (y := Real.sqrt (p / (n : ℝ)))).smul ((continuous_linearAt
      (fun j => realSite (position ω hd j))).comp htime)

theorem interpolatedPath_mesh (p : ℝ) (hd : 0 < d) {n : ℕ} (hn : n ≠ 0)
    (ω : Environment d) (j : ℕ) :
    interpolatedPath p hd n ω ((j : ℝ≥0) / (n : ℝ≥0)) =
      Real.sqrt (p / (n : ℝ)) • realSite (position ω hd j) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn
  change Real.sqrt (p / (n : ℝ)) •
    linearAt (fun k => realSite (position ω hd k)) ((n : ℝ≥0) * ((j : ℝ≥0) / (n : ℝ≥0))) = _
  rw [mul_div_cancel₀ _ hn', linearAt_natCast]

theorem measurable_interpolatedPath (p : ℝ) (hd : 0 < d) (n : ℕ) :
    Measurable (interpolatedPath p hd n) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h (j : ℕ) : Measurable (fun ω : Environment d => realSite (position ω hd j)) :=
    (measurable_of_countable (realSite (d := d))).comp (measurable_position hd j)
  let u : ℝ := ((n : ℝ≥0) * t : ℝ≥0)
  let j := Nat.floor u
  let r : ℝ := u - j
  change Measurable (fun ω : Environment d => Real.sqrt (p / (n : ℝ)) •
    ((1 - r) • realSite (position ω hd j) + r • realSite (position ω hd (j + 1))))
  exact (measurable_const (a := Real.sqrt (p / (n : ℝ)))).smul
    (((measurable_const (a := (1 - r : ℝ))).smul (h j)).add
      ((measurable_const (a := r)).smul (h (j + 1))))

end LorentzMirror
