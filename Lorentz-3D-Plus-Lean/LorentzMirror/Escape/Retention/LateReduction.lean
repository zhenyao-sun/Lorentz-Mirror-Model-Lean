import LorentzMirror.Escape.Retention.Stabilization
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LorentzMirror.Retention

open Filter MeasureTheory Asymptotics
open scoped Topology ENNReal

/-- A positive return of the full rooted state by the cutoff. -/
def shortRootReturn (hd : 0 < d) (R : ℕ) : Set (Environment d) :=
  {ω | ∃ n, 0 < n ∧ n ≤ R ∧ stateAt ω (root hd) n = root hd}

/-- A finite rooted return strictly beyond the cutoff. -/
def lateRootReturn (hd : 0 < d) (R : ℕ) : Set (Environment d) :=
  (escapeEvent hd)ᶜ \ shortRootReturn hd R

theorem shortRootReturn_subset (hd : 0 < d) (R : ℕ) :
    shortRootReturn hd R ⊆ (escapeEvent hd)ᶜ := by
  rintro ω ⟨n, hn, _, h⟩ hx
  exact hx n hn h

theorem measurableSet_shortRootReturn (hd : 0 < d) (R : ℕ) :
    MeasurableSet (shortRootReturn hd R) := by
  have he : shortRootReturn hd R = ⋃ n : {n : ℕ // 0 < n ∧ n ≤ R},
      (fun ω : Environment d => stateAt ω (root hd) n) ⁻¹' {root hd} := by
    ext ω
    simp [shortRootReturn, and_assoc]
  rw [he]
  exact MeasurableSet.iUnion fun n => measurable_stateAt (root hd) n (measurableSet_singleton _)

theorem rootReturn_split (hd : 0 < d) (R : ℕ) (p : ℝ) :
    (environmentLaw d p (escapeEvent hd)ᶜ).toReal =
      (environmentLaw d p (shortRootReturn hd R)).toReal +
        (environmentLaw d p (lateRootReturn hd R)).toReal := by
  have hset : shortRootReturn hd R ∪ lateRootReturn hd R = (escapeEvent hd)ᶜ :=
    Set.union_sdiff_cancel (shortRootReturn_subset hd R)
  have hdisj : Disjoint (shortRootReturn hd R) (lateRootReturn hd R) :=
    Set.disjoint_sdiff_right
  rw [← hset, measure_union' hdisj (measurableSet_shortRootReturn hd R),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- A late rooted circuit entirely contained in the kept bond set. -/
def boxedLateRootReturn (hd : 0 < d) (R : ℕ) (kept : Set (PhysicalBond d)) : Set (Environment d) :=
  lateRootReturn hd R ∩ {ω | ¬ Active ω kept (root hd)}

/-- Every finite late rooted circuit is eventually contained in every
exhausting sequence of finite domains. -/
theorem lateRootReturn_eq_iUnion (hd : 0 < d) (R : ℕ)
    (kept : ℕ → Set (PhysicalBond d)) (hfinite : ∀ n, (kept n).Finite)
    (hexhaust : ∀ s : State d, ∀ᶠ n in atTop, physicalBond s ∈ kept n) :
    lateRootReturn hd R = ⋃ n, boxedLateRootReturn hd R (kept n) := by
  ext ω
  constructor
  · intro h
    have hn : ¬ Nonreturning ω (root hd) := h.1
    obtain ⟨n, hn⟩ := ((eventually_active_iff_nonreturning ω kept hfinite hexhaust
      (root hd)).mono fun n hh => show ¬ Active ω (kept n) (root hd) from fun ha => hn (hh.mp ha)).exists
    exact Set.mem_iUnion.mpr ⟨n, h, hn⟩
  · intro h
    obtain ⟨_, hn⟩ := Set.mem_iUnion.mp h
    exact hn.1

/-- Any uniform late-circuit bound in an increasing exhaustion passes to the
all-time event for the same rooted law and physical-time cutoff. -/
theorem lateRootReturn_measure_le_of_box_bounds (hd : 0 < d) (R : ℕ)
    (μ : Measure (Environment d)) (kept : ℕ → Set (PhysicalBond d)) (hmono : Monotone kept)
    (hfinite : ∀ n, (kept n).Finite)
    (hexhaust : ∀ s : State d, ∀ᶠ n in atTop, physicalBond s ∈ kept n) (δ : ℝ≥0∞)
    (hbound : ∀ n, μ (boxedLateRootReturn hd R (kept n)) ≤ δ) : μ (lateRootReturn hd R) ≤ δ := by
  have hm : Monotone (fun n => boxedLateRootReturn hd R (kept n)) := by
    intro n m hnm ω hω
    exact ⟨hω.1, fun ha => hω.2 (active_of_subset ω (hmono hnm) ha)⟩
  rw [lateRootReturn_eq_iUnion hd R kept hfinite hexhaust, hm.measure_iUnion]
  exact iSup_le hbound

/-- The order of the target late-return bound implies a contribution of `o(p)`. -/
theorem late_scale_isLittleO :
    (fun p : ℝ => p^2 * |Real.log p|^64) =o[𝓝[>] 0] (fun p => p) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (64 : ℝ)
    (show (-1 : ℝ) < 0 by norm_num)).mul_isBigO
      (isBigO_refl (fun p : ℝ => p^2) (𝓝[>] 0))
  refine h.congr' (Eventually.of_forall fun p => ?_) ?_
  · change |Real.log p| ^ (64 : ℝ) * p^2 = p^2 * |Real.log p|^64
    rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with p hp
    have hp' : 0 < p := hp
    rw [Real.rpow_neg hp'.le, Real.rpow_one, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hp'.ne', one_mul]

/-- Transfers a verified finite-cutoff coefficient to all time once the
quantitative late-return estimate has been proved. -/
theorem rootReturn_isLittleO_of_late_bound (hd : 0 < d) (R : ℝ → ℕ) (c : ℝ)
    (hshort : (fun p => (environmentLaw d p (shortRootReturn hd (R p))).toReal - c * p)
      =o[𝓝[>] 0] (fun p => p))
    (hlate : (fun p => (environmentLaw d p (lateRootReturn hd (R p))).toReal)
      =O[𝓝[>] 0] (fun p => p^2 * |Real.log p|^64)) :
    (fun p => (environmentLaw d p (escapeEvent hd)ᶜ).toReal - c * p)
      =o[𝓝[>] 0] (fun p => p) := by
  refine (hshort.add (hlate.trans_isLittleO late_scale_isLittleO)).congr_left fun p => ?_
  rw [rootReturn_split hd (R p)]
  ring

end LorentzMirror.Retention
