import LorentzMirror.Moments.ProjectedRoutes
import LorentzMirror.Moments.ProjectionWeightMoment

namespace LorentzMirror.Moments

open LorentzMirror.Retention MeasureTheory
open scoped Classical BigOperators

variable {d b h : ℕ} {roots : Finset (Site d)}

/-- The actual projection depth on good tops. A bad top can be
assigned depth zero in the auxiliary weight observable. -/
noncomputable def sampledProjectionDepth (hb : 0 < b) (hs : 3 ≤ b^d)
    (base : Site d → Prop) (x : FullBottom b h roots) : ℕ :=
  if hg : ∀ t ∈ roots, physicalTileGood b base h t then
    (retainedProjection hb hs base roots hg x).level
  else 0

theorem sampledProjectionDepth_bounded (hb : 0 < b) (hs : 3 ≤ b^d)
    (base : Site d → Prop) (x : FullBottom b h roots) :
    sampledProjectionDepth hb hs base x ≤ h := by
  unfold sampledProjectionDepth
  split
  · exact (retainedProjection hb hs base roots ‹_› x).bounded
  · exact Nat.zero_le _

/-- The random route level is eliminated from the tail in favor of
nonretention of a specified physical ancestor. -/
theorem sampledProjectionDepth_tail (hb : 0 < b) (hs : 3 ≤ b^d)
    (base : Site d → Prop) (x : FullBottom b h roots) (j : ℕ)
    (hj : j < sampledProjectionDepth hb hs base x) :
    (tileParent b)^[j] x.val ∉ physicalTileFrontier b h base roots (h-j) := by
  unfold sampledProjectionDepth at hj
  split at hj
  · exact (retainedProjection hb hs base roots ‹_› x).lowest j hj
  · omega

/-- A fixed-exponent moment for every actual projection depth,
uniform in the hierarchy height. The only probability input is
the specified ancestor's nonretention tail at each admissible level. -/
theorem sampledProjectionDepth_weight_integral_le (r κ A : ℝ) (hr : 1 ≤ r)
    (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ M : ℝ, ∀ {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {d b h : ℕ} {roots : Finset (Site d)}
      (hb : 0 < b) (hs : 3 ≤ b^d) (base : Ω → Site d → Prop)
      (x : FullBottom b h roots),
      (∀ j < h, μ.real {z | (tileParent b)^[j] x.val ∉
        physicalTileFrontier b h (base z) roots (h-j)} ≤ A * Real.exp (-κ * (2 ^ j : ℕ))) →
      (∫ z, r^(sampledProjectionDepth hb hs (base z) x) ∂μ) ≤ M := by
  let q := Real.exp (-κ / 2)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨M, hM⟩ := boundedLevel_weight_of_doubleExponential hr hq.le hq₁
    (show 0 ≤ max A q⁻¹ from hA.trans (le_max_left _ _))
  refine ⟨M, ?_⟩
  intro Ω _ _ _ μ _ d b h roots hb hs base x htail
  let level z := sampledProjectionDepth hb hs (base z) x
  apply hM μ level Measurable.of_discrete h (fun z => sampledProjectionDepth_bounded hb hs (base z) x)
  intro j
  cases j with
  | zero =>
    simp only [Nat.zero_le, Set.ofPred_true, measureReal_def, measure_univ, ENNReal.toReal_one,
      pow_zero, pow_one]
    calc
      1 = q⁻¹ * q := (inv_mul_cancel₀ hq.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le
  | succ j =>
    by_cases hj : j < h
    · have hsub : {z | j.succ ≤ level z} ⊆ {z | (tileParent b)^[j] x.val ∉
          physicalTileFrontier b h (base z) roots (h-j)} :=
        fun z hz => sampledProjectionDepth_tail hb hs (base z) x j hz
      have hp : q^(2^j.succ) = Real.exp (-κ * (2 ^ j : ℕ)) := by
        rw [← Real.exp_nat_mul, pow_succ, Nat.cast_mul]
        congr 1
        dsimp [q]
        push_cast
        ring
      exact (measureReal_mono hsub).trans ((htail j hj).trans (by
        rw [hp]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · have hz : {z | j.succ ≤ level z} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
          hj (lt_of_lt_of_le hz (sampledProjectionDepth_bounded hb hs (base z) x))
      rw [hz, measureReal_empty]
      positivity

/-- On a shared link, a maximum of the two actual retained projection
depths costs at most the sum of the corresponding individual weights. -/
theorem projectedLink_weight_le (r : ℝ) (hr : 0 ≤ r) (a b : ℕ) :
    r^(max a b) ≤ r^a + r^b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg hr _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg hr _)

end LorentzMirror.Moments
