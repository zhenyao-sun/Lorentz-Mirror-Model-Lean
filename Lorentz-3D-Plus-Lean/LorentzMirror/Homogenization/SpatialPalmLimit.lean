import LorentzMirror.Homogenization.SpatialInterior
import LorentzMirror.Homogenization.CubeBoundary

open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

theorem cutBoxCoordinateAt_integral_rebase (p : ℝ) (rate : I) (i : Fin d)
    (V : Finset (Site d)) (x : Site d) (v : Port d) :
    (∫ z, cutBoxCoordinateAt i V x v z ∂cutSampleLaw d p rate) =
      ∫ z, cutBoxCoordinateAt i (rebaseBox V x) 0 v z ∂cutSampleLaw d p rate := by
  have h := translateCutSample_preserves p rate x
  nth_rw 2 [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable
    (measurable_cutBoxCoordinateAt i (rebaseBox V x) 0 v).aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have hc : physicalBond (x, v) = shiftBond x (physicalBond (0, v)) := by
    rw [← physicalBond_shiftState]
    simp [shiftState]
  unfold cutBoxCoordinateAt
  rw [hc]
  change (if z.2 (shiftBond x (physicalBond (0, v))) = true
    then boxCoordinateAt i V x v z else 0) =
    if z.2 (shiftBond x (physicalBond (0, v))) = true
    then boxCoordinateAt i (rebaseBox V x) 0 v (translateCutSample x z) else 0
  rw [boxCoordinateAt_rebase]

/-- Uniform fixed-rate energy bound including all artificial outer ports. -/
theorem boxCoordinateAt_integral_uniform (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (i : Fin d) (V : Finset (Site d)) {x : Site d} (hx : x ∈ V) (v : Port d) :
    0 ≤ (∫ z, boxCoordinateAt i V x v z ∂cutSampleLaw d p rate) ∧
    (∫ z, boxCoordinateAt i V x v z ∂cutSampleLaw d p rate) ≤
      (∫ z, (terminalTime z.1 (infiniteKept z.2) (reverseState (0, v)) + 1 : ℝ) ^ 2
        ∂cutSampleLaw d p rate) / (rate : ℝ) := by
  let B : ℝ := ∫ z, (terminalTime z.1 (infiniteKept z.2) (reverseState (0, v)) + 1 : ℝ) ^ 2
    ∂cutSampleLaw d p rate
  have hb := integral_cutBoxCoordinateAt_le p rate hr i (rebaseBox V x) 0 v
  rw [← cutBoxCoordinateAt_integral_rebase p rate i V x v] at hb
  have hn : 0 ≤ ∫ z, boxCoordinateAt i V x v z ∂cutSampleLaw d p rate :=
    integral_nonneg fun _ => readoutCoordinateEnergy_nonneg _ _ _
  refine ⟨hn, (le_div_iff₀ hr).mpr ?_⟩
  by_cases hi : physicalBond (x, v) ∈ internalBonds V
  · simp_rw [← boxCoordinateAt_eq_cut_of_internal i V x v hi] at hb
    exact (mul_le_of_le_one_right hn rate.property.2).trans hb
  · rw [cutBoxCoordinateAt_integral_external p rate i V hx v hi,
      mul_comm (rate : ℝ)] at hb
    exact hb

/-- Averaging over integer cubes with an error controlled at all sites
whose translated observation window fits in the cube. -/
theorem cube_average_tendsto_of_interior (f : ℕ → Site d → ℝ) (l M : ℝ)
    (hM : 0 ≤ M)
    (hb : ∀ s x, x ∈ cube d s → |f s x - l| ≤ M)
    (hi : ∀ ε > 0, ∃ W : Finset (Site d), ∀ s x, x ∈ cube d s →
      W ⊆ rebaseBox (cube d s) x → |f s x - l| ≤ ε) :
    Tendsto (fun s : ℕ => (∑ x ∈ cube d s, f s x) / ((cube d s).card : ℝ)) atTop (𝓝 l) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW⟩ := hi (ε / 2) (by positivity)
  have hf := (badCubeSites_fraction_tendsto_zero W).const_mul M
  have hf' : ∀ᶠ s : ℕ in atTop,
      M * ((badCubeSites W s).card : ℝ) / ((cube d s).card : ℝ) < ε / 2 := by
    simpa only [mul_zero, mul_div_assoc] using hf.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [hf', eventually_ge_atTop 1] with s hs hs₀
  have hc : (0 : ℝ) < (cube d s).card := by
    rw [card_cube, Nat.cast_pow]
    have hp : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    positivity
  let V := cube d s
  change M * ((badCubeSites W s).card : ℝ) / (V.card : ℝ) < ε / 2 at hs
  rw [Real.dist_eq]
  have he : (∑ x ∈ V, f s x) / (V.card : ℝ) - l =
      (∑ x ∈ V, (f s x - l)) / (V.card : ℝ) := by
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hc.ne']
  change |(∑ x ∈ V, f s x) / (V.card : ℝ) - l| < ε
  rw [he, abs_div, abs_of_pos hc]
  have hsum : (∑ x ∈ V, |f s x - l|) ≤ (V.card : ℝ) * (ε / 2) +
      M * (badCubeSites W s).card := by
    have hz (x : Site d) (hx : x ∈ V) :
        |f s x - l| ≤ (ε / 2) + (if W ⊆ rebaseBox V x then 0 else M) := by
      split_ifs with h
      · simpa using hW s x hx h
      · exact (hb s x hx).trans (by linarith)
    calc
      _ ≤ ∑ x ∈ V, ((ε / 2) + (if W ⊆ rebaseBox V x then 0 else M)) :=
        Finset.sum_le_sum hz
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hp (x : Site d) : (if W ⊆ rebaseBox V x then 0 else M) =
            (if ¬ W ⊆ rebaseBox V x then M else 0) := by
          by_cases hx : W ⊆ rebaseBox V x <;> simp [hx]
        simp_rw [hp]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        simp only [V, badCubeSites]
        ring
  calc
    _ ≤ ((V.card : ℝ) * (ε / 2) + M * (badCubeSites W s).card) / (V.card : ℝ) :=
      div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hsum) hc.le
    _ < _ := by
      rw [add_div, mul_comm (V.card : ℝ), mul_div_cancel_right₀ _ hc.ne']
      linarith

theorem spatialPortMean_tendsto (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (i : Fin d) (v : Port d) :
    Tendsto (fun s : ℕ => (∑ x ∈ cube d s, ∫ z,
      boxCoordinateAt i (cube d s) x v z ∂cutSampleLaw d p rate) / ((cube d s).card : ℝ))
      atTop (𝓝 (rootedCoordinateMean p rate i v)) := by
  classical
  let B : ℝ := (∫ z, (terminalTime z.1 (infiniteKept z.2) (reverseState (0, v)) + 1 : ℝ) ^ 2
    ∂cutSampleLaw d p rate) / (rate : ℝ)
  let l := rootedCoordinateMean p rate i v
  have hB : 0 ≤ B := div_nonneg (integral_nonneg fun _ => sq_nonneg _) hr.le
  apply cube_average_tendsto_of_interior _ l (B + |l|) (by positivity)
  · intro s x hx
    obtain ⟨hn, hle⟩ := boxCoordinateAt_integral_uniform p rate hr i (cube d s) hx v
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hn]; exact add_le_add_left hle _)
  · intro ε hε
    have ht := cutBoxCoordinateAt_tendsto_finset p rate hr i v
    rw [Metric.tendsto_nhds] at ht
    obtain ⟨U, hU⟩ := eventually_atTop.mp (ht ε hε)
    refine ⟨insert 0 (insert v.displacement U), fun s x hx hsub => ?_⟩
    have hin : physicalBond (x, v) ∈ internalBonds (cube d s) := by
      apply (physicalBond_mem_internalBonds _ _).mpr
      exact ⟨hx, (mem_rebaseBox _ _ _).mp (hsub (by simp))⟩
    simp_rw [boxCoordinateAt_eq_cut_of_internal i (cube d s) x v hin]
    rw [cutBoxCoordinateAt_integral_rebase]
    have HU : U ≤ rebaseBox (cube d s) x := fun y hy => hsub (by simp [hy])
    exact (Real.dist_eq _ _ ▸ (hU _ HU)).le

/-- The spatial Palm average sums all physical directions and divides by
two for the two labelled ends of each terminal path. -/
noncomputable def spatialPalmCoordinateEnergy (p : ℝ) (rate : I) (i : Fin d) : ℝ :=
  (p / 2) * ∑ v : Port d, rootedCoordinateMean p rate i v

theorem coordinateEnergy_tendsto_spatialPalm {p : ℝ} (hp : 0 < p)
    (rate : I) (hr : 0 < (rate : ℝ)) (i : Fin d) :
    Tendsto (fun s : ℕ => coordinateEnergy p s rate i) atTop
      (𝓝 (spatialPalmCoordinateEnergy p rate i)) := by
  classical
  have he (s : ℕ) : coordinateEnergy p s rate i =
      (p / 2) * ∑ v : Port d, (∑ x ∈ cube d s,
        ∫ z, boxCoordinateAt i (cube d s) x v z ∂cutSampleLaw d p rate) / ((cube d s).card : ℝ) := by
    rw [coordinateEnergy_eq_box_average hp, ← Finset.sum_div]
    congr 1
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    exact (Finset.sum_subtype (p := fun x => x ∈ cube d s) (cube d s) (fun _ => Iff.rfl)
      (fun x => ∫ z, boxCoordinateAt i (cube d s) x v z ∂cutSampleLaw d p rate)).symm
  simp_rw [he]
  exact (tendsto_finsetSum _ fun v _ => spatialPortMean_tendsto p rate hr i v).const_mul _

/-- The same normalization expressed using the mean over the 2d uniform
directed ports. This is the fixed-rate input to the trace identity. -/
theorem spatialPalmCoordinateEnergy_eq_directed_mean (p : ℝ) (rate : I) (i : Fin d) :
    spatialPalmCoordinateEnergy p rate i =
      ((d : ℝ) * p) * ((∑ v : Port d, rootedCoordinateMean p rate i v) /
        (Fintype.card (Port d) : ℝ)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  unfold spatialPalmCoordinateEnergy
  simp only [Port, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hd.ne']

/-- The volumes of the exact ordered energy interface are a cofinal
subsequence of the cube-side limit. -/
theorem coordinateEnergy_tendsto_spatialPalm_geometric {p : ℝ} (hp : 0 < p)
    {B b : ℕ} (hB : 0 < B) (hb : 2 ≤ b) (rate : I) (hr : 0 < (rate : ℝ))
    (i : Fin d) :
    Tendsto (fun n : ℕ => coordinateEnergy p (B * b ^ n) rate i) atTop
      (𝓝 (spatialPalmCoordinateEnergy p rate i)) := by
  apply (coordinateEnergy_tendsto_spatialPalm hp rate hr i).comp
  have hpow (n : ℕ) : n + 1 ≤ b ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (show n + 1 + 1 ≤ (n + 1) * 2 by omega).trans (Nat.mul_le_mul ih hb)
  apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
  intro n
  exact (Nat.le_succ n).trans ((hpow n).trans
    (by simpa using Nat.mul_le_mul_right (b ^ n) (Nat.one_le_of_lt hB)))

end LorentzMirror.Homogenization
