import LorentzMirror.Moments.FiniteRootedMoment
import LorentzMirror.Moments.TwoCutReadoutMoment
import LorentzMirror.Homogenization.CubeBoundary

namespace LorentzMirror.Moments

open MeasureTheory Homogenization Retention Filter
open scoped BigOperators Classical unitInterval Topology

variable {d : ℕ}

noncomputable section

def clockWindow (d N : ℕ) : Finset (Site d) := cube d (2*(N+1)+1)

theorem stateAt_site_mem_clockWindow (ω : Environment d) (v : Port d) {j N : ℕ}
    (hj : j ≤ N+1) : (stateAt ω (0,v) j).1 ∈ clockWindow d N := by
  have hnorm : ‖realSite (stateAt ω (0,v) j).1‖ ≤ j := by
    simpa using norm_stateAt_sub_root_le ω (0,v) j
  rw [clockWindow, mem_cube_iff]
  intro i
  have hi : |(((stateAt ω (0,v) j).1 i : ℤ) : ℝ)| ≤ (j : ℝ) :=
    (PiLp.norm_apply_le (realSite (stateAt ω (0,v) j).1) i).trans hnorm
  have ha : -(j : ℤ) ≤ (stateAt ω (0,v) j).1 i ∧
      (stateAt ω (0,v) j).1 i ≤ (j : ℤ) := by
    constructor
    · exact_mod_cast (abs_le.mp hi).1
    · exact_mod_cast (abs_le.mp hi).2
  omega

/-- At a root with a full observation window inside the box, each
truncated first-cut payoff is measured on the actual finite box. -/
theorem twoCutAtoms_le_rootedBoxPower (r : ℝ) (N : ℕ) (V : Finset (Site d))
    (z : CenteredState d) (c : PhysicalBond d → Bool)
    (hwindow : clockWindow d N ⊆ V) :
    (∑ j ∈ Finset.range N, twoCutMomentAtom r j z c) ≤
      rootedBoxPower r V (0,z.2) (z.1,c) := by
  let y := terminalReadout z.1 (infiniteKept c) (0,z.2)
  by_cases hf : ∃ j ∈ Finset.range N, y = some (j+1,stateAt z.1 (0,z.2) (j+1))
  · obtain ⟨j,hj,hy⟩ := hf
    have hb := terminalReadout_box_of_infinite hy (V := V) (fun k hk hkj => by
      have hj' := Finset.mem_range.mp hj
      refine ⟨hwindow (stateAt_site_mem_clockWindow z.1 z.2 (by omega)), ?_⟩
      have he : (reverseState (stateAt z.1 (0,z.2) k)).1 = (stateAt z.1 (0,z.2) (k+1)).1 := by
        rw [stateAt_succ]
        rfl
      rw [he]
      exact hwindow (stateAt_site_mem_clockWindow z.1 z.2 (by omega)))
    rw [Finset.sum_eq_single j, rootedBoxPower]
    · change twoCutMomentAtom r j z c ≤ readoutPower r (0,z.2)
        (terminalReadout z.1 (keptBonds V (cutSet c)) (0,z.2))
      rw [hb]
      have hm : c ∈ {c | terminalReadout z.1 (infiniteKept c) (0,z.2) =
        some (j+1, stateAt z.1 (0,z.2) (j+1))} := hy
      simp [twoCutMomentAtom, Set.indicator_of_mem hm, readoutPower, midpointDisplacement]
    · intro k _ hk
      apply Set.indicator_of_notMem
      intro h
      have he : y = some (k+1,stateAt z.1 (0,z.2) (k+1)) := h
      exact hk (by have := congrArg Prod.fst (Option.some.inj (he.symm.trans hy)); omega)
    · exact fun hn => (hn hj).elim
  · have hzero (j : ℕ) (hj : j ∈ Finset.range N) : twoCutMomentAtom r j z c = 0 :=
      by
        unfold twoCutMomentAtom
        apply Set.indicator_of_notMem
        intro h
        exact hf ⟨j,hj,h⟩
    rw [Finset.sum_eq_zero hzero]
    exact readoutPower_nonneg _ _ _

/-- For a fixed cutoff, the true finite-box moment dominates the
stationary geometric contribution with the literal good-root factor. -/
theorem stationaryCutMoment_le_finiteBox (r p : ℝ) (hr : 0 ≤ r) (hd : 0 < d)
    (rate : I) (N : ℕ) (V U : Finset (Site d)) (hU : U ⊆ V)
    (hwindow : ∀ x ∈ U, clockWindow d N ⊆ rebaseBox V x) :
    (U.card : ℝ) * (d : ℝ) * (stationaryLaw d p).real (centeredEscape d) *
      ((rate : ℝ)^2 * ∑ j ∈ Finset.range N,
        (1-(rate : ℝ))^j * midpointMoment (d := d) p r (j+1)) ≤
      expectedTerminalMoment V r p rate := by
  let μ := cutSampleLaw d p rate
  let g (x : Site d) (v : Port d) (j : ℕ) (z : CutSampleSpace d) :=
    rootedEscapeAtom r j v (translateCutSample x z)
  have hneigh (x : Site d) (hx : x ∈ U) (v : Port d) : (reverseState (x,v)).1 ∈ V := by
    have h := hwindow x hx (stateAt_site_mem_clockWindow (fun _ => Matching.straight d)
      v (j := 1) (by omega))
    exact (mem_rebaseBox V x _).mp (by simpa [stateAt_succ, step] using h)
  have hpt (z : CutSampleSpace d) :
      (∑ x ∈ U, ∑ v : Port d, ∑ j ∈ Finset.range N, g x v j z) ≤
        2 * sampledTerminalMoment V r ((restrictCutSample V) z) := by
    refine le_trans ?_ (sum_rootedBoxPower_le r V U z hU hneigh)
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro v _
    rw [rootedBoxPower_rebase]
    specialize hwindow x hx
    let w := translateCutSample x z
    change (∑ j ∈ Finset.range N, rootedEscapeAtom r j v w) ≤
      rootedBoxPower r (rebaseBox V x) (0,v) w
    by_cases he : (w.1,v) ∈ centeredEscape d
    · simpa only [g, rootedEscapeAtom, if_pos he] using
        twoCutAtoms_le_rootedBoxPower r N (rebaseBox V x) (w.1,v) w.2 hwindow
    · simp only [g, rootedEscapeAtom, if_neg he, Finset.sum_const_zero, rootedBoxPower,
        readoutPower_nonneg]
  have hi (x : Site d) (v : Port d) (j : ℕ) : Integrable (g x v j) μ :=
    (translateCutSample_preserves p rate x).integrable_comp_of_integrable
      (integrable_rootedEscapeAtom r hr j v p rate)
  have hs := integrable_sampledTerminalMoment V r p rate
  have hm := restrictCutSample_map V p rate
  have him : Integrable (fun z => sampledTerminalMoment V r ((restrictCutSample V) z)) μ := by
    have h : MeasurePreserving (restrictCutSample V) μ (finiteLaw V p rate) :=
      ⟨measurable_restrictCutSample V,hm⟩
    exact h.integrable_comp_of_integrable hs
  have hI := integral_mono (μ := μ)
    (integrable_finsetSum U fun x _ => integrable_finsetSum Finset.univ fun v _ =>
      integrable_finsetSum (Finset.range N) fun j _ => hi x v j) (him.const_mul 2) hpt
  have hmap := integral_map (measurable_restrictCutSample V).aemeasurable
    (f := sampledTerminalMoment V r) (by rw [hm]; exact hs.aestronglyMeasurable)
  have hg (x : Site d) (v : Port d) (j : ℕ) :
      (∫ z, g x v j z ∂μ) = ∫ z, rootedEscapeAtom r j v z ∂μ := by
    have he := translateCutSample_preserves p rate x
    have hmeas : AEStronglyMeasurable (rootedEscapeAtom r j v)
        (μ.map (translateCutSample x)) := by
      change AEStronglyMeasurable _ ((cutSampleLaw d p rate).map (translateCutSample x))
      rw [he.map_eq]
      exact (integrable_rootedEscapeAtom r hr j v p rate).aestronglyMeasurable
    have h := integral_map he.measurable.aemeasurable hmeas
    rw [he.map_eq] at h
    exact h.symm
  rw [integral_finsetSum U (fun x _ => integrable_finsetSum Finset.univ fun v _ =>
      integrable_finsetSum (Finset.range N) fun j _ => hi x v j),
    integral_const_mul, ← hmap, hm] at hI
  simp_rw [integral_finsetSum Finset.univ (fun v _ =>
      integrable_finsetSum (Finset.range N) fun j _ => hi _ v j),
    integral_finsetSum (Finset.range N) (fun j _ => hi _ _ j), hg] at hI
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm (s := Finset.univ)] at hI
  change (U.card : ℝ) * (∑ j ∈ Finset.range N, ∑ v : Port d,
    ∫ z, rootedEscapeAtom r j v z ∂cutSampleLaw d p rate) ≤
      2 * expectedTerminalMoment V r p rate at hI
  simp_rw [sum_integral_rootedEscapeAtom r p hr hd, ← Finset.mul_sum] at hI
  have hsum :
      (∑ j ∈ Finset.range N, (rate : ℝ)^2 * (1-(rate : ℝ))^j *
        midpointMoment (d := d) p r (j+1)) =
      (rate : ℝ)^2 * ∑ j ∈ Finset.range N,
        (1-(rate : ℝ))^j * midpointMoment (d := d) p r (j+1) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hsum] at hI
  linarith only [hI]

/-- Taking the box-size limit with the clock cutoff held fixed removes
only the deterministic boundary fraction. This is the normalized
finite-to-stationary implication from (M) to (16). -/
theorem stationaryCutMoment_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hM : UniformCutMomentEstimate d B b p) :
    ∃ C : ℝ, 0 < C ∧ ∀ rate : I, 0 < (rate : ℝ) → (rate : ℝ) ≤ p → ∀ N : ℕ,
      (rate : ℝ)^2 * (∑ j ∈ Finset.range N,
        (1-(rate : ℝ))^j * midpointMoment (d := d) p (41/20) (j+1)) ≤
          C * (rate : ℝ)^(-(1/40) : ℝ) := by
  obtain ⟨C,hC,hM⟩ := hM
  let θ := (stationaryLaw d p).real (centeredEscape d)
  have hden : 0 < (d : ℝ)*θ := mul_pos (Nat.cast_pos.mpr hd) hθ
  refine ⟨C/((d : ℝ)*θ), div_pos hC hden, ?_⟩
  intro rate hr hp N
  let A := (rate : ℝ)^2 * (∑ j ∈ Finset.range N,
    (1-(rate : ℝ))^j * midpointMoment (d := d) p (41/20) (j+1))
  let W := clockWindow d N
  let k (n : ℕ) := B * b^n
  let U (n : ℕ) := cube d (k n) \ badCubeSites W (k n)
  have hcard (n : ℕ) : ((cube d (k n)).card : ℝ) ≠ 0 := by
    rw [card_cube]
    exact_mod_cast (pow_ne_zero _ (Nat.mul_ne_zero hB.ne' (pow_ne_zero _ (by omega : b ≠ 0))))
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) (tendsto_pow_atTop_atTop_of_one_lt hb)
    exact Nat.le_mul_of_pos_left _ hB
  have hfrac : Tendsto (fun n => (U n).card / ((cube d (k n)).card : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((badCubeSites_fraction_tendsto_zero W).comp hk)
    rw [sub_zero] at h
    convert h using 1
    funext n
    have hs : badCubeSites W (k n) ⊆ cube d (k n) := Finset.filter_subset _ _
    change (((cube d (k n) \ badCubeSites W (k n)).card : ℕ) : ℝ) / _ = _
    rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs),
      sub_div, div_self (hcard n)]
    rfl
  have hineq (n : ℕ) : ((U n).card / ((cube d (k n)).card : ℝ)) * ((d : ℝ)*θ*A) ≤
      C * (rate : ℝ)^(-(1/40) : ℝ) := by
    have hwindow (x : Site d) (hx : x ∈ U n) : W ⊆ rebaseBox (cube d (k n)) x := by
      by_contra h
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,h⟩)
    have hf := stationaryCutMoment_le_finiteBox (41/20) p (by norm_num) hd rate N
      (cube d (k n)) (U n) Finset.sdiff_subset hwindow
    have hm := hM n rate hr hp
    rw [show (1 - (41/20 : ℝ)/2) = -(1/40) by norm_num] at hm
    have hquot := div_le_div_of_nonneg_right (hf.trans hm)
      (Nat.cast_nonneg (α := ℝ) (cube d (k n)).card)
    rw [card_cube, Nat.cast_pow] at hquot
    have hpos : (0 : ℝ) < (k n : ℝ)^d := by
      exact pow_pos (Nat.cast_pos.mpr (Nat.mul_pos hB (pow_pos (by omega : 0 < b) _))) _
    rw [show C * (k n : ℝ)^d * (rate : ℝ)^(-(1/40) : ℝ) / (k n : ℝ)^d =
      C * (rate : ℝ)^(-(1/40) : ℝ) by field_simp [hpos.ne']] at hquot
    rw [card_cube,Nat.cast_pow]
    convert hquot using 1 <;> dsimp [θ,A] <;> ring
  have hlim := le_of_tendsto ((hfrac.mul_const ((d : ℝ)*θ*A)))
    (Eventually.of_forall hineq)
  rw [one_mul] at hlim
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  simpa [A,mul_assoc,mul_left_comm,mul_comm] using hlim

/-- The exact stationary growth exponent follows from the finite
uniform endpoint bound, with reciprocal rates only at admissible times. -/
theorem midpointMoment_41_20_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hM : UniformCutMomentEstimate d B b p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 / (2 * (n+2 : ℕ) : ℝ) ≤ p →
      midpointMoment (d := d) p (41/20) (n+2) ≤ C * ((n+2 : ℕ) : ℝ)^(41/40 : ℝ) := by
  obtain ⟨C,hC,h⟩ := stationaryCutMoment_of_uniformCutMoment hB hb p hd hθ hM
  refine ⟨8 * (2 : ℝ)^(41/20 : ℝ) * C * (2 : ℝ)^(81/40 : ℝ), by positivity, ?_⟩
  intro n hn
  apply midpointMoment_41_20_le_of_cut p hd hC.le _ n hn
  intro l hl hp k
  exact h ⟨l,hl.le,hp.trans hp₁⟩ hl hp (k+1)

end
end LorentzMirror.Moments
