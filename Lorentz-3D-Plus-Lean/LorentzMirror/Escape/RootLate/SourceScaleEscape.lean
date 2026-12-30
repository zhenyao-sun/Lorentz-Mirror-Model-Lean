import LorentzMirror.Escape.RootLate.LeastOddRetainedConstants
import LorentzMirror.Escape.RootLate.LeastOddLateAssembly
import LorentzMirror.Escape.RootLate.ObservedMultiplicityAssembly
import LorentzMirror.Escape.RootLate.RetainedAncestorRates

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Escape.Coefficient
open MeasureTheory Filter
open scoped Classical ENNReal Topology

private theorem oddElementaryWidth_neZero (p : ℝ) : NeZero (ClippedProbeScale.box p) :=
  ⟨fun he => by
    have h := ClippedProbeScale.odd_box p
    rw [he] at h
    exact (by decide : ¬Odd 0) h⟩

/-- At the source's least-odd width, all deterministic comparisons
and the original-law late-return release are automatic from the
actual centred nonretention estimate at the indicated rate. -/
theorem leastOddClosure_of_rootNonretention (n b : ℕ) (hb : 3 ≤ b)
    (c₀ : ℝ) (hc : 0 < c₀) (hgap : retainedGap n b < 1)
    (δ : ℝ → ℝ) (hδ : ∀ᶠ p in 𝓝[>] 0, 0 ≤ δ p)
    (hδsmall : Tendsto (fun p => δ p/p) (𝓝[>] 0) (𝓝 0))
    (hret : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ a : ℕ,
      let width := ClippedProbeScale.box p
      let outer : Finset (Site (n+3)) := centeredOddOuter b width (a+1)
      let origin : Site (n+3) := fixedObservationOrigin b 0 width (a+1) (centeredOddCorner width)
      letI : NeZero width := oddElementaryWidth_neZero p
      Coefficient.markedEnvironmentLaw (n+3) p
        {η | ¬ retainedCentreAtLevel (width := width) outer origin b 0 (a+1)
          (leastOddLineMarkCap p) (leastOddFaceLoss n p) (c₀*(p*width)) η} ≤ ENNReal.ofReal (δ p)) :
    Tendsto (fun p : ℝ => closureProbability (by omega : 0 < n+3) p/p) (𝓝[>] 0)
      (𝓝 (closureConstant (n+3))) := by
  obtain ⟨D,κ,_,hκ,hκD,hscales⟩ := leastOddCentreScale_eventually n b hc
  apply leastOddLateCoefficient_of_error (by omega) δ hδ hδsmall
  apply leastOddLateRoot_le_of_nonretention n b hb (c₀/2) (1/2) κ D
    (by positivity) (by norm_num) hκ hκD leastOddLineMarkCap (leastOddFaceLoss n)
    (fun p => c₀*(p*(ClippedProbeScale.box p : ℝ))) δ hgap
  filter_upwards [hδ,hret,hscales] with p hpδ hpRet ⟨hM,hh,hports,hscale⟩
  exact ⟨hM,hpδ,hh,hports,hscale,hpRet⟩

/-- For the source-scale observations, the only probabilistic input
is the actual retained-report failure probability tending to zero
with the observed level. The outer exhaustion keeps each observation
fixed, including when its chart is translated with height. -/
theorem leastOddMultiplicity_of_observationNonretention (n b : ℕ) (hb : 3 ≤ b)
    (c₀ : ℝ) (hc : 0 < c₀) (hgap : retainedGap n b < 1)
    (hret : ∀ᶠ p : ℝ in 𝓝[>] 0, ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ᶠ above in atTop,
        let width := ClippedProbeScale.box p
        let corner : Site (n+3) := centeredOddCorner (width*b^j)
        let origin := fixedObservationOrigin b j width above corner
        let outer := rootTileSites b (j+above) width origin 0
        letI : NeZero width := oddElementaryWidth_neZero p
        Coefficient.markedEnvironmentLaw (n+3) p
          {η | ¬ retainedCentreAtLevel (width := width) outer origin b j above
            (leastOddLineMarkCap p) (leastOddFaceLoss n p) (c₀*(p*width)) η} ≤ δ j) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ᵐ ω ∂environmentLaw (n+3) p, (infiniteTrajectories ω).Infinite := by
  filter_upwards [leastOddRetainedCaps_eventually n,hret] with p ⟨hM,hcap,hwidth⟩ ⟨δ,hδ,hprob⟩
  let width := ClippedProbeScale.box p
  letI : NeZero width := oddElementaryWidth_neZero p
  have hh : (c₀/2)*(leastOddLineMarkCap p : ℝ) ≤ c₀*(p*width) := by
    have h' := mul_le_mul_of_nonneg_left hcap (show 0 ≤ c₀/2 by positivity)
    change (c₀/2)*(leastOddLineMarkCap p : ℝ) ≤ c₀*(p*(ClippedProbeScale.box p : ℝ))
    linarith
  exact ae_infiniteTrajectories_of_centreNonretention b hb (fun j => centeredOddCorner (width*b^j))
    (leastOddLineMarkCap p) (leastOddFaceLoss n p) (c₀*(p*width)) (c₀/2) (1/2)
    hM (by positivity) (by norm_num) hh hwidth hgap p δ hδ hprob

/-- Collect the exact target once the coefficient limit and the
fixed-density multiplicity statement have both been verified. -/
theorem escapeStatement_of_coefficient_and_multiplicity
    (hc : ∀ (d : ℕ) (hd : 3 ≤ d),
      Tendsto (fun p : ℝ => closureProbability (by omega : 0 < d) p/p) (𝓝[>] 0)
        (𝓝 (closureConstant d)))
    (hm : ∀ (d : ℕ), 3 ≤ d → ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ᵐ ω ∂environmentLaw d p, (infiniteTrajectories ω).Infinite) :
    EscapeStatement := by
  intro d hd
  let h₀ : 0 < d := by omega
  have hcl := hc d hd
  obtain ⟨a,ha,ha1,hpositive⟩ := escape_positive_eventually_of_closure_limit h₀ hcl
  obtain ⟨b,hb,hbAll⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hm d hd)
  refine ⟨⟨min a b,lt_min ha hb,(min_le_left _ _).trans ha1,?_⟩,hcl⟩
  intro p hp
  exact ⟨hpositive p ⟨hp.1,hp.2.trans_le (min_le_left _ _)⟩,
    hbAll ⟨hp.1,hp.2.trans_le (min_le_right _ _)⟩⟩

/-- A single source-scale highest-bad-ancestor estimate, uniform in
the two tile levels, supplies both exact conclusions for one dimension. -/
theorem leastOddEscape_of_highestBadWitness (n b : ℕ) (hb : 3 ≤ b)
    (c₀ : ℝ) (hc : 0 < c₀) (hgap : retainedGap n b < 1)
    (hwitness : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ j above : ℕ, 0 < above →
      let width := ClippedProbeScale.box p
      let corner : Site (n+3) := centeredOddCorner (width*b^j)
      let origin := fixedObservationOrigin b j width above corner
      let outer := rootTileSites b (j+above) width origin 0
      let V : LorentzMirror.Moments.CutVolume (n+3) := ⟨outer, fun _ => false⟩
      letI : NeZero width := oddElementaryWidth_neZero p
      let good (η : MarkedEnvironment (n+3)) (t : ℕ) := physicalTileGood b
        (rootCellGood (width := width) V origin η (leastOddLineMarkCap p)
          (leastOddFaceLoss n p) (c₀*(p*width))) t
        ((tileParent b)^[t-j] (fun _ : Fin (n+3) => (b : ℤ)^above/2))
      ∀ t ∈ Finset.Icc j (j+above), Coefficient.markedEnvironmentLaw (n+3) p
        {η | ¬ good η t ∧ ∀ k ∈ Finset.Icc j (j+above), t < k → good η k} ≤
          (ENNReal.ofReal (p^2))^(2^t)) :
    (Tendsto (fun p : ℝ => closureProbability (by omega : 0 < n+3) p/p) (𝓝[>] 0)
      (𝓝 (closureConstant (n+3)))) ∧
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ᵐ ω ∂environmentLaw (n+3) p, (infiniteTrajectories ω).Infinite := by
  have hprob : ∀ᶠ p : ℝ in 𝓝[>] 0, ENNReal.ofReal (p^2) ≤ 1/2 ∧ ∀ j above : ℕ, 0 < above →
      let width := ClippedProbeScale.box p
      let corner : Site (n+3) := centeredOddCorner (width*b^j)
      let origin := fixedObservationOrigin b j width above corner
      let outer := rootTileSites b (j+above) width origin 0
      letI : NeZero width := oddElementaryWidth_neZero p
      Coefficient.markedEnvironmentLaw (n+3) p
        {η | ¬ retainedCentreAtLevel (width := width) outer origin b j above
          (leastOddLineMarkCap p) (leastOddFaceLoss n p) (c₀*(p*width)) η} ≤
        2*(ENNReal.ofReal (p^2))^(j+1) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num),hwitness] with p hp hw
    have hr : ENNReal.ofReal (p^2) ≤ 1/2 := by
      rw [← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg (p-1/2), mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)]
    refine ⟨hr,?_⟩
    intro j above ha width corner origin outer
    letI : NeZero width := oddElementaryWidth_neZero p
    exact retainedCentre_nonretention_le outer origin b j above (leastOddLineMarkCap p)
      (leastOddFaceLoss n p) hb ha (by omega) (c₀*(p*width)) p (ENNReal.ofReal (p^2)) hr
      (hw j above ha)
  constructor
  · apply leastOddClosure_of_rootNonretention n b hb c₀ hc hgap (fun p => 2*p^2)
    · exact Eventually.of_forall fun _ => by positivity
    · have h₀ : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have ht : Tendsto (fun p : ℝ => 2*p) (𝓝[>] 0) (𝓝 0) := by simpa using h₀.const_mul 2
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with p hp
      have he : p ≠ 0 := (show 0 < p from hp).ne'
      field_simp <;> ring
    · filter_upwards [hprob] with p ⟨_,hp⟩
      intro a
      have hh := hp 0 (a+1) (by omega)
      simpa only [centeredOddOuter, pow_zero,Nat.mul_one,Nat.zero_add,pow_one,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_ofNat] using hh
  · apply leastOddMultiplicity_of_observationNonretention n b hb c₀ hc hgap
    filter_upwards [hprob] with p ⟨hr,hp⟩
    refine ⟨fun j => 2*(ENNReal.ofReal (p^2))^(j+1),?_,?_⟩
    · have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (hr.trans_lt (by norm_num))
      have hshift := ht.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_apply,mul_zero] using
        ENNReal.Tendsto.const_mul (a := 2) hshift (Or.inr (by norm_num))
    · exact Eventually.of_forall fun j => (eventually_ge_atTop (1:ℕ)).mono fun a ha => hp j a (by omega)

end LorentzMirror.Escape.RootLate
