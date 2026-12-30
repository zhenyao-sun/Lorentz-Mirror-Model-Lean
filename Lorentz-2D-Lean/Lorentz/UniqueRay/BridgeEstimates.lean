module

public import Lorentz.UniqueRay.WeakerBridge
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private theorem eventually_weaker_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧
      ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ β * (r : ℝ) →
        4 * (2 * m + 1) ^ 2 < ⌊δ * (r : ℝ) ^ 2⌋₊ := by
  let β := min (1 / 4 : ℝ) (δ / 100)
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ₁ : β ≤ 1 / 4 := min_le_left _ _
  have hβδ : β ≤ δ / 100 := min_le_right _ _
  refine ⟨β, hβ, hβ₁, ?_⟩
  have hlarge₁ : ∀ᶠ r : ℕ in atTop, (1 : ℝ) ≤ (r : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) _
  have hlarge₂ : ∀ᶠ r : ℕ in atTop, 1 / β ≤ (r : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) _
  have hlarge₃ : ∀ᶠ r : ℕ in atTop, 4 / δ ≤ (r : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) _
  filter_upwards [hlarge₁, hlarge₂, hlarge₃] with r hr₁ hr₂ hr₃ m hm
  let n := ⌊δ * (r : ℝ) ^ 2⌋₊
  have hn : δ * (r : ℝ) ^ 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hβr : 1 ≤ β * (r : ℝ) := by linarith [(div_le_iff₀ hβ).mp hr₂]
  have hm' : 2 * (m : ℝ) + 1 ≤ 3 * (β * (r : ℝ)) := by linarith
  have hsq : (2 * (m : ℝ) + 1) ^ 2 ≤ (3 * (β * (r : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hm' 2
  have hβsq : β ^ 2 ≤ δ / 100 := by
    exact (by nlinarith [mul_nonneg hβ.le (show 0 ≤ 1 - β by linarith)] :
      β ^ 2 ≤ β).trans hβδ
  have hβsq' := mul_le_mul_of_nonneg_right hβsq (sq_nonneg (r : ℝ))
  have hδr := (div_le_iff₀ hδ).mp hr₃
  have hδsq : 4 ≤ δ * (r : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 1 by linarith)
      (show 0 ≤ δ * (r : ℝ) by positivity)]
  have hlt : (4 : ℝ) * (2 * (m : ℝ) + 1) ^ 2 < (n : ℝ) := by nlinarith
  change 4 * (2 * m + 1) ^ 2 < n
  exact_mod_cast hlt

private theorem eventually_sites_inside (extra : Finset Vertex) :
    ∀ᶠ r : ℕ in atTop, extra ⊆ square 0 r := by
  let r₀ := extra.sup fun x ↦ (Geometry.supRadius 0 x).toNat
  filter_upwards [eventually_ge_atTop r₀] with r hr x hx
  rw [← Geometry.supRadius_le_iff_mem_square]
  have hle : (Geometry.supRadius 0 x).toNat ≤ r := (Finset.le_sup hx).trans hr
  omega

private theorem condition_real_eq {μ : Measure ParticleState} {A : Set ParticleState}
    (hA : MeasurableSet A) (B : Set ParticleState) :
    (cond μ A).real B = μ.real (A ∩ B) / μ.real A := by
  rw [Measure.real_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [Measure.real_def, div_eq_mul_inv, mul_comm]

/-- The stopped bridge events satisfy the manuscript's single-radius and
two-radius bounds after conditioning on any positive finite observation
with conditional survival probability at least one half. -/
theorem exists_stoppedBridge_radius_estimates {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧
      ∀ (sites : Finset Vertex) (f : ParticleState → ℝ), Measurable f → ObservesOnly sites f →
      let B (r : ℕ) := particleStoppedBridge r ∅ sites f ⌊δ * (r : ℝ) ^ 2⌋₊ r
      ∀ A : Set ParticleState, LocalEvent A → 0 < (particleLaw q hq).real A →
        1 / 2 ≤ (cond (particleLaw q hq) A).real rootSurvival →
        ∃ R₀ : ℕ,
          (∀ r ≥ R₀, c / (r : ℝ) ≤ (cond (particleLaw q hq) A).real (B r)) ∧
          (∀ r ≥ R₀, (cond (particleLaw q hq) A).real (B r) ≤ C / (r : ℝ)) ∧
          (∀ r t, R₀ ≤ r → r < t →
            (cond (particleLaw q hq) A).real (B r ∩ B t) ≤
              C / ((t : ℝ) * (min r (t - r) : ℕ))) := by
  obtain ⟨K, hpack⟩ := h.boundedPacking
  have hK : 0 < K := zero_lt_one.trans_le ((one_le_κ q hq 0).trans (hpack 0))
  obtain ⟨δ, c₀, C₀, hδ, hc₀, hC₀, hconf⟩ := halfPlaneConfined_bounds h
  obtain ⟨β, hβ, hβ₁, hscale⟩ := eventually_weaker_scale hδ
  let a := min (ENNReal.ofReal (1 - q)) (ENNReal.ofReal (q / 2) ^ 2)
  let b := ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) ^ 2
  have ha : 0 < a.toReal := by
    have ha₀ : 0 < a := by
      dsimp [a]
      exact lt_min (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq.2))
        (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith [hq.1])) 2)
    have ha₁ : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
    exact ENNReal.toReal_pos ha₀.ne' ha₁
  have hb : 0 < b.toReal := by
    dsimp [b]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2.le)]
    have hh : 0 ≤ ((ENNReal.ofReal (q / 2)) ^ 2).toReal := ENNReal.toReal_nonneg
    linarith [hq.2]
  let P := b.toReal * C₀
  let Q := b.toReal * (2 * K)
  let gap := max (4 : ℝ) (2 / β)
  let C := P + P * gap + 2 * Q * P / β
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hgap : 0 < gap := zero_lt_four.trans_le (le_max_left _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ, a.toReal * c₀ / 2, C, hδ, by positivity, hC, ?_⟩
  intro sites f hm hf B A hA hApos hsurv
  obtain ⟨extra, hextra⟩ := hA
  have hmeas : MeasurableSet A := (show LocalEvent A from ⟨extra, hextra⟩).measurable
  let μ := particleLaw q hq
  let ν := cond μ A
  have hlarge : ∀ᶠ r : ℕ in atTop, 1 ≤ r := eventually_ge_atTop 1
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (((hconf.and hscale).and (eventually_sites_inside extra)).and hlarge)
  have hsingle (r : ℕ) (hr : R₀ ≤ r) :
      a.toReal * c₀ / 2 / (r : ℝ) ≤ ν.real (B r) ∧ ν.real (B r) ≤ P / (r : ℝ) := by
    obtain ⟨⟨⟨hc, _⟩, hregion⟩, hr₁⟩ := hR₀ r hr
    let n := ⌊δ * (r : ℝ) ^ 2⌋₊
    have hpos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hB : B r = particleStoppedBridge r extra sites f n r :=
      particleStoppedBridge_extra_irrel _ _ _ _ _ _ _
    have hbounds := particleLaw_stoppedBridge_bounds q hq hregion sites hm hf hmeas hextra n r
    rw [condition_real_eq hmeas, hB]
    have hlo := ENNReal.toReal_mono (measure_ne_top _ _) hbounds.1
    have hhi := ENNReal.toReal_mono (by finiteness) hbounds.2
    simp only [ENNReal.toReal_mul, ← Measure.real_def] at hlo hhi
    have hsurv' := hsurv
    rw [condition_real_eq hmeas] at hsurv'
    have hsurv'' := (le_div_iff₀ hApos).mp hsurv'
    have hcl := (hc 0 .east).1
    have hcu := (hc 0 .east).2
    have hlow : μ.real A * (a.toReal * c₀ / 2 / (r : ℝ)) ≤
        (particleLaw q hq).real (A ∩ rootSurvival) *
          (a.toReal * (iidLaw q hq).real (halfPlaneConfined 0 .east n r)) := by
      have hs := mul_le_mul_of_nonneg_right hsurv''
        (show 0 ≤ a.toReal * (c₀ / (r : ℝ)) by positivity)
      have hc' := mul_le_mul_of_nonneg_left hcl (show 0 ≤ a.toReal by positivity)
      calc
        _ = (1 / 2 * μ.real A) * (a.toReal * (c₀ / (r : ℝ))) := by ring
        _ ≤ _ := hs.trans (mul_le_mul_of_nonneg_left hc' measureReal_nonneg)
    have hhigh : (particleLaw q hq).real A *
          (b.toReal * (iidLaw q hq).real (halfPlaneConfined 0 .east n r)) ≤ μ.real A * (P / (r : ℝ)) := by
      dsimp [P]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcu hb.le) measureReal_nonneg
    exact ⟨(le_div_iff₀ hApos).mpr (by simpa [mul_comm] using hlow.trans hlo),
      (div_le_iff₀ hApos).mpr (by simpa [mul_comm] using hhi.trans hhigh)⟩
  refine ⟨R₀, ?_, ?_, ?_⟩
  · exact fun r hr ↦ (hsingle r hr).1
  · intro r hr
    have hpos : 0 < (r : ℝ) := by
      have hh := (hR₀ r hr).2
      exact_mod_cast (by omega : 0 < r)
    have hPC : P ≤ C := by
      dsimp [C]
      linarith [show 0 ≤ P * gap by positivity, show 0 ≤ 2 * Q * P / β by positivity]
    exact (hsingle r hr).2.trans (div_le_div_of_nonneg_right hPC hpos.le)
  · intro r t hr hrt
    let u := min r (t - r)
    have hr₁ := (hR₀ r hr).2
    have ht₀ := hr.trans hrt.le
    have htpos : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hupos : 0 < (u : ℝ) := by
      exact_mod_cast (show 0 < min r (t - r) from Nat.lt_min.mpr ⟨by omega, by omega⟩)
    by_cases hshort : (u : ℝ) < gap
    · have hh := measureReal_mono (μ := ν) (Set.inter_subset_right : B r ∩ B t ⊆ B t)
      have hpc : P * (u : ℝ) ≤ C := by
        have h := mul_le_mul_of_nonneg_left hshort.le hP.le
        dsimp [C]
        linarith [show 0 ≤ 2 * Q * P / β by positivity]
      apply (hh.trans (hsingle t ht₀).2).trans
      apply (le_div_iff₀ (mul_pos htpos hupos)).mpr
      calc
        _ = P * (u : ℝ) := by field_simp
        _ ≤ C := hpc
    · have hlong : gap ≤ (u : ℝ) := le_of_not_gt hshort
      let m := ⌊β * (u : ℝ)⌋₊
      have hmr : (m : ℝ) ≤ β * (u : ℝ) := Nat.floor_le (by positivity)
      have hmplus : β * (u : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have huβ : 2 ≤ β * (u : ℝ) := by
        have hh := (div_le_iff₀ hβ).mp ((le_max_right (4 : ℝ) (2 / β)).trans hlong)
        linarith
      have hlower : β * (u : ℝ) / 2 ≤ (m : ℝ) := by linarith
      have hmpos' : 0 < (m : ℝ) := (by positivity : 0 < β * (u : ℝ) / 2).trans_le hlower
      have hmpos : 0 < m := by exact_mod_cast hmpos'
      have hmr' : (m : ℝ) ≤ β * (r : ℝ) := hmr.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left r (t - r)) hβ.le)
      have hlen := (hR₀ r hr).1.1.2 m hmr'
      have hspace : r + 3 + m ≤ t := by
        have hut : (u : ℝ) ≤ ((t - r : ℕ) : ℝ) := by exact_mod_cast min_le_right r (t - r)
        have ht4 : (4 : ℝ) ≤ ((t - r : ℕ) : ℝ) := (le_max_left _ _).trans (hlong.trans hut)
        have h₁ := mul_le_mul_of_nonneg_right hβ₁ hupos.le
        have ht' : (3 : ℝ) + m ≤ ((t - r : ℕ) : ℝ) := by linarith
        have ht'' : 3 + m ≤ t - r := by exact_mod_cast ht'
        omega
      let n₁ := ⌊δ * (r : ℝ) ^ 2⌋₊
      let n₂ := ⌊δ * (t : ℝ) ^ 2⌋₊
      have hw := particleLaw_two_stoppedBridge_upper q hq hspace hlen (r₁ := r) (r₂ := t)
        (n₂ := n₂) ((hR₀ r hr).1.2) sites hm hf hmeas hextra
      have hB₁ : B r = particleStoppedBridge r extra sites f n₁ r :=
        particleStoppedBridge_extra_irrel _ _ _ _ _ _ _
      have hB₂ : B t = particleStoppedBridge t extra sites f n₂ t :=
        particleStoppedBridge_extra_irrel _ _ _ _ _ _ _
      have hμ :
          μ (A ∩ (B r ∩ B t)) ≤ μ A *
            ((b * iidLaw q hq (halfPlaneReaches 0 .east m)) *
              (b * iidLaw q hq (halfPlaneConfined 0 .east n₂ t))) := by
        rw [hB₁, hB₂]
        exact hw
      have hμ' := ENNReal.toReal_mono (by finiteness) hμ
      simp only [ENNReal.toReal_mul, ← Measure.real_def] at hμ'
      have hval : ν.real (B r ∩ B t) ≤
          (b.toReal * (iidLaw q hq).real (halfPlaneReaches 0 .east m)) *
            (b.toReal * (iidLaw q hq).real (halfPlaneConfined 0 .east n₂ t)) := by
        rw [condition_real_eq hmeas]
        exact (div_le_iff₀ hApos).mpr (hμ'.trans_eq (by ring))
      refine hval.trans ?_
      have hreach := halfPlaneReaches_upper hpack (0 : Vertex) Direction.east hmpos
      have hconf' := ((hR₀ t ht₀).1.1.1 0 .east).2
      have h₁ : b.toReal * (iidLaw q hq).real (halfPlaneReaches 0 .east m) ≤ Q / (m : ℝ) := by
        dsimp [Q]
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hreach hb.le
      have h₂ : b.toReal * (iidLaw q hq).real (halfPlaneConfined 0 .east n₂ t) ≤ P / (t : ℝ) := by
        dsimp [P]
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hconf' hb.le
      have hprod := mul_le_mul h₁ h₂ (mul_nonneg hb.le measureReal_nonneg) (by positivity)
      refine hprod.trans ?_
      rw [div_mul_div_comm]
      have hcoef : 2 * Q * P / β ≤ C := by dsimp [C]; linarith [show 0 ≤ P * gap by positivity]
      have hden : (β * (u : ℝ) / 2) * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) :=
        mul_le_mul_of_nonneg_right hlower htpos.le
      have hratio := div_le_div_of_nonneg_left (mul_nonneg hQ.le hP.le) (by positivity) hden
      refine hratio.trans ?_
      have heq : Q * P / (β * (u : ℝ) / 2 * (t : ℝ)) =
          (2 * Q * P / β) / ((t : ℝ) * (u : ℝ)) := by field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right hcoef (by positivity)

end Lorentz.UniqueRay
