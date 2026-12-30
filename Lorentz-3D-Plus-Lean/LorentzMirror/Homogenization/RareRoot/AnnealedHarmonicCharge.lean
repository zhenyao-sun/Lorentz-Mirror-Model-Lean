import LorentzMirror.Homogenization.RareRoot.GroundedHarmonicEnergy
import LorentzMirror.Affine.CubeTerminalDensity

open MeasureTheory Filter
open scoped unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

/-- Original Bernoulli cut-law charge before Palm normalization. The
physical paths, retained core, signs, and extra root filter may all
depend on the cut configuration. The only boundary contribution is
the original finite-volume exterior port count. -/
theorem annealed_finiteDoubleSource_harmonic_charge {d : ℕ}
    (sites : Finset (Site d)) (rate : I) (B R H : ℕ)
    (roots : Finset (PositiveRootSlot d)) (ω : CutSample sites → Environment d)
    (C : CutSample sites → Finset (Site d)) (s : ∀ c, (sampleVolume sites c).PathSigns (ω c))
    (extra : CutSample sites → PositiveRootSlot d → Prop)
    (payoff : State d → ℂ) (hf : ∀ a, ‖payoff a‖ ≤ 1) :
    (∫ c, finiteDoubleSourceHarmonicCharge (sampleVolume sites c) (ω c) (C c) (s c)
        B R H roots (extra c) payoff ∂cutLaw sites rate) ≤
      (H : ℝ) * ((LorentzMirror.Affine.exteriorPortCount sites : ℝ) +
        (rate : ℝ) * ((sites.card * (2*d) - LorentzMirror.Affine.exteriorPortCount sites : ℕ) : ℝ)) := by
  classical
  let charge (c : CutSample sites) := finiteDoubleSourceHarmonicCharge (sampleVolume sites c)
    (ω c) (C c) (s c) B R H roots (extra c) payoff
  let count (c : CutSample sites) := (Fintype.card (sampleVolume sites c).Terminal : ℝ)
  have hc (c : CutSample sites) : charge c ≤ (H : ℝ) * count c := by
    calc
      _ ≤ (2 * H : ℝ) * ∑ t : (sampleVolume sites c).Terminal,
          if (sampleVolume sites c).IsSource (ω c) (C c)
            ((sampleVolume sites c).orientationFromSigns (ω c) (C c) (s c)) t
          then (0 : ℝ) else 1 :=
        finiteDoubleSource_harmonic_charge (sampleVolume sites c) (ω c) (C c) (s c)
          B R H roots (extra c) payoff hf
      _ = (H : ℝ) * count c := by
        rw [finiteHarmonic_sinkCount_eq_half (sampleVolume sites c) (ω c) (C c) (s c)]
        dsimp only [count]
        ring
  rw [← LorentzMirror.Affine.expected_terminal_count sites rate,← integral_const_mul]
  exact integral_mono
    ((SimpleFunc.ofFinite charge).integrable_of_isFiniteMeasure)
    ((SimpleFunc.ofFinite (fun c => (H : ℝ) * count c)).integrable_of_isFiniteMeasure) hc

/-- The finite Bernoulli estimate for the grounded walk potential,
including the exact exterior terminal contribution. -/
theorem annealed_finiteDoubleSource_grounded_harmonic_charge {d : ℕ}
    (sites : Finset (Site d)) (rate : I) (B R H : ℕ)
    (roots : Finset (PositiveRootSlot d)) (ω : CutSample sites → Environment d)
    (C : CutSample sites → Finset (Site d)) (s : ∀ c, (sampleVolume sites c).PathSigns (ω c))
    (extra : CutSample sites → PositiveRootSlot d → Prop)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    let charge (c : CutSample sites) :=
      let V := sampleVolume sites c
      let G := V.directed (ω c) (C c) (V.orientationFromSigns (ω c) (C c) (s c))
      let u := groundedPhysicalHarmonicWalk V (ω c) (C c) (s c) f
      finiteDoubleSourceEndpointCharge V (ω c) (C c) (s c) B R H roots (extra c)
        (fun e => Complex.normSq (u (G.head e) - u (G.tail e)))
    (∫ c, charge c ∂cutLaw sites rate) ≤
      (3 * H : ℝ) * ((LorentzMirror.Affine.exteriorPortCount sites : ℝ) +
        (rate : ℝ) * ((sites.card * (2*d) - LorentzMirror.Affine.exteriorPortCount sites : ℕ) : ℝ)) := by
  intro charge
  let count (c : CutSample sites) := (Fintype.card (sampleVolume sites c).Terminal : ℝ)
  have hc (c : CutSample sites) : charge c ≤ (3 * H : ℝ) * count c :=
    finiteDoubleSource_grounded_harmonic_charge (sampleVolume sites c) (ω c) (C c) (s c)
      B R H roots (extra c) f hf
  rw [← LorentzMirror.Affine.expected_terminal_count sites rate,← integral_const_mul]
  exact integral_mono
    ((SimpleFunc.ofFinite charge).integrable_of_isFiniteMeasure)
    ((SimpleFunc.ofFinite (fun c => (3 * H : ℝ) * count c)).integrable_of_isFiniteMeasure) hc

/-- The original finite-volume grounded charge, averaged spatially
and divided by the cut rate, has a uniform bulk bound after the
exterior contribution vanishes. -/
theorem cube_finiteDoubleSource_grounded_harmonic_charge_eventually {d : ℕ}
    (rate : I) (hpos : 0 < (rate : ℝ)) (B R H : ℕ)
    (roots : ℕ → Finset (PositiveRootSlot d))
    (ω : ∀ n, CutSample (cube d n) → Environment d)
    (C : ∀ n, CutSample (cube d n) → Finset (Site d))
    (s : ∀ n c, (sampleVolume (cube d n) c).PathSigns (ω n c))
    (extra : ∀ n, CutSample (cube d n) → PositiveRootSlot d → Prop)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ε : ℝ) (he : 0 < ε) :
    let charge (n : ℕ) (c : CutSample (cube d n)) :=
      let V := sampleVolume (cube d n) c
      let G := V.directed (ω n c) (C n c) (V.orientationFromSigns (ω n c) (C n c) (s n c))
      let u := groundedPhysicalHarmonicWalk V (ω n c) (C n c) (s n c) f
      finiteDoubleSourceEndpointCharge V (ω n c) (C n c) (s n c) B R H (roots n) (extra n c)
        (fun e => Complex.normSq (u (G.head e) - u (G.tail e)))
    ∀ᶠ n in atTop,
      (∫ c, charge n c ∂cutLaw (cube d n) rate) / ((cube d n).card : ℝ) / (rate : ℝ) ≤
        (6 * d * H : ℝ) + ε := by
  intro charge
  let frac (n : ℕ) := (LorentzMirror.Affine.exteriorPortCount (cube d n) : ℝ) / (cube d n).card
  have ht := ((LorentzMirror.Affine.cube_exteriorPort_fraction_tendsto_zero d).const_mul
    (3 * H : ℝ)).div_const (rate : ℝ)
  have htail : ∀ᶠ n in atTop, (3 * H : ℝ) * frac n / (rate : ℝ) < ε :=
    (by simpa only [mul_zero,zero_div] using ht :
      Tendsto (fun n => (3 * H : ℝ) * frac n / (rate : ℝ)) atTop (𝓝 0)).eventually_lt_const he
  filter_upwards [htail] with n hn
  let ν := cutLaw (cube d n) rate
  have hc : (∫ c, charge n c ∂ν) ≤
      (3 * H : ℝ) * ∫ c : CutSample (cube d n),
        (Fintype.card (sampleVolume (cube d n) c).Terminal : ℝ) ∂ν := by
    have h := annealed_finiteDoubleSource_grounded_harmonic_charge (cube d n) rate B R H
      (roots n) (ω n) (C n) (s n) (extra n) f hf
    rw [LorentzMirror.Affine.expected_terminal_count]
    exact h
  have hcard : 0 ≤ ((cube d n).card : ℝ) := by positivity
  calc
    _ ≤ (3 * H : ℝ) * ((∫ c : CutSample (cube d n),
          (Fintype.card (sampleVolume (cube d n) c).Terminal : ℝ) ∂ν) /
          ((cube d n).card : ℝ)) / (rate : ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc hcard) hpos.le
    _ ≤ (3 * H : ℝ) * (frac n + ((2*d : ℕ) : ℝ) * (rate : ℝ)) / (rate : ℝ) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (LorentzMirror.Affine.cube_expected_terminal_density_le d n rate) (by positivity)) hpos.le
    _ = (6*d*H : ℝ) + (3*H : ℝ) * frac n / (rate : ℝ) := by
      push_cast
      field_simp [hpos.ne']
      ring
    _ ≤ _ := add_le_add (le_refl _) hn.le

end LorentzMirror.Homogenization
