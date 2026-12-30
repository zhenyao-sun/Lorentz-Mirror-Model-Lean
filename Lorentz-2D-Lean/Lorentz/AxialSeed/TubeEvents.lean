module

public import Lorentz.AxialSeed.Families
public import Lorentz.AxialSeed.Cap
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Classical Function MeasureTheory Lorentz.Geometry Lorentz.LocalCounts

/-- An actual prolonged family with opposite-side endpoints, in the
normalization used by the axial cuts. -/
def risingSupply (s : ℤ) (m : ℝ) (J : ℕ) : Set Config :=
  {ω | ∃ F : TubeFamily ω (risingTube s m) J,
    (∀ k, (F.path k).first.tail.1 < 0) ∧
    (∀ k, 20*s < ((successor ω)^[(F.path k).darts.length] (F.path k).first).tail.1)}

def fallingSupply (s : ℤ) (m : ℝ) (J : ℕ) : Set Config :=
  {ω | ∃ F : TubeFamily ω (fallingTube s m) J,
    (∀ k, 20*s < (F.path k).first.tail.1) ∧
    (∀ k, ((successor ω)^[(F.path k).darts.length] (F.path k).first).tail.1 < 0)}

theorem integrable_axialCount (s : ℤ) (inside : Finset Vertex) (μ : Measure Config)
    [IsFiniteMeasure μ] : Integrable (fun ω ↦ ((axialStarts (inside := inside) s ω).card : ℝ)) μ := by
  let restriction (ω : Config) (v : inside) := ω v.val
  have hm : Measurable restriction := .of_eval fun v => measurable_pi_apply v.val
  let count (f : inside → Pairing) : ℝ :=
    ((axialStarts (inside := inside) s (Adaptive.extendFilling inside f)).card : ℝ)
  have hi : Integrable count (μ.map restriction) := Integrable.of_finite
  refine (hi.comp_aemeasurable hm.aemeasurable).congr (ae_of_all _ fun ω ↦ ?_)
  change ((axialStarts (inside := inside) s (Adaptive.extendFilling inside (restriction ω))).card : ℝ) =
    ((axialStarts (inside := inside) s ω).card : ℝ)
  rw [axialStarts_congr s (fun x hx ↦
    show Adaptive.extendFilling inside (restriction ω) x = ω x from
      Adaptive.extendFilling_apply _ ⟨x,hx⟩)]


/-- The shallow tube bound transfers directly to the actual iid mean of
the axial seed cut. -/
theorem shallow_axial_mean {s : ℤ} {m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hm₁ : m ≤ 3/5)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (J : ℕ) :
    (J : ℝ) * (iidLaw q hq).real (risingSupply s m J) ≤
      ∫ ω, ((axialStarts (inside := shallowCut s) s ω).card : ℝ) ∂iidLaw q hq := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _))
    (Nat.cast_nonneg J)) (mul_meas_ge_le_integral_of_nonneg (μ := iidLaw q hq)
      (ae_of_all _ fun _ => Nat.cast_nonneg _) (integrable_axialCount s _ _) J)
  rintro ω ⟨F,hl,hr⟩
  exact (show (J : ℝ) ≤ ((axialStarts (inside := shallowCut s) s ω).card : ℝ) from
    Nat.cast_le.mpr (shallow_count_of_families hs hm hm₁ F hl hr))

/-- Steep tube supply in the two orientations controls the actual good
event, using a dyadic long-return threshold for the cap. -/
theorem steep_good_mass_of_supply (q : ℝ) (hq : 0 < q ∧ q < 1) (w : ℕ)
    (m : ℝ) (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) (J U : ℕ)
    (K errL errR : ℝ)
    (hK : (Fintype.card PackingExits.GridIndex : ℝ) * κ q hq w ≤ K)
    (hU : 2*K ≤ U)
    (hL : (iidLaw q hq).real (risingSupply (4*(2 : ℤ)^w) m J)ᶜ ≤ errL)
    (hR : (iidLaw q hq).real (fallingSupply (4*(2 : ℤ)^w) m J)ᶜ ≤ errR) :
    1 - errL - errR - Real.exp (-K/192) ≤
      (iidLaw q hq).real (steepGood (4*(2 : ℤ)^w) m J U) := by
  let s : ℤ := 4*(2 : ℤ)^w
  have hs : 2 ≤ s := by
    have hpow : (0 : ℤ) < 2^w := pow_pos (by decide) _
    dsimp [s]
    omega
  have hK₀ : 0 ≤ K := le_trans
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_κ q hq w))) hK
  apply steep_good_mass_lower s m q hq J U K errL errR hK₀ hU
    ((steep_long_mean q hq w).trans hK)
  · apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hL
    rintro ω hbad ⟨F,hl,hr⟩
    exact (not_le_of_gt hbad) (steep_left_count_of_families hs hm hm₁ F hl hr)
  · apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hR
    rintro ω hbad ⟨F,hr,hl⟩
    exact (not_le_of_gt hbad) (steep_right_count_of_families hs hm hm₁ F hr hl)

end Lorentz.AxialSeed
