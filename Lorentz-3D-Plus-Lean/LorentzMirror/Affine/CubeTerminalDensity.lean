import LorentzMirror.Affine.TerminalDensity
import LorentzMirror.Homogenization.CubeBoundary

open Filter MeasureTheory
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Affine

open Moments Homogenization

variable (d : ℕ)

noncomputable def portWindow : Finset (Site d) :=
  (Finset.univ : Finset (Port d)).image Port.displacement

theorem cube_exteriorPortCount_le (s : ℕ) :
    exteriorPortCount (cube d s) ≤ (badCubeSites (portWindow d) s).card * (2*d) := by
  let S := (Finset.univ : Finset ((cube d s) × Port d)).filter
    (fun a => a.1.val + a.2.displacement ∉ cube d s)
  let f (a : (cube d s) × Port d) : Site d × Port d := (a.1.val,a.2)
  have hf : Function.Injective f := by
    intro a b h
    have hs : a.1.val = b.1.val := congrArg (fun a : Site d × Port d => a.1) h
    have hp : a.2 = b.2 := congrArg (fun a : Site d × Port d => a.2) h
    exact Prod.ext (Subtype.ext hs) hp
  have h := Finset.card_le_card_of_injOn f
    (t := badCubeSites (portWindow d) s ×ˢ (Finset.univ : Finset (Port d))) (s := S) (by
      intro a ha
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨a.1.property,fun h => ?_⟩,Finset.mem_univ _⟩
      have he : a.2.displacement ∈ portWindow d :=
        Finset.mem_image.mpr ⟨a.2,Finset.mem_univ _,rfl⟩
      have hz := h he
      rw [mem_rebaseBox] at hz
      exact (Finset.mem_filter.mp ha).2 (by simpa [f,add_comm] using hz)) hf.injOn
  have hport : Fintype.card (Port d) = 2*d := by simp [Port,Fintype.card_prod,Nat.mul_comm]
  simpa [S,exteriorPortCount,Finset.card_product,hport] using h

/-- The deterministic exterior-port contribution vanishes in the
volume limit, including all coordinate faces of the cube. -/
theorem cube_exteriorPort_fraction_tendsto_zero :
    Tendsto (fun s : ℕ => (exteriorPortCount (cube d s) : ℝ) / (cube d s).card)
      atTop (𝓝 0) := by
  have h := badCubeSites_fraction_tendsto_zero (portWindow d)
  have hb : Tendsto (fun s : ℕ => ((2*d : ℕ) : ℝ) *
      (((badCubeSites (portWindow d) s).card : ℝ) / (cube d s).card)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul ((2*d : ℕ) : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => by positivity) ?_
  intro s
  dsimp only
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_comm]
  exact_mod_cast cube_exteriorPortCount_le d s

/-- A uniform finite-volume terminal-density bound, with the expected
interior cut contribution (2dlambda) and the deterministic exterior
shell kept separate. -/
theorem cube_expected_terminal_density_le (s : ℕ) (rate : I) :
    (∫ c : CutSample (cube d s), (Fintype.card (sampleVolume (cube d s) c).Terminal : ℝ)
      ∂cutLaw (cube d s) rate) / (cube d s).card ≤
      (exteriorPortCount (cube d s) : ℝ) / (cube d s).card + (2*d : ℕ) * (rate : ℝ) := by
  rw [expected_terminal_count, add_div]
  apply add_le_add_right
  calc
    _ ≤ ((rate : ℝ) * ((cube d s).card * (2*d) : ℕ)) / (cube d s).card := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ rate.property.1
      exact_mod_cast Nat.sub_le _ _
    _ ≤ _ := by
      by_cases hs : (cube d s).card = 0
      · simp [hs]; exact mul_nonneg (by positivity) rate.property.1
      · have hpos : 0 < ((cube d s).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
        apply (div_le_iff₀ hpos).2
        push_cast
        nlinarith

end LorentzMirror.Affine
