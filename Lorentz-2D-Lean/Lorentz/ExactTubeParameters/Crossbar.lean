module

public import Lorentz.ExactTubeParameters.RankTail
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open MeasureTheory Lorentz.Geometry Lorentz.RectangleElongation Lorentz.RankedSeedBridge Lorentz.PackingExits

def crossbarMesh (u : ℕ) : ℤ := 2^(u-15)

noncomputable def crossbarBoxFor (m : ℤ) : ProjectedBox :=
  ⟨-90*(m : ℝ)-1/2,90*(m : ℝ)+1/2,87*(m : ℝ)-1/2,89*(m : ℝ)+1/2⟩

noncomputable def crossbarBox (u : ℕ) : ProjectedBox := crossbarBoxFor (crossbarMesh u)

theorem crossbar_mesh_scale {u : ℕ} (hu : 15 ≤ u) : (crossbarMesh u : ℝ)*32768 = scale u := by
  have h := scale_deficit hu
  norm_num [scale] at h
  simpa only [crossbarMesh,Int.cast_pow,Int.cast_ofNat,scale] using h

theorem crossbar_box_size {u : ℕ} (hu : 15 ≤ u) :
    BoxBounds (crossbarBox u) (100*scale u) ∧
      (1/100000000 : ℝ)*scale u ≤ boxWidth (crossbarBox u) ∧
      boxWidth (crossbarBox u) ≤ 100*scale u ∧
      scale u/32768 ≤ boxHeight (crossbarBox u) := by
  have hs := crossbar_mesh_scale hu
  have hp := scale_one_le u
  unfold crossbarBox crossbarBoxFor boxWidth boxHeight BoxBounds
  dsimp only
  exact ⟨⟨by linarith only [hs,hp],by linarith only [hs,hp],
    by linarith only [hs,hp],by linarith only [hs,hp]⟩,
    by linarith only [hs,hp],by linarith only [hs,hp],by linarith only [hs,hp]⟩

/-- The crossbar and the rank strip share one actual axial seed and one
set of uniform constants. Their bounds are for the exact half-edge cuts. -/
theorem exists_common_axial_destination_supply
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ (out threshold : ℝ) (R : ℕ), 0 < out ∧ 0 < threshold ∧ 0 < R ∧
      ∀ (u : ℕ) (m α : ℝ), 0 ≤ m → m ≤ 1 → 1/2 ≤ α → α ≤ 1 →
        α^2+(m*α)^2=1 → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
        TiltedSeedInput q hq u c d m α →
        (out*κ q hq u ≤ boxMean q hq (square 0 (R*2^u)) axialDirection (crossbarBox u)) ∧
        (out*κ q hq u ≤ boxMean q hq (square 0 (R*2^u)) axialDirection (canonicalRankBox u)) := by
  obtain ⟨out,L,R,ho,hL,hR,hA⟩ := exists_axial_destination_mean q hq c d hc hd
  let L' := 723*(1+(smallPackingCap : ℝ))*scale 27+1
  let cut := max L L'
  refine ⟨out,cut,R,ho,hL.trans_le (le_max_left _ _),hR,?_⟩
  intro u m α hm hm₁ hα hα₁ hUnit hReg hLarge S
  have hu := fine_index_of_kappa q hq u 27 ((le_max_right _ _).trans hLarge)
  have h := hA u m α hu hm hm₁ hα hα₁ hUnit hReg ((le_max_left _ _).trans hLarge) S
  have hDst (T : ProjectedBox) (hB : BoxBounds T (100*scale u))
      (hl : (1/100000000 : ℝ)*scale u ≤ boxWidth T) (hw : boxWidth T ≤ 100*scale u)
      (hh : scale u/32768 ≤ boxHeight T) :
      out*κ q hq u ≤ boxMean q hq (square 0 (R*2^u)) axialDirection T := by
    have ht := h T hB (by linarith only [hl]) hw hh axialDirection (Or.inl rfl) 0
    rwa [shiftedBox_zero] at ht
  obtain ⟨hB,hl,hw,hh⟩ := crossbar_box_size (by omega : 15 ≤ u)
  refine ⟨hDst _ hB hl hw hh,hDst _ ?_ ?_ ?_ ?_⟩
  all_goals obtain ⟨hW,hH,hB'⟩ := canonical_rank_box_size (by omega : 5 ≤ u)
  · exact hB'.mono (by linarith only [scale_pos u])
  · linarith only [hW,scale_pos u]
  · linarith only [hW,scale_one_le u]
  · linarith only [hH,scale_pos u]

end Lorentz.ExactTubeParameters
