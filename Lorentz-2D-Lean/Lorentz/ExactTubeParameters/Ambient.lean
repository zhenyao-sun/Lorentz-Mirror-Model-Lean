module

public import Lorentz.ExactTubeParameters.Dimensions
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open Lorentz.Geometry Lorentz.RectangleElongation

theorem BoxBounds.mono {S : ProjectedBox} {B C : ℝ}
    (h : BoxBounds S B) (hBC : B ≤ C) : BoxBounds S C :=
  ⟨(neg_le_neg hBC).trans h.1,h.2.1.trans hBC,(neg_le_neg hBC).trans h.2.2.1,h.2.2.2.trans hBC⟩

theorem BoxBounds.transverse {S : ProjectedBox} {B : ℝ}
    (h : BoxBounds S B) : BoxBounds (transverseBox S) B := by
  exact ⟨h.2.2.1,h.2.2.2,neg_le_neg h.2.1,by change -S.left ≤ B; linarith only [h.1]⟩

/-- Enlarging the enumeration square does not move any of the four
physical gates once both squares contain the full projected box. -/
theorem boxCut_square_eq {axis : SeedData} {S : ProjectedBox} {B : ℝ} {r R : ℕ}
    (hUnit : axis.1.1^2+axis.1.2^2=1) (hS : BoxBounds S B)
    (hB : 0 ≤ B) (hr₀ : 2*B ≤ r) (hR : 2*B ≤ R) :
    boxCut (square 0 r) axis S = boxCut (square 0 R) axis S := by
  ext v
  simp only [mem_boxCut]
  have hmem (H : ℕ) (hH : 2*B ≤ H)
      (hl : S.left < seedLong axis v.toPoint) (hr : seedLong axis v.toPoint < S.right)
      (hb : S.bottom < seedShort axis v.toPoint) (ht : seedShort axis v.toPoint < S.top) :
      v ∈ square 0 H := by
    have hu : |seedLong axis v.toPoint| ≤ B := abs_le.mpr
      ⟨hS.1.trans hl.le,hr.le.trans hS.2.1⟩
    have hv : |seedShort axis v.toPoint| ≤ B := abs_le.mpr
      ⟨hS.2.2.1.trans hb.le,ht.le.trans hS.2.2.2⟩
    have ha : seedLong axis v.toPoint ^ 2 ≤ B^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
    have hb : seedShort axis v.toPoint ^ 2 ≤ B^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
    have hd := seedFrame_sqDist axis hUnit v.toPoint
    dsimp [Vertex.toPoint] at hd ha hb
    have hx : |(v.1 : ℝ)| ≤ 2*B := abs_le_of_sq_le_sq
      (by nlinarith only [hd,ha,hb,sq_nonneg B,sq_nonneg (v.2 : ℝ)]) (by linarith)
    have hy : |(v.2 : ℝ)| ≤ 2*B := abs_le_of_sq_le_sq
      (by nlinarith only [hd,ha,hb,sq_nonneg B,sq_nonneg (v.1 : ℝ)]) (by linarith)
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp (hx.trans hH)
    obtain ⟨hy₁,hy₂⟩ := abs_le.mp (hy.trans hH)
    apply (mem_square _ _ _).mpr
    simp only [Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add]
    exact ⟨by exact_mod_cast hx₁,by exact_mod_cast hx₂,by exact_mod_cast hy₁,by exact_mod_cast hy₂⟩
  exact ⟨fun ⟨_,hl,hr,hb,ht⟩ ↦ ⟨hmem R hR hl hr hb ht,hl,hr,hb,ht⟩,
    fun ⟨_,hl,hr,hb,ht⟩ ↦ ⟨hmem r hr₀ hl hr hb ht,hl,hr,hb,ht⟩⟩

/-- The source and target bounds discharge the rounded-placement
ambient equality uniformly over every feasible lattice translation. -/
theorem ambient_of_placement_bounds (axis : SeedData) (hUnit : axis.1.1^2+axis.1.2^2=1)
    (S T : ProjectedBox) (B C : ℝ) (hC : 0 ≤ C) (r : ℕ)
    (hR : 4*B+2*C ≤ r) (hS : BoxBounds S B) (hT : BoxBounds T C)
    (hWidth : T.left ≤ T.right) (v : Vertex) (hFits : placementFits (shiftedBox axis v S) T) :
    boxCut (square 0 r) axis (shiftedBox axis v S) =
      boxCut (square v r) axis (shiftedBox axis v S) :=
  translated_cut_eq_of_bounds axis hUnit S T B C hC v r hR hS
    ⟨hWidth.trans hT.2.1,hT.1.trans hWidth,hT.2.2.1,hT.2.2.2⟩ hFits

/-- A common origin square encloses all the right and transverse work
boxes. The constants include the physical one-step guards. -/
theorem placed_work_bounds (S : ProjectedBox) (H : ℝ) (hH : 0 ≤ H)
    (hS : BoxBounds S H) (hTall : 0 ≤ boxHeight S)
    (hGap : 0 ≤ boxWidth S-boxHeight S) (N : ℕ) :
    let gap := boxWidth S-boxHeight S
    let base : ProjectedBox := ⟨S.left,S.right,S.bottom-2,S.top+2⟩
    let C := 10*((N : ℝ)+2)*(H+1)
    BoxBounds (steppedBox base (gap/4) N) C ∧
      ∀ i < N, BoxBounds (placedRightTarget S i) C ∧ BoxBounds (placedTransverseTarget S i) C := by
  let gap := boxWidth S-boxHeight S
  let a := gap/4
  let base : ProjectedBox := ⟨S.left,S.right,S.bottom-2,S.top+2⟩
  let C := 10*((N : ℝ)+2)*(H+1)
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hGap' : 0 ≤ gap := hGap
  have ha : 0 ≤ a := div_nonneg hGap' (by norm_num)
  have hgapUpper : gap ≤ 2*H := by
    dsimp [gap,boxWidth,boxHeight] at *
    linarith only [hS.1,hS.2.1,hTall]
  have haUpper : a ≤ H := by dsimp [a]; linarith only [hgapUpper,hH]
  have hp : 0 ≤ H*(N : ℝ) := mul_nonneg hH hN
  have hwUpper : boxWidth S ≤ 2*H := by
    dsimp [boxWidth]
    linarith only [hS.1,hS.2.1]
  have htUpper : boxHeight S ≤ 2*H := by
    dsimp [boxHeight]
    linarith only [hS.2.2.1,hS.2.2.2]
  have hWidth : S.left ≤ S.right := by unfold boxWidth boxHeight at *; linarith only [hGap,hTall]
  have sweep (i : ℕ) (hi : i ≤ N) :
      0 ≤ a*(i : ℝ) ∧ a*(i : ℝ) ≤ H*(N : ℝ) :=
    ⟨mul_nonneg ha (Nat.cast_nonneg _),mul_le_mul haUpper (Nat.cast_le.mpr hi) (Nat.cast_nonneg _) hH⟩
  have edge (i : ℕ) (hi : i ≤ N) :
      BoxBounds (steppedBox base a i) C := by
    have hn : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
    have hs := (sweep i hi).2
    dsimp [BoxBounds,steppedBox,base,C]
    exact ⟨by nlinarith only [hS.1,hN,hH,hp],by nlinarith only [hS.2.1,hs,hN,hH,hp],
      by nlinarith only [hS.2.2.1,hn,hN,hH,hp],by nlinarith only [hS.2.2.2,hn,hN,hH,hp]⟩
  refine ⟨edge N le_rfl,fun i hi ↦ ?_⟩
  have hi' : i+1 ≤ N := hi
  have hi₀ : (i : ℝ) ≤ N := Nat.cast_le.mpr hi.le
  have hi₁ : ((i+1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hi'
  have hs₀ := sweep i hi.le
  have hs₁ := sweep (i+1) hi'
  dsimp [a,gap,boxWidth,boxHeight] at hs₀ hs₁
  have hrightLow : -H ≤ S.right := hS.1.trans hWidth
  have hWidth' : S.right-S.left ≤ 2*H := hwUpper
  have hHeight' : S.top-S.bottom ≤ 2*H := htUpper
  have hWidth₀ : 0 ≤ S.right-S.left := sub_nonneg.mpr hWidth
  constructor
  · dsimp [BoxBounds,placedRightTarget,steppedBox,base,C]
    exact ⟨by nlinarith only [hrightLow,hs₁.1,hWidth',hN,hH,hp],
      by nlinarith only [hS.2.1,hs₁.2,hN,hH,hp],
      by nlinarith only [hS.2.2.1,hi₀,hN,hH,hp],
      by nlinarith only [hS.2.2.2,hi₀,hN,hH,hp]⟩
  · dsimp [BoxBounds,placedTransverseTarget,steppedBox,base,C]
    exact ⟨by nlinarith only [hrightLow,hs₀.1,hs₁.1,hWidth',hHeight',hN,hH,hp],
      by nlinarith only [hS.2.1,hs₀.2,hs₁.2,hWidth₀,hHeight',hN,hH,hp],
      by nlinarith only [hS.2.2.1,hi₁,hN,hH,hp],
      by nlinarith only [hS.2.2.2,hi₁,hN,hH,hp]⟩

end Lorentz.ExactTubeParameters
