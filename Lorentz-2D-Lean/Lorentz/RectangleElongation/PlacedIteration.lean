module

public import Lorentz.RectangleElongation.RegularIteration
public import Lorentz.RectangleElongation.SeedPlacement
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical MeasureTheory Lorentz.Geometry Lorentz.LocalCounts Lorentz.ForwardPacking

/-- Rounded seed copies supply the two side means of every step from
the same physical seed. Right arms use the reverse orientation, while
the transverse arms use the checked quarter-turn law. -/
theorem layout_side_means_of_seed (D : Layout) (W : Finset Vertex) (radius : ℕ)
    (axis : SeedData) (hUnit : axis.1.1^2+axis.1.2^2=1) (S : ProjectedBox)
    (hRW : D.rightSeed.right-D.rightSeed.left+4 ≤ S.right-S.left)
    (hRH : S.top-S.bottom+4 ≤ D.rightSeed.top-D.rightSeed.bottom)
    (hRG : D.rightSeed.left+1 < D.rightSeed.right)
    (hVW : D.transverse.top-D.transverse.bottom+4 ≤ S.right-S.left)
    (hVH : S.top-S.bottom+4 ≤ D.transverse.right-D.transverse.left)
    (hVG : D.transverse.bottom+1 < D.transverse.top)
    (hAmbientR : ∀ c, let S' := shiftedBox axis c S
      S'.left ≤ D.rightSeed.left → D.rightSeed.right ≤ S'.right →
      D.rightSeed.bottom ≤ S'.bottom → S'.top ≤ D.rightSeed.top →
      boxCut W axis S' = boxCut (square c radius) axis S')
    (hAmbientV : ∀ c, let S' := shiftedBox (rotateSeed axis) c S
      let T := transverseBox D.transverse
      S'.left ≤ T.left → T.right ≤ S'.right → T.bottom ≤ S'.bottom → S'.top ≤ T.top →
      boxCut W (rotateSeed axis) S' = boxCut (square c radius) (rotateSeed axis) S')
    (q : ℝ) (hq : 0 < q ∧ q < 1) (K : ℝ)
    (hMean : K ≤ ∫ ω, ((crossingStarts (boxCut (square 0 radius) axis S)
      (LeftGate axis S) (RightGate axis S) ω).card : ℝ) ∂iidLaw q hq) :
    (K ≤ ∫ ω, ((D.rightCrossings W axis ω).card : ℝ) ∂iidLaw q hq) ∧
      (K ≤ ∫ ω, ((D.transverseCrossings W axis ω).card : ℝ) ∂iidLaw q hq) := by
  constructor
  · have h := hMean.trans (mean_seed_placed W radius axis S D.rightSeed hUnit hRW hRH hRG hAmbientR q hq)
    exact h.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦
      congrArg (fun n : ℕ ↦ (n : ℝ)) (crossingStarts_reverse_card _ _ _ ω)))
  · have hu : (rotateSeed axis).1.1^2+(rotateSeed axis).1.2^2=1 := by
      dsimp [rotateSeed]
      nlinarith only [hUnit]
    have hh : S.top-S.bottom+4 ≤
        (transverseBox D.transverse).top-(transverseBox D.transverse).bottom := by
      dsimp [transverseBox]
      linarith only [hVH]
    have h := hMean.trans_eq (mean_projected_rotate radius axis S q hq).symm
    have h' := h.trans (mean_seed_placed W radius (rotateSeed axis) S (transverseBox D.transverse)
      hu hVW hh hVG hAmbientV q hq)
    exact h'.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦
      congrArg (fun n : ℕ ↦ (n : ℝ)) (transverse_projected_card W axis D.transverse ω).symm))

/-- A concrete scale-independent choice of elongation proportions. The
source gap absorbs the lattice guard margins over all fixed steps. -/
theorem elongation_dimensions (S : ProjectedBox) (N : ℕ)
    (hHeight : 1 < S.top-S.bottom)
    (hGap : 20+4*(N : ℝ) ≤ (S.right-S.left)-(S.top-S.bottom)) :
    let gap := (S.right-S.left)-(S.top-S.bottom)
    let advance := gap/4
    let w := S.right-S.left-4
    let t := S.top-S.bottom+4
    let r := gap/8
    let base : ProjectedBox := ⟨S.left,S.right,S.bottom-2,S.top+2⟩
    ∃ (ht : 0 < t) (hr : 0 < r) (he : 0 ≤ advance)
      (hw : w ≤ base.right-base.left) (hm : 2*(r+1) ≤ w-advance-t),
      ∀ i < N, let D := elongationStep base advance w t r i ht hr he hw hm
      (D.rightSeed.right-D.rightSeed.left+4 ≤ S.right-S.left) ∧
      (S.top-S.bottom+4 ≤ D.rightSeed.top-D.rightSeed.bottom) ∧
      (D.rightSeed.left+1 < D.rightSeed.right) ∧
      (D.transverse.top-D.transverse.bottom+4 ≤ S.right-S.left) ∧
      (S.top-S.bottom+4 ≤ D.transverse.right-D.transverse.left) ∧
      (D.transverse.bottom+1 < D.transverse.top) := by
  let gap := (S.right-S.left)-(S.top-S.bottom)
  let advance := gap/4
  let w := S.right-S.left-4
  let t := S.top-S.bottom+4
  let r := gap/8
  let base : ProjectedBox := ⟨S.left,S.right,S.bottom-2,S.top+2⟩
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hGap' : 20+4*(N : ℝ) ≤ gap := hGap
  have ht : 0 < t := by dsimp [t]; linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have he : 0 ≤ advance := by dsimp [advance]; linarith
  have hw : w ≤ base.right-base.left := by dsimp [w,base]; linarith
  have hm : 2*(r+1) ≤ w-advance-t := by dsimp [r,w,advance,t,gap] at *; linarith
  refine ⟨ht,hr,he,hw,hm,fun i hi ↦ ?_⟩
  have hiR : (i : ℝ)+1 ≤ N := by exact_mod_cast (show i+1 ≤ N from hi)
  have hi₀ : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  dsimp [elongationStep,Layout.rightSeed,Layout.rightStop,Layout.transverse,steppedBox,base,t,w,advance,r,gap]
  push_cast
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩


noncomputable def placedRightTarget (S : ProjectedBox) (i : ℕ) : ProjectedBox :=
  let gap := (S.right-S.left)-(S.top-S.bottom)
  let base : ProjectedBox := ⟨S.left,S.right,S.bottom-2,S.top+2⟩
  let whole := steppedBox base (gap/4) (i+1)
  let prev := steppedBox base (gap/4) i
  ⟨whole.right-(S.right-S.left-4),whole.right,prev.bottom,prev.top⟩

noncomputable def placedTransverseTarget (S : ProjectedBox) (i : ℕ) : ProjectedBox :=
  let gap := (S.right-S.left)-(S.top-S.bottom)
  let base : ProjectedBox := ⟨S.left,S.right,S.bottom-2,S.top+2⟩
  let whole := steppedBox base (gap/4) (i+1)
  let prev := steppedBox base (gap/4) i
  let start := whole.right-(S.right-S.left-4)
  let center := (prev.right+start)/2
  let width := S.top-S.bottom+4
  ⟨center-width/2,center+width/2,whole.bottom,whole.top⟩

def placementFits (S T : ProjectedBox) : Prop :=
  S.left ≤ T.left ∧ T.right ≤ S.right ∧ T.bottom ≤ S.bottom ∧ S.top ≤ T.top

/-- One original seed supplies the entire fixed iteration and the
translated destination. The hypotheses on ambient cuts say exactly
that the selected seed copies have room in the physical work windows. -/
theorem mean_target_of_regular_seed (S T : ProjectedBox) (N : ℕ)
    (hHeight : 1 < S.top-S.bottom)
    (hGap : 20+4*(N : ℝ) ≤ (S.right-S.left)-(S.top-S.bottom))
    (axis : SeedData) (hUnit : axis.1.1^2+axis.1.2^2=1)
    (radius : ℕ) (W : Finset Vertex)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (j u B : ℕ) (a c : ℝ)
    (hc : 0 < c) (hju : j ≤ u) (hB : 0 < B) (hreg : RegularAt q hq a u)
    (hspan : 4*((2^j : ℕ) : ℝ) ≤ ((S.right-S.left)-(S.top-S.bottom))/8)
    (hRadius : radius ≤ 8*(2^j*B))
    (hInitial : c*κ q hq u ≤ ∫ ω, ((crossingStarts (boxCut (square 0 radius) axis S)
      (LeftGate axis S) (RightGate axis S) ω).card : ℝ) ∂iidLaw q hq)
    (hAmbientR : ∀ i < N, ∀ v : Vertex, let S' := shiftedBox axis v S
      placementFits S' (placedRightTarget S i) →
      boxCut (square 0 radius) axis S' = boxCut (square v radius) axis S')
    (hAmbientV : ∀ i < N, ∀ v : Vertex, let S' := shiftedBox (rotateSeed axis) v S
      placementFits S' (transverseBox (placedTransverseTarget S i)) →
      boxCut (square 0 radius) (rotateSeed axis) S' = boxCut (square v radius) (rotateSeed axis) S')
    (hTargetWidth : T.left+1 < T.right)
    (hTargetFitW : T.right-T.left+4 ≤
      S.right + (((S.right-S.left)-(S.top-S.bottom))/4)*N-S.left)
    (hTargetFitH : S.top-S.bottom+4+4*N+4 ≤ T.top-T.bottom)
    (hTargetAmbient : ∀ v,
      let seed : ProjectedBox := ⟨S.left,S.right,S.bottom-2,S.top+2⟩
      let advance := ((S.right-S.left)-(S.top-S.bottom))/4
      let R := shiftedBox axis v (steppedBox seed advance N)
      R.left ≤ T.left → T.right ≤ R.right → T.bottom ≤ R.bottom → R.top ≤ T.top →
      boxCut W axis R = boxCut (square v radius) axis R) :
    let K := κ q hq u
    let A := (Fintype.card (DyadicGrid B) : ℝ) * (2 : ℝ)^(a*((u-j : ℕ) : ℝ))
    let η := elongationFactor (c/8) (2*A+5) (finiteEnergy q).toReal
    49152 ≤ (c*η^N)*K → 98304 ≤ c*K → 3072 ≤ A*K →
    (c*η^N)*K ≤ ∫ ω, ((crossingStarts (boxCut W axis T)
      (LeftGate axis T) (RightGate axis T) ω).card : ℝ) ∂iidLaw q hq := by
  dsimp only
  intro hLeftBig hSideBig hLongBig
  let gap := (S.right-S.left)-(S.top-S.bottom)
  let advance := gap/4
  let w := S.right-S.left-4
  let t := S.top-S.bottom+4
  let r := gap/8
  let base : ProjectedBox := ⟨S.left,S.right,S.bottom-2,S.top+2⟩
  obtain ⟨ht,hr,he,hw,hm,hDims⟩ := elongation_dimensions S N hHeight hGap
  have hInit := hInitial.trans (mean_projected_shorten_widen (square 0 radius) axis S base hUnit
    le_rfl le_rfl (by dsimp [base]; linarith) (by dsimp [base]; linarith)
    (by dsimp [base]; linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]) q hq)
  have hSides (i : ℕ) (hi : i < N) :
      let L := elongationStep base advance w t r i ht hr he hw hm
      (c*κ q hq u ≤ ∫ ω, ((L.rightCrossings (square 0 radius) axis ω).card : ℝ) ∂iidLaw q hq) ∧
      (c*κ q hq u ≤ ∫ ω, ((L.transverseCrossings (square 0 radius) axis ω).card : ℝ) ∂iidLaw q hq) := by
    obtain ⟨hRW,hRH,hRG,hVW,hVH,hVG⟩ := hDims i hi
    exact layout_side_means_of_seed _ _ radius axis hUnit S hRW hRH hRG hVW hVH hVG
      (fun v hl hr hb ht ↦ hAmbientR i hi v ⟨hl,hr,hb,ht⟩)
      (fun v hl hr hb ht ↦ hAmbientV i hi v ⟨hl,hr,hb,ht⟩) q hq _ hInitial
  have hIter := regular_rectangle_iteration base advance w t r ht hr he hw hm
    (square 0 radius) axis hUnit q hq N j u B a c c hc hc hju hB hreg hspan
    (square_mono 0 hRadius) hInit hSides hLeftBig hSideBig hLongBig
  let R := steppedBox base advance N
  refine hIter.trans (mean_seed_placed W radius axis R T hUnit hTargetFitW ?_ hTargetWidth hTargetAmbient q hq)
  rw [show R.top-R.bottom = base.top-base.bottom+4*N from steppedBox_height base advance N]
  dsimp [base]
  linarith only [hTargetFitH]


/-- A uniform aspect gap and target width give one fixed step count.
The four-unit allowance is the actual final lattice-placement margin. -/
theorem fixed_steps_reach_placed_target (δ L : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (scale : ℝ) (S T : ProjectedBox), 1 ≤ scale → S.left ≤ S.right →
      δ*scale ≤ (S.right-S.left)-(S.top-S.bottom) → T.right-T.left ≤ L*scale →
      T.right-T.left+4 ≤ S.right + (((S.right-S.left)-(S.top-S.bottom))/4)*N-S.left := by
  let N := ⌈4*(L+4)/δ⌉₊
  refine ⟨N,fun scale S T hScale hS hGap hT ↦ ?_⟩
  have hCeil : 4*(L+4)/δ ≤ (N : ℝ) := Nat.le_ceil _
  have hN := (div_le_iff₀ hδ).mp hCeil
  have hScale' : 0 ≤ scale := zero_le_one.trans hScale
  have h₁ := mul_le_mul_of_nonneg_right hN hScale'
  have h₂ := mul_le_mul_of_nonneg_right hGap (Nat.cast_nonneg N)
  nlinarith only [h₁,h₂,hS,hT,hScale]

end Lorentz.RectangleElongation
