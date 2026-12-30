module

public import Lorentz.RectangleElongation.Iteration
public import Lorentz.RectangleElongation.RegularCap
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical MeasureTheory Lorentz.Geometry Lorentz.ForwardPacking Lorentz.LocalCounts

private theorem exp_neg_le_one_sixteenth {x : ℝ} (h : 16 ≤ x) : Real.exp (-x) ≤ 1/16 := by
  rw [Real.exp_neg,one_div]
  have hx := Real.add_one_le_exp x
  exact inv_anti₀ (by norm_num : 0 < (16 : ℝ)) (by linarith only [h,hx])

private theorem longCount_anti_span (inside : Finset Vertex) (region : Set Point)
    (ω : Config) {small large : ℝ} (hSpan : small ≤ large) :
    longCount inside region large ω ≤ longCount inside region small ω := by
  have h : orientedWindowCount inside (spanTest region large) ω ≤
      orientedWindowCount inside (spanTest region small) ω := by
    unfold orientedWindowCount windowCount Adaptive.terminalCount
    apply Finset.card_le_card
    intro a ha
    obtain ⟨x,hx,y,hy,h⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,y,hy,hSpan.trans h⟩
  rw [orientedLongCount_eq,orientedLongCount_eq] at h
  omega

/-- The concentration cutoff and four-event budget follow from actual
regular-scale packing and fixed linear seed means. The numeric lower
thresholds are independent of the mesh once the layout constants are fixed. -/
theorem regular_rectangle_iteration (base : ProjectedBox) (advance w t r : ℝ)
    (ht : 0 < t) (hr : 0 < r) (he : 0 ≤ advance)
    (hw : w ≤ base.right-base.left) (hm : 2*(r+1) ≤ w-advance-t)
    (W : Finset Vertex) (axis : SeedData) (hUnit : axis.1.1^2+axis.1.2^2=1)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (N j u B : ℕ) (a c b : ℝ)
    (hc : 0 < c) (hb : 0 < b) (hju : j ≤ u) (hB : 0 < B)
    (hreg : RegularAt q hq a u) (hspan : 4*((2^j : ℕ) : ℝ) ≤ r)
    (hW : W ⊆ square 0 (8*(2^j*B)))
    (hInitial : c*κ q hq u ≤ ∫ ω, ((crossingStarts (boxCut W axis base)
      (LeftGate axis base) (RightGate axis base) ω).card : ℝ) ∂iidLaw q hq)
    (hSide : ∀ i < N, let L := elongationStep base advance w t r i ht hr he hw hm
      (b*κ q hq u ≤ ∫ ω, ((L.rightCrossings W axis ω).card : ℝ) ∂iidLaw q hq) ∧
      (b*κ q hq u ≤ ∫ ω, ((L.transverseCrossings W axis ω).card : ℝ) ∂iidLaw q hq)) :
    let K := κ q hq u
    let A := (Fintype.card (DyadicGrid B) : ℝ) * (2 : ℝ)^(a*((u-j : ℕ) : ℝ))
    let η := elongationFactor (b/8) (2*A+5) (finiteEnergy q).toReal
    let R := steppedBox base advance N
    49152 ≤ (c*η^N)*K → 98304 ≤ b*K → 3072 ≤ A*K →
    (c*η^N)*K ≤ ∫ ω, ((crossingStarts (boxCut W axis R)
      (LeftGate axis R) (RightGate axis R) ω).card : ℝ) ∂iidLaw q hq := by
  dsimp only
  intro hLeftBig hSideBig hLongBig
  let K := κ q hq u
  let A := (Fintype.card (DyadicGrid B) : ℝ) * (2 : ℝ)^(a*((u-j : ℕ) : ℝ))
  let M := A*K
  let D := 2*A+5
  let η := elongationFactor (b/8) D (finiteEnergy q).toReal
  let kSide : ℕ := ⌊b*K/4⌋₊
  let U : ℕ := ⌈2*M⌉₊
  have hK := one_le_κ q hq u
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; linarith
  have hFE : 0 < (finiteEnergy q).toReal := by
    unfold finiteEnergy
    have hpos := lt_min (sub_pos.mpr hq.2) (half_pos hq.1)
    rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal hpos.le]
    exact inv_pos.mpr hpos
  have hη : 0 < η := elongationFactor_pos (by linarith) hD hFE
  have hη' : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hmNon : 0 ≤ M := mul_nonneg hA hKp.le
  have hLongBig' : 3072 ≤ M := hLongBig
  have hSideBig' : 98304 ≤ b*K := hSideBig
  have hLeftBig' : 49152 ≤ (c*η^N)*K := hLeftBig
  have ⟨hU,hCap⟩ := regular_cap_rounding hA hK
  have ⟨hk₁,hk₂⟩ := floor_left_count (show 8 ≤ b*K by linarith)
  have hk : b/8*K ≤ (kSide : ℝ) := by simpa [div_mul_eq_mul_div] using hk₂
  have hk' : 2*(kSide : ℝ) ≤ b*K := by change 4*(kSide : ℝ) ≤ b*K at hk₁; linarith
  apply iterate_rectangle_mean base advance w t r ht hr he hw hm W axis hUnit q hq N K c (b/8) D M
    hKp hc (by linarith) hD hmNon kSide kSide U hU hCap hk hk hInitial
    (show 8 ≤ (c*η^N)*K by linarith)
  · intro i hi
    let L := elongationStep base advance w t r i ht hr he hw hm
    obtain ⟨hR,hV⟩ := hSide i hi
    refine ⟨hk'.trans hR,hk'.trans hV,?_⟩
    have hbase := regular_longCount_mean q hq a j u B hju hB hreg
      (boxCut W axis L.whole) Set.univ (fun v hv ↦ hW (mem_boxCut.mp hv).1)
    refine le_trans ?_ hbase
    exact integral_mono (integrable_longCount_comp _ _ _ _ Nat.cast)
      (integrable_longCount_comp _ _ _ _ Nat.cast) fun ω ↦
      Nat.cast_le.mpr (longCount_anti_span _ _ ω hspan)
  · intro i hi
    have hpow := pow_le_pow_of_le_one hη.le hη' hi.le
    have hBig : 49152 ≤ (c*η^i)*K :=
      hLeftBig'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc.le) hKp.le)
    have ⟨_,hRound⟩ := floor_left_count (show 8 ≤ (c*η^i)*K by linarith)
    let k : ℕ := ⌊(c*η^i)*K/4⌋₊
    change c*η^i*K/8 ≤ (k : ℝ) at hRound
    change Real.exp (-(4*(k : ℝ))/1536) + Real.exp (-(2*(kSide : ℝ))/1536) +
      Real.exp (-(2*(kSide : ℝ))/1536) + Real.exp (-M/192) ≤ 1/4
    have hL := exp_neg_le_one_sixteenth (show 16 ≤ 4*(k : ℝ)/1536 by linarith)
    have hS := exp_neg_le_one_sixteenth (show 16 ≤ 2*(kSide : ℝ)/1536 by linarith)
    have hM := exp_neg_le_one_sixteenth (show 16 ≤ M/192 by linarith)
    simp only [neg_div]
    linarith only [hL,hS,hM]

end Lorentz.RectangleElongation
