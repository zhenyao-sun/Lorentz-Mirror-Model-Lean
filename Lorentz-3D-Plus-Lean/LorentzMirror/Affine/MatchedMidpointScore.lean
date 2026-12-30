import LorentzMirror.Affine.MatchedDecoratedScore
import LorentzMirror.Affine.PhysicalFaceDepth
import LorentzMirror.Affine.PhysicalChildLength

open scoped Classical unitInterval BigOperators

namespace LorentzMirror.Affine.Raw

open Moments DirectedNetwork Affine.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (s : V.PathSigns ω) (p : I) (axis : Fin d)

local notation "O" => V.orientationFromSigns ω core s
local notation "N" => V.directed ω core (O)
local notation "a" => increment V ω core s axis (p : ℝ)

private theorem midpoint_displacement (x : Site d) (normal axis : Fin d) (l r : ℕ) :
    (midpointRay x normal true r axis : ℝ) - midpointRay x normal false l axis =
      ((l : ℝ) + 1 + r) * portCoordinate axis (normal,true) := by
  by_cases h : axis = normal
  · subst axis
    simp [midpointRay_normal,portCoordinate,Port.displacement]
    ring
  · simp [midpointRay_tangent x normal axis h,portCoordinate,Port.displacement,h]

private theorem signedMidpointLength (x : Site d) (normal : Fin d) (l r : ℕ) (b : Bool) :
    (midpointRay x normal b r axis : ℝ) - midpointRay x normal (!b) l axis =
      ((l : ℝ) + 1 + r) * portCoordinate axis (normal,b) := by
  cases b with
  | true => exact midpoint_displacement x normal axis l r
  | false =>
    rw [show (!false) = true from rfl]
    have h := midpoint_displacement x normal axis r l
    have he : portCoordinate axis (normal,false) = -portCoordinate axis (normal,true) := by
      simp [portCoordinate,Port.displacement]
      split <;> norm_num
    rw [he]
    linarith only [h]

/-- A central crossing with its two certified endpoint marks uses the
matched head score. The sign is the direction of that very crossing,
and the length is the actual common two-half geometric length. -/
theorem bondScore_matched_midpoint
    (x : Site d) (normal : Fin d) (l r : ℕ) (b : Bool)
    (z : Crossing V ω core (O)) (left right : V.PortAt) (y : V.Interior ω core)
    (hl : left.1.val = midpointRay x normal (!b) l)
    (hr : right.1.val = midpointRay x normal b r)
    (htail : z.1.val.val.val.val = .inl left)
    (hhead : (V.reverseJump ω core z.1.val.val).val.val = .inl right)
    (hy : y.val = right.1)
    (hs : crossingSign V ω core (O) z = if b then 1 else -1)
    (n K : ℕ) (hK : K ≤ n+1) (t : IdealDecoratedTree d n)
    (hm : MatchedDecorated (N) (a) p axis n y (some (normal,b)) t) :
    bondScore V ω core (O) ((N).fluxWeight (a) (trial (N) (a) K)) (positiveBond V ω core (O) z) =
      (if b then 1 else -1) * (idealMidpointLength p l r * portCoordinate axis (normal,b) / 2 +
        idealDecoratedCorrector p axis n K hK (some (normal,b)) t) := by
  have hgood : (N).head z.1.val = .inl y := by
    change V.activeTail ω core (V.reverseJump ω core z.1.val.val) = _
    have he : V.tail ω core (V.reverseJump ω core z.1.val.val) = .inl y.val :=
      (congrArg V.endpoint hhead).trans (congrArg Sum.inl hy.symm)
    unfold Moments.CutVolume.activeTail
    split
    · rename_i q hq
      exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (hq.symm.trans he)))
    · rename_i q hq
      have hn : (Sum.inr q : V.Vertex) = .inl y.val := hq.symm.trans he
      cases hn
  have hinc : a z.1.val = idealMidpointLength p l r * portCoordinate axis (normal,b) := by
    change (p : ℝ) * V.displacement ω core (O) axis z.1.val = _
    rw [displacement_of_site_darts V ω core (O) z.1.val left right htail hhead,
      hl,hr,signedMidpointLength]
    unfold idealMidpointLength kineticLength
    ring
  rw [bondScore_of_crossing,hs]
  exact crossingScore_eq_decorated_of_matched (N) (a) p axis n K hK y (normal,b) t hm z.1.val
    hgood _ _ hinc

end LorentzMirror.Affine.Raw

namespace LorentzMirror.Affine

open MeasureTheory ProbabilityTheory
open scoped Classical

/-- The signed midpoint observation evaluated on the actual ideal
decorated head, including its finite-depth forward corrector. -/
noncomputable def idealDecoratedMidpointScore {d : ℕ} (p : I) (axis normal : Fin d)
    (b : Bool) (n K : ℕ) (hK : K ≤ n+1) (l r : ℕ) (t : IdealDecoratedTree d n) : ℝ :=
  (if b then 1 else -1) * (idealMidpointLength p l r * portCoordinate axis (normal,b) / 2 +
    idealDecoratedCorrector p axis n K hK (some (normal,b)) t)

theorem idealDecoratedMidpointScore_mean {d : ℕ} {p : I} (hp : 0 < (p : ℝ))
    (axis normal : Fin d) (b : Bool) (n K : ℕ) (hK : K ≤ n+1) :
    (∫ l, ∫ r, ∫ t, idealDecoratedMidpointScore p axis normal b n K hK l r t ∂idealDecoratedLaw d p n
      ∂geometricMeasure p ∂geometricMeasure p) =
      if axis = normal then 1 - (p : ℝ) / 2 +
        ∑ j ∈ Finset.range K, (1 / (2 * (d : ℝ) - 1))^(j+1) else 0 := by
  have hc := (idealDecoratedCorrector_memLp hp axis n K hK (some (normal,b))).integrable (by norm_num)
  have he (l r : ℕ) :
      (∫ t, idealDecoratedMidpointScore p axis normal b n K hK l r t ∂idealDecoratedLaw d p n) =
        (if b then 1 else -1) * (idealMidpointLength p l r * portCoordinate axis (normal,b) / 2 +
          idealMeanTrial axis (normal,b) K) := by
    unfold idealDecoratedMidpointScore
    rw [integral_const_mul,integral_add (integrable_const _) hc,idealDecoratedCorrector_mean hp]
    simp [measureReal_def]
  simp_rw [he]
  exact idealMidpointScore_mean p hp axis normal b K

end LorentzMirror.Affine
