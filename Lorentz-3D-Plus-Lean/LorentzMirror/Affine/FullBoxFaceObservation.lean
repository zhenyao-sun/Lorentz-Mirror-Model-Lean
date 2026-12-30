import LorentzMirror.Affine.BoxFaceBoundary
import LorentzMirror.Affine.FaceFullBoxWeightedBound

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

variable {d B b top : ℕ} [NeZero B]

def fullBoxFaceFirst (hb : 0 < b) (j : BoxFaceIndex d (b^top)) :
    FullBottom b top ({0} : Finset (Site d)) :=
  ⟨(boxFaceLink j).1, (fullBox_cellIndex_iff b top hb _).mpr
    (boxFaceLink_tail_mem j (Nat.pow_pos hb))⟩

def fullBoxFaceSecond (hb : 0 < b) (j : BoxFaceIndex d (b^top)) :
    Option (FullBottom b top ({0} : Finset (Site d))) :=
  if h : (tileParent b)^[top] (boxFaceLink j).head ∈ ({0} : Finset (Site d)) then
    some ⟨(boxFaceLink j).head,h⟩
  else none

def fullBoxFaceWeight (hb : 0 < b) (hs : 3 ≤ b^d) (base : Site d → Prop)
    (j : BoxFaceIndex d (b^top)) : ℝ :=
  (b : ℝ)^((2*d+1)*max (sampledProjectionDepth hb hs base (fullBoxFaceFirst hb j))
    (((fullBoxFaceSecond hb j).map (sampledProjectionDepth hb hs base)).getD 0))

/-- On a good top the ordered face law uses the identical post-cut
weight as the physical route comparison, including the incoming links. -/
theorem fullBoxFaceWeight_eq_level (hb : 0 < b) (hs : 3 ≤ b^d) (base : Site d → Prop)
    (hgood : ∀ t ∈ ({0} : Finset (Site d)), physicalTileGood b base top t)
    (j : BoxFaceIndex d (b^top)) :
    let q := retainedProjection hb hs base {0} hgood
    let left := (q (fullBoxFaceFirst hb j)).level
    let level := if hy : (tileParent b)^[top] (boxFaceLink j).head ∈ ({0} : Finset (Site d)) then
      max left (q ⟨(boxFaceLink j).head,hy⟩).level else left
    fullBoxFaceWeight hb hs base j = (b : ℝ)^((2*d+1)*level) := by
  intro q left level
  unfold fullBoxFaceWeight fullBoxFaceSecond
  by_cases hy : (tileParent b)^[top] (boxFaceLink j).head ∈ ({0} : Finset (Site d)) <;>
    simp [hy,sampledProjectionDepth,hgood,q,left,level]

theorem fullBoxFace_lowerCellFits (hb : 0 < b) (j : BoxFaceIndex d (b^top)) (hj : j.2.val ≠ 0)
    (anchor : Site d) :
    cellSites (scaledCellCorner anchor B (boxFaceIndex d (b^top) j).1) B ⊆ cellSites anchor (B*b^top) := by
  apply boxCellSites_subset
  simpa only [boxFaceLink,hj,ite_false,boxFaceIndex,Function.Embedding.coeFn_mk] using
    boxFaceLink_tail_mem j (Nat.pow_pos hb)

variable {sites : Finset (Site d)}
variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ z c, c ∈ corners z → cellSites c B ⊆ (sampleVolume sites z.2).sites)

def signedBoxFaceCentered (anchor : Site d) (j : BoxFaceIndex d (b^top))
    (axis : Fin d) (p : I) (k : ℕ)
    (embed : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart ↪ ℕ)
    (z : FacePhysicalCoins sites) : ℝ :=
  let V := sampleVolume sites z.1.2
  let ω := profileEnvironment sites z.1.1
  let core := markedBulkCore corners inside z.1
  let S := V.signsOfCoins ω (fun q => z.2 (embed z.1.2 q.val.val.val))
  let O := V.orientationFromSigns ω core S
  let G := V.directed ω core O
  let a := increment V ω core S axis (p : ℝ)
  actualGridFlux V ω core O anchor (B : ℤ) (G.fluxWeight a (trial G a k)) (boxFaceIndex d (b^top) j) /
    ((B : ℝ)^(d-1)) - idealFaceMean p axis j.1.1 k

theorem signedBoxFaceCentered_eq_faceScore (anchor : Site d) (j : BoxFaceIndex d (b^top))
    (axis : Fin d) (p : I) (k : ℕ)
    (embed : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart ↪ ℕ)
    (hcell : cellSites (scaledCellCorner anchor B (boxFaceIndex d (b^top) j).1) B ⊆ sites)
    (z : FacePhysicalCoins sites) :
    signedBoxFaceCentered corners inside anchor j axis p k embed z =
      physicalCenteredFace corners inside
        (originalFaceRoot anchor (boxFaceIndex d (b^top) j).1 j.1.1 hcell)
        embed axis j.1.1 p k z :=
  (physicalCenteredFace_eq_gridFlux corners inside anchor (boxFaceIndex d (b^top) j).1 j.1.1 axis
    hcell embed p k z).symm

theorem signedBoxFaceCentered_exterior (anchor : Site d) (j : BoxFaceIndex d (b^top))
    (axis : Fin d) (p : I) (k : ℕ)
    (embed : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart ↪ ℕ)
    (hbox : sites = cellSites anchor (B*b^top)) (hj : j.2.val = 0 ∨ j.2.val = b^top)
    (z : FacePhysicalCoins sites) :
    signedBoxFaceCentered corners inside anchor j axis p k embed z = -idealFaceMean p axis j.1.1 k := by
  have hout : (boxFaceIndex d (b^top) j).1 ∉ cellSites (0 : Site d) (b^top) ∨
      (boxFaceIndex d (b^top) j).1 + Port.displacement ((boxFaceIndex d (b^top) j).2,true) ∉
        cellSites (0 : Site d) (b^top) := by
    rcases hj with hj | hj
    · left
      change boxRowSite j.1 j.2.val ∉ _
      rw [hj]
      exact boxRowSite_outside_lower _
    · right
      change boxRowSite j.1 j.2.val + Port.displacement (j.1.1,true) ∉ _
      rw [← boxRowSite_succ,hj]
      exact boxRowSite_outside_upper _
  unfold signedBoxFaceCentered
  dsimp only
  rw [actualGridFlux_eq_zero_outside_box _ _ _ _ anchor (NeZero.pos B) hbox _ _ hout,zero_div,zero_sub]

end
end LorentzMirror.Affine.Raw
