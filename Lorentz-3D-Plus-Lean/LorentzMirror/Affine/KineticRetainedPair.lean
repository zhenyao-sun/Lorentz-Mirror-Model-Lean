import LorentzMirror.Affine.RetainedPairScale
import LorentzMirror.Affine.SliceFaceLoss

open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention CutVolume ClippedProbeScale

private theorem cell_coefficients_le {x q d c h : ℝ} (hx : 0 ≤ x)
    (hq : x+1 ≤ q) (hc : 0 < c) (hh : c ≤ h) (_hd : 0 ≤ d) :
    let C := 8+128*d^2/c^2
    8*x*(x+1)+128*d^2*x*(x+1)^3/h^2 ≤ C*q^4 ∧
    8*x+128*d^2*x*(x+1)^2/h^2 ≤ C*q^3 := by
  intro C
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hxq : x ≤ q := by linarith
  have hh0 : 0 < h := hc.trans_le hh
  have h2 : q^2 ≤ q^4 := pow_le_pow_right₀ hq1 (by decide)
  have h3 : q ≤ q^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hq1 (show 1 ≤ 3 by decide))
  constructor
  · calc
      _ ≤ 8*q*q + 128*d^2*q*q^3/c^2 := by
        apply add_le_add
        · gcongr
        · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
            |>.trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
          gcongr
      _ ≤ 8*q^4 + 128*d^2*q*q^3/c^2 := by nlinarith only [h2]
      _ = C*q^4 := by dsimp [C]; ring
  · calc
      _ ≤ 8*q + 128*d^2*q*q^2/c^2 := by
        apply add_le_add
        · gcongr
        · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
            |>.trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
          gcongr
      _ ≤ 8*q^3 + 128*d^2*q*q^2/c^2 := by linarith
      _ = C*q^3 := by dsimp [C]; ring

noncomputable def kineticFaceFactor (d K : ℕ) : ℝ :=
  2*(d : ℝ)^2 * (2*(K+3)+1 : ℕ)^d

/-- The retained report bound at exactly the kinetic box and a
quarter-box cutoff. It uses the physical line-count and expansion
tests and the shared and exterior ports on the same retained tiles. -/
theorem kineticRetained_pair_budget {n : ℕ} (p : ℝ) [NeZero (box p)]
    {V : CutVolume (n+3)} {ω : Environment (n+3)} {mark : Site (n+3) → Bool}
    (b height : ℕ) (base : Site (n+3) → Prop) (root ghost center : Site (n+3))
    (a : Fin (n+3))
    (X : PhysicalCellMeans V ω mark (box p) (physicalTileFrontier b height base {root} height))
    (s : V.PathSigns ω) (flags : V.sites → Bool) (hflags : ∀ x, flags x = mark x.val)
    (hp : 0 < p) (hp1 : p ≤ 1) (hH : 1 ≤ logDensity p)
    (hb : 3 ≤ b) (hroot : physicalTileGood b base height root) (hface : axisStep root ghost a)
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3),
      (tileParent b)^[height] x ∈ ({root} : Finset _) ∧
      z ∈ cellSites (scaledCellCorner X.origin (box p) x) (box p))
    (sliceCap : ℕ)
    (hslice : ∀ (i : physicalTileFrontier b height base {root} height) (axis tangent : Fin (n+3)),
      axis ≠ tangent → ∀ L : CellLine (n+3) (box p), L.axis = tangent →
      (Finset.univ.filter (fun k : Fin (box p) =>
        ¬ V.CompleteLine ω (X.inside i)
          (CellLine.atOffset axis (Function.update L.base tangent k)))).card ≤ sliceCap)
    (hsmall : 4*(sliceCap*(box p)^(n+1)) ≤ (box p)^(n+2))
    (c : ℝ) (hc : 0 < c) (expand : X.Expands (c * (p * (box p : ℝ))))
    (hmarks : (X.maxMarks : ℝ) ≤ 2*(p*(box p : ℝ)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (K : ℕ) (faceRoot : FacePort a (box p) → Site (n+3))
    (hfaceRoot : ∀ r, faceRoot r ∈ cellSites (scaledCellCorner X.origin (box p) center) (box p))
    (hpos : let hblank := fun x h => X.blank x.val ((hflags x).symm.trans h)
      fairProfileLaw V.sites V.cuts p (Finset.univ.map
        ((V.exposureBoxOrientation ω s).compressedFairProfile flags (V.exposureKnown ω X.core)
          (V.exposure_feasible ω s X.core flags hblank))) ≠ 0) :
    let d := (n+3 : ℕ)
    let hblank := fun x h => X.blank x.val ((hflags x).symm.trans h)
    let B := box p
    let Q := V.exposureBoxOrientation ω s
    let known := V.exposureKnown ω X.core
    let W := V.exposure_feasible ω s X.core flags hblank
    let C := V.exposureCompression ω s X.core flags hblank
    let region := faceInspectionRegion faceRoot ((K+1)*(B/4)+1)
    let η := ((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let G := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    let cA := 8+128*(d : ℝ)^2/c^2
    let cM := 2*G*(10*cA+20)
    let ℓ := kineticFaceFactor d K
    (∑ z : C.graph.AcyclicAssignments × Q.InactiveCompletions flags known,
      (Q.fairJointAtom flags known W p z).toReal *
        ((selectedSamePathPairs V (decodedFairEnvironment V ω s X.core flags hblank z)
          X.core region).card : ℝ)) / (Fintype.card (FacePort a B) : ℝ)^2 ≤
      (16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*(p*(B : ℝ)))^5 * p^2 := by
  intro d hblank B Q known W C region η G cA cM ℓ
  let S := ((B^(d-1) : ℕ) : ℝ)
  let cells := inspectionBox center (K+3)
  let L := ((cells.card*(d*B^(d-1))*(X.maxMarks+1)*(2*d) : ℕ) : ℝ)
  let x := (X.maxMarks : ℝ)
  let m := p*(B : ℝ)
  let q := 3*m
  have hm : 1 ≤ m := (one_le_pow₀ hH).trans (box_mul_bounds hp).1
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have hxm : x+1 ≤ q := by
    change x ≤ 2*m at hmarks
    dsimp [q]
    linarith
  have hS : 0 < S := by
    change (0 : ℝ) < ((B^(d-1) : ℕ) : ℝ)
    exact_mod_cast (Nat.pow_pos (a := B) (n := d-1) (NeZero.pos B))
  have hc₁ : 0 < c*m := mul_pos hc (by linarith)
  have hc₂ : c ≤ c*m := by linarith [mul_nonneg hc.le (sub_nonneg.mpr hm)]
  have hloss := retainedFaceLoss_of_slices X sliceCap hslice
  obtain ⟨hshared,houter⟩ := physicalFace_half_ports X _ hloss hsmall
  have hcover : ∀ i : physicalTileFrontier b height base {root} height, ∀ x ∈ region,
      x ∈ cellSites (X.corner i) B → i.val ∈ cells := by
    intro i z hz hi
    exact faceInspection_cells (NeZero.pos B) faceRoot X.origin center K (B/4)
      (Nat.div_le_self ..) hfaceRoot hz hi
  have hdual := physicalRetained_pair_budget b height base root ghost a X s flags hflags
    hb hroot hface volume (S/2) (by positivity) (fun i j v _ => hshared i j v)
    (fun i v _ => houter i v.1) (c*m) hc₁ expand hη region cells hcover p hpos
  let A := 8*x*(x+1)+128*(d : ℝ)^2*x*(x+1)^3/(c*m)^2
  let F := 8*x+128*(d : ℝ)^2*x*(x+1)^2/(c*m)^2
  let M := G*((10*F+20)/(S/2))
  change _ ≤ 4*((2+8*(2*d : ℕ)*A)*(2*L)+8*M*L^2) at hdual
  obtain ⟨hA,hF⟩ := cell_coefficients_le (show 0 ≤ x by dsimp [x]; positivity)
    hxm hc hc₂ (show (0 : ℝ) ≤ d by positivity)
  have hM : M ≤ cM*q^3/S := by
    have hq3 : 1 ≤ q^3 := one_le_pow₀ hq
    calc
      _ ≤ G*((10*(cA*q^3)+20*q^3)/(S/2)) := by
        dsimp only [M]
        apply mul_le_mul_of_nonneg_left _ (by dsimp [G]; positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      _ = _ := by dsimp only [cM]; ring
  have hL : L ≤ ℓ*q*S := by
    have hcnt : (cells.card : ℝ) ≤ (((2*(K+3)+1 : ℕ)^d : ℕ) : ℝ) := by
      exact_mod_cast inspectionBox_card center (K+3)
    dsimp only [L,ℓ,kineticFaceFactor,x,S] at *
    push_cast at hcnt ⊢
    calc
      _ ≤ (2*((K : ℝ)+3)+1)^d * ((d : ℝ) * (B : ℝ)^(d-1)) * q * (2*d) := by
        gcongr
      _ = _ := by ring
  rw [card_facePort]
  change _ / S^2 ≤ _
  apply (div_le_div_of_nonneg_right hdual (sq_nonneg S)).trans
  apply (retainedPair_budget_div_face_sq (A := A) (M := M) (L := L) (D := ((2*d : ℕ) : ℝ))
    (ℓ := ℓ) (q := q) (cA := cA) (cM := cM) (by dsimp [A,x]; positivity) (by dsimp [M,G,F,x]; positivity)
    (by dsimp [L]; positivity) (by positivity) hS (by dsimp [ℓ,kineticFaceFactor]; positivity)
    hq (by dsimp [cA]; positivity) (by dsimp [cM,cA,G]; positivity) hA hM hL).trans
  have hInv := inverse_kineticFace_le hp hp1 hH n
  rw [div_eq_mul_inv, ← one_div S]
  exact mul_le_mul_of_nonneg_left hInv (by dsimp [q,ℓ,cM,cA,G,kineticFaceFactor,m]; positivity)

end LorentzMirror.Affine.Raw
