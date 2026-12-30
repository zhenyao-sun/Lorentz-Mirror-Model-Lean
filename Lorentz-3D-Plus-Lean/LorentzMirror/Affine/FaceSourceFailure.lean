import LorentzMirror.Affine.FaceGeometricComparison
import LorentzMirror.Affine.FullBoxFaceFailures
import LorentzMirror.Affine.FullBoxOriginalKineticPair

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

/-- The interior geometric face failure bound, on the very experiment
used by the chronological matching theorem. The terms respectively
come from the diagonal, raw scan and cuts, forced local defects,
and the annealed physical cross-window pair count. -/
theorem fullBox_faceReplayFailure_quarter_le {n b top : ℕ}
    (anchor center : Site (n+3)) (p rate : I) [NeZero (box (p : ℝ))]
    (hp : 0 < (p : ℝ)) (hp8 : (p : ℝ) ≤ 1/8) (hH : 3 ≤ logDensity (p : ℝ))
    (a : Fin (n+3)) (hb : 3 ≤ b) (htop : 0 < top)
    (L sliceCap M K : ℕ) (c κ ζ : ℝ) (hc : 0 < c)
    (hK : sliceCap < box (p : ℝ))
    (hs : 2 * ((n+3 : ℕ) : ℝ) < c*((p : ℝ)*(box (p : ℝ) : ℝ)))
    (hmarks : (L : ℝ) ≤ 2*((p : ℝ)*(box (p : ℝ) : ℝ)))
    (hsmall : 4*(sliceCap*(box (p : ℝ))^(n+1)) ≤ (box (p : ℝ))^(n+2))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (hslice : (sliceCap : ℝ) ≤ ζ * box (p : ℝ))
    (hκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (w : FullBoxWitnessBound anchor (box (p : ℝ)) b top p L sliceCap M
      (c*((p : ℝ)*(box (p : ℝ) : ℝ))) (ENNReal.ofReal (Real.exp (-κ))))
    [MeasurableSpace (FacePort a (box (p : ℝ)))]
    [MeasurableSingletonClass (FacePort a (box (p : ℝ)))]
    (hcell : cellSites (scaledCellCorner anchor (box (p : ℝ)) center) (box (p : ℝ)) ⊆
      cellSites anchor (box (p : ℝ)*b^top))
    (hshell : ∀ u v : FacePort a (box (p : ℝ)),
      HasShell (cellSites anchor (box (p : ℝ)*b^top))
        (inspectionRegion (originalFaceRoot anchor center a hcell u).val
          (originalFaceRoot anchor center a hcell v).val ((K+1)*(box (p : ℝ)/4)+1))) :
    let d := n+3
    let B := box (p : ℝ)
    let cutoff := B/4
    let radius := (K+1)*cutoff+1
    let sites := cellSites anchor (B*b^top)
    let R := FacePort a B
    let root := originalFaceRoot anchor center a hcell
    let base := sampledCellBase sites anchor B L sliceCap M (c*((p : ℝ)*(B : ℝ))) true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor (by omega : 0 < b) (base z)
    let μ := (faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))
    let G := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt
      (((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))))+1)^2
    let cA := 8+128*(d : ℝ)^2/c^2
    let cM := 2*G*(10*cA+20)
    let ℓ := kineticFaceFactor d K
    let hc₀ := (kinetic_quarter_bounds hp hp8 (by linarith)).1
    ∃ cells : Finset (Site d),
      (∀ x ∈ faceInspectionRegion (fun j => (root j).val) radius, ∃ j ∈ cells, x ∈ cellSites j B) ∧
      μ.real (faceReplayFailure corners inside cells root a cutoff K hc₀) ≤
        ((B : ℝ)^(d-1))⁻¹ + (40+32*(d : ℝ)) * (2*(d : ℝ)+1)^(2*K) * (p : ℝ) +
        ((2*(2*radius+1)^d : ℕ) : ℝ) * (2*d : ℕ) * (rate : ℝ) +
        (1+(2*(d : ℝ)-1)^(2*K+2)) *
          ((2 * ((2*d+1)^K : ℕ) / ((B : ℝ)^(d-1))) *
            (((2*(K+3)+1)^d : ℕ) * ((2*(d : ℝ)*ζ + 2*Real.exp (-κ)/(p : ℝ)) * ((p : ℝ)*(B : ℝ)^d)))) +
        (((2*d+1)^K : ℕ) : ℝ)^2 *
          ((16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*((p : ℝ)*(B : ℝ)))^5*(p : ℝ)^2) := by
  intro d B cutoff radius sites R root base corners inside μ G cA cM ℓ hc₀
  have hNonempty : Nonempty R := Fintype.card_pos_iff.mp (by
    change 0 < Fintype.card (FacePort a B)
    rw [card_facePort]
    exact Nat.pow_pos (NeZero.pos B))
  let r (j : R) := (root j).val
  let plane := scaledCellCorner anchor B center a + (B : ℤ)-1
  have hgeom (j : R) := Affine.CutVolume.geometricFaceBond_root_geometry
    (sampleVolume sites (fun _ => false)) anchor center a hcell j
  have hroot (j : R) : r j ∈ cellSites (scaledCellCorner anchor B center) B := (hgeom j).1
  have hplane (j : R) : r j a = plane := (hgeom j).2
  have hinj : Function.Injective r := originalFaceRoot_injective anchor center a hcell
  have hint : faceInspectionRegion r radius ⊆ sites := by
    intro x hx
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
    exact (hshell j j).1 (Finset.mem_union.mpr (Or.inl hj))
  obtain ⟨window,hcover,hloc⟩ := fullBox_face_local_sameRoot_le_of_witness (R := R)
    (by omega : 2 ≤ n+3) ⟨a⟩ anchor center p rate hp htop (by omega : 0 < b)
    L sliceCap M K cutoff hc₀ (Nat.div_le_self ..) (c*((p : ℝ)*(B : ℝ))) κ ζ
    (by simpa only [mul_assoc] using hmarks) hslice hκ w r a plane hinj hplane
    (fun j => by simpa only [scaledCellCorner_eq_tileLower] using hroot j) hint
  refine ⟨_,hcover,?_⟩
  have hcross := fullBox_originalFaceCross_kinetic (top := top) anchor center p rate hp
    (by linarith) a hb L sliceCap M K c hc hK hs hmarks hsmall hη transverse hne r hroot hp8 plane hinj hplane
  have hb0 := faceBaseFailure_quarter_le sites p rate hp hp8 hH r a plane hinj hplane K hshell
  have hcard : Fintype.card R = B^(d-1) := card_facePort a
  have hbase := ENNReal.toReal_mono
    (by finiteness : ((Fintype.card R : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal ((40+32*(d : ℝ))*(2*(d : ℝ)+1)^(2*K)*(p : ℝ)) +
      ((2*(2*radius+1)^d : ℕ) : ℝ≥0∞)*(2*d : ℕ)*ENNReal.ofReal (rate : ℝ)) ≠ ∞) hb0
  have hR : (Fintype.card R : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top] at hbase
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal rate.property.1] at hbase
  have hraw : 0 ≤ (40+32*(d : ℝ))*(2*(d : ℝ)+1)^(2*K)*(p : ℝ) := by positivity
  rw [ENNReal.toReal_ofReal hraw] at hbase
  rw [hcard,Nat.cast_pow] at hbase
  have hcr := ENNReal.toReal_mono (by finiteness) hcross
  have hcn : 0 ≤ (16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*((p : ℝ)*(B : ℝ)))^5*(p : ℝ)^2 := by
    dsimp [cM,G,cA,ℓ,kineticFaceFactor]
    positivity
  change _ ≤ ((((2*d+1)^K : ℕ) : ℝ≥0∞)^2 *
    ENNReal.ofReal ((16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*((p : ℝ)*(B : ℝ)))^5*(p : ℝ)^2)).toReal at hcr
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hcn] at hcr
  rw [hcard,Nat.cast_pow B (d-1)] at hloc
  exact (faceReplayFailure_real_le corners inside p rate _ root a cutoff K hc₀).trans
    (add_le_add (add_le_add hbase hloc) hcr)

end
end LorentzMirror.Affine.Raw
