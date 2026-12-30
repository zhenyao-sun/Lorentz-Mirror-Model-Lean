import LorentzMirror.Affine.RetainedPairCharge
import LorentzMirror.Affine.RetainedFaceSize

open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention CutVolume DirectedNetwork

variable {n B : ℕ} [NeZero B] {V : CutVolume (n+3)} {ω : Environment (n+3)} {mark : Site (n+3) → Bool}

variable (b height : ℕ) (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (a : Fin (n+3))
set_option quotPrecheck false
local notation "real₀" => physicalTileFrontier b height base {root} height

variable (X : PhysicalCellMeans V ω mark B (physicalTileFrontier b height base {root} height)) (s : V.PathSigns ω)
    (flags : V.sites → Bool) (hflags : ∀ x, flags x = mark x.val)

include hflags in
private theorem core_marks (x : V.sites) (hx : x.val ∈ X.core) : flags x = true := by
  simp only [PhysicalCellMeans.core,retainedCore,Finset.mem_filter] at hx
  exact (hflags x).trans hx.2.1

include X hflags in
private theorem report_blank (x : V.sites) (h : flags x = false) : ω x.val = Matching.straight (n+3) :=
  X.blank x.val ((hflags x).symm.trans h)

local notation "blank₀" => report_blank b height base root X flags hflags
local notation "C" => V.exposureCompression ω s X.core flags (blank₀)
local notation "O" => V.orientationFromSigns ω X.core s
local notation "N" => V.directed ω X.core (O)
local notation "Q" => V.exposureBoxOrientation ω s
local notation "known" => V.exposureKnown ω X.core
local notation "W" => V.exposure_feasible ω s X.core flags (blank₀)

/-- The actual retained-cell comparison and the multiscale current
bound the common physical path-pair moment on a positive compressed
report. All constants act on the original physical jump energy
before its exact transport to the supported posterior graph. -/
theorem physicalRetained_pair_budget
    (hb : 3 ≤ b) (hroot : physicalTileGood b base height root) (hface : axisStep root ghost a)
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[height] x ∈ ({root} : Finset _) ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (kPorts : ℝ) (hkPorts : 0 < kPorts)
    (shared : ∀ (i j : ↥real₀) q, j.val = GridLink.head (i.val,(q,true)) → kPorts ≤ (X.sharedPorts i j q).card)
    (outer : ∀ (i : ↥real₀) (v : Port (n+3)),
      (tileParent b)^[height] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
      kPorts ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (slope : ℝ) (hslope : 0 < slope) (expand : X.Expands slope)
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (region cells : Finset (Site (n+3)))
    (cover : ∀ i : real₀, ∀ x ∈ region, x ∈ cellSites (X.corner i) B → i.val ∈ cells)
    (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p
        (Finset.univ.map ((Q).compressedFairProfile flags (known) (W))) ≠ 0) :
    let m := (X.maxMarks : ℝ)
    let d := (n+3 : ℕ)
    let η := ((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let L := (cells.card*(d*B^(d-1))*(X.maxMarks+1)*(2*d) : ℕ)
    let A := 8*m*(m+1)+128*(d : ℝ)^2*m*(m+1)^3/slope^2
    let F := 8*m+128*(d : ℝ)^2*m*(m+1)^2/slope^2
    let M := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 * ((10*F+20)/kPorts)
    (∑ z : (C).graph.AcyclicAssignments × (Q).InactiveCompletions flags (known),
      ((Q).fairJointAtom flags (known) (W) p z).toReal *
        ((selectedSamePathPairs V (decodedFairEnvironment V ω s X.core flags (blank₀) z)
          X.core region).card : ℝ)) ≤ 4 * ((2+8*(2*d : ℕ)*A)*(2*L) + 8*M*L^2) := by
  intro m d η L A F M
  obtain ⟨cell,_,_,hcell⟩ := X.coreCellCharges O hslope expand
  have hres (u : V.Interior ω X.core → ℝ) : (∑ x, (u x - X.mean u (cell x))^2) ≤ A * (N).energy u := by
    let S := ∑ x, (u x - X.mean u (cell x))^2
    have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := hcell u (fun x => u x - X.mean u (cell x))
    simp_rw [← sq] at h
    change S^2 ≤ S * (A * (N).energy u) at h
    change S ≤ A * (N).energy u
    by_cases hz : S = 0
    · rw [hz]
      exact mul_nonneg (by dsimp [A,m]; positivity) ((N).energy_nonneg u)
    · exact le_of_mul_le_mul_left (by simpa only [pow_two] using h) (lt_of_le_of_ne hs (Ne.symm hz))
  have hmean (u : V.Interior ω X.core → ℝ) (i : real₀) : (X.mean u i)^2 ≤ M * (N).energy u := by
    have h := X.physicalSingleCell_mean_bound b n height hb base root ghost a hroot hface
      volume kPorts hkPorts shared outer O u hslope expand hη i
    change _ ≤ M * (N).energy u
    simpa only [M,F,m,d,η,mul_assoc,div_mul_eq_mul_div] using h
  have hL : ((selectedFaceJumps (V := V) (ω := ω) (core := X.core) region).card : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast selectedFaceJumps_card_retained X (show 0 < n+3 by omega) region cells cover
  exact fairProfile_selectedSamePathPairs_le_cellCharges V ω s X.core flags (blank₀)
    (core_marks b height base root X flags hflags) p hpos region cell X.mean A M L
    (by dsimp [A,m]; positivity) (by dsimp [M,F,m]; positivity) hL hres hmean

/-- Face normalization of the exact midpoint dual estimate. Here
`S` is the number of bonds in the geometric face, `ℓ` includes
the number of inspected cells and `q` is the per-cell mark bound. -/
theorem retainedPair_budget_div_face_sq {A M L D S ℓ q cA cM : ℝ}
    (_hA : 0 ≤ A) (_hM : 0 ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hS : 0 < S) (hℓ : 0 ≤ ℓ) (hq : 1 ≤ q) (hcA : 0 ≤ cA) (hcM : 0 ≤ cM)
    (a : A ≤ cA*q^4) (m : M ≤ cM*q^3/S) (l : L ≤ ℓ*q*S) :
    4*((2+8*D*A)*(2*L)+8*M*L^2)/S^2 ≤
      (16*ℓ+64*D*cA*ℓ+32*cM*ℓ^2)*q^5/S := by
  have hq0 : 0 ≤ q := by linarith
  have hq5 : q ≤ q^5 := by
    calc
      q = q^1 := (pow_one q).symm
      _ ≤ q^5 := pow_le_pow_right₀ hq (by decide)
  calc
    _ ≤ 4*((2+8*D*(cA*q^4))*(2*(ℓ*q*S))+
      8*(cM*q^3/S)*(ℓ*q*S)^2)/S^2 := by gcongr
    _ = (16*ℓ*q+(64*D*cA*ℓ+32*cM*ℓ^2)*q^5)/S := by
      field_simp
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hS.le
      calc
        _ ≤ 16*ℓ*q^5+(64*D*cA*ℓ+32*cM*ℓ^2)*q^5 := by gcongr
        _ = _ := by ring

end LorentzMirror.Affine.Raw
