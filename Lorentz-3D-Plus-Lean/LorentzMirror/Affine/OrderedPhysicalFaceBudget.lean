import LorentzMirror.Affine.OrderedBoxFaceSum
import LorentzMirror.Affine.FaceSourceFailure

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

private theorem weighted_payoff_le_fourth {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (W U : Ω → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hmW : Measurable W) (hmU : Measurable U)
    (hiW : Integrable (fun z => (W z)^4) ν) (hiU : Integrable (fun z => (U z)^4) ν)
    (T J : ℝ) (hT : (∫ z, (W z)^4 ∂ν) ≤ T) (hJ : (∫ z, (U z)^4 ∂ν) ≤ J) :
    (∫ z, W z*(U z)^2 ∂ν) ≤ (1+T+J)/2 := by
  let M (z : Ω) := (1+(W z)^4+(U z)^4)/2
  have hiM : Integrable M ν := (((integrable_const 1).add hiW).add hiU).div_const _
  have hp z : W z*(U z)^2 ≤ M z := by
    dsimp [M]
    nlinarith only [sq_nonneg (W z-(U z)^2),sq_nonneg ((W z)^2-1/2)]
  have hi : Integrable (fun z => W z * (U z)^2) ν :=
    hiM.mono' (hmW.mul (hmU.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hW z) (sq_nonneg _))] using hp z)
  calc
    _ ≤ ∫ z, M z ∂ν := integral_mono hi hiM hp
    _ ≤ _ := by
      unfold M
      have hsum : Integrable (fun z => 1 + (W z)^4) ν := (integrable_const 1).add hiW
      rw [integral_div, integral_add hsum hiU,
        integral_add (integrable_const 1) hiW,integral_const,probReal_univ,one_smul]
      linarith

private theorem originalFaceRoot_center_congr {d B : ℕ} [NeZero B] {sites : Finset (Site d)}
    (anchor x y : Site d) (normal : Fin d) (h : x = y)
    (hx : cellSites (scaledCellCorner anchor B x) B ⊆ sites)
    (hy : cellSites (scaledCellCorner anchor B y) B ⊆ sites) :
    originalFaceRoot anchor x normal hx = originalFaceRoot anchor y normal hy := by
  subst y
  rfl

/-- Four-gate face failure envelope after the cut-rate limit. -/
def physicalFaceFailureAtZero (n b K B : ℕ) (p c κ ζ : ℝ) : ℝ :=
  let d := n+3
  let G := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt
    (((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))))+1)^2
  let cA := 8+128*(d : ℝ)^2/c^2
  let cM := 2*G*(10*cA+20)
  let ℓ := kineticFaceFactor d K
  ((B : ℝ)^(d-1))⁻¹ + (40+32*(d : ℝ))*(2*(d : ℝ)+1)^(2*K)*p +
    (1+(2*(d : ℝ)-1)^(2*K+2)) *
      ((2*((2*d+1)^K : ℕ)/((B : ℝ)^(d-1))) *
        (((2*(K+3)+1)^d : ℕ)*((2*(d : ℝ)*ζ+2*Real.exp (-κ)/p)*(p*(B : ℝ)^d)))) +
    (((2*d+1)^K : ℕ) : ℝ)^2 *
      ((16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*(p*(B : ℝ)))^5*p^2)

set_option maxHeartbeats 1500000 in
/-- Explicit ordered bound for the actual full-box sum in (40). Both
outer faces and every interior face with a failed shell are kept in the
sum. Their total vanishes with volume at fixed density and cut rate. -/
theorem ordered_physicalFaceBudget {n b : ℕ} (hb : 3 ≤ b)
    (hbSize : 16*(3^(n+3)+2) ≤ b) (routeDecay : ℝ) (hrouteDecay : 0 < routeDecay)
    (hroute : ENNReal.ofReal (Real.exp (-routeDecay)) ≤ 1/2) :
    ∃ T : ℝ, ∀ (anchor : Site (n+3)) (p : I) [NeZero (box (p : ℝ))],
      ∀ (hp : 0 < (p : ℝ)) (hp8 : (p : ℝ) ≤ 1/8) (hH : 3 ≤ logDensity (p : ℝ))
      (hB : 6 ≤ box (p : ℝ)) (L slice M N K : ℕ) (hK : 0 < K)
      (c κ ζ r : ℝ) (hc : 0 < c) (hr : 0 < r) (hDecay : routeDecay ≤ κ)
      (hslice : slice < box (p : ℝ))
      (hs : 2 * ((n+3 : ℕ) : ℝ) < c*((p : ℝ)*(box (p : ℝ) : ℝ)))
      (hmarks : (L : ℝ) ≤ 2*((p : ℝ)*(box (p : ℝ) : ℝ)))
      (hsmall : 4*(slice*(box (p : ℝ))^(n+1)) ≤ (box (p : ℝ))^(n+2))
      (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
      (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
      (hζ : (slice : ℝ) ≤ ζ * box (p : ℝ))
      (hbudget : 2*(n+3)*N + (2*(M+1))*slice ≤ (box (p : ℝ))/3+1)
      (hcost : r + Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤ (flagLowerMass (n+3) p).toReal*N)
      (hseries : (b : ℝ)^(n+3+4)*Real.exp (-min r κ) ≤ 1/2)
      (witness : ∀ top, FullBoxWitnessBound anchor (box (p : ℝ)) b top p L slice M
        (c*((p : ℝ)*(box (p : ℝ) : ℝ))) (ENNReal.ofReal (Real.exp (-κ))))
      (axis : Fin (n+3)),
      let d := n+3
      let B := box (p : ℝ)
      let radius := (K+1)*(B/4)+1
      let numCells (top : ℕ) := (b^top : ℕ)^d
      let sites (top : ℕ) := cellSites anchor (B*b^top)
      let base (top : ℕ) := sampledCellBase (sites top) anchor B L slice M (c*((p : ℝ)*(B : ℝ))) true
      let corners (top : ℕ) z := frontierCorners anchor B b top (base top z)
      let inside (top : ℕ) z := frontierCorners_inside (B := B) (top := top) anchor (by omega : 0 < b) (base top z)
      let W (top : ℕ) j z := fullBoxFaceWeight (by omega : 0 < b)
        (hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ d))) (base top z) j
      let T₀ := 2*b*B
      let A : ℝ := 4 + (2*3^d : ℕ)*2
      let F := ((2*d : ℕ) : ℝ)*(7*((K+1 : ℕ) : ℝ)*(T₀ : ℝ))^d
      let J₀ := ((2*(K : ℝ)+1)*(p : ℝ)*(T₀*b : ℕ))^4 *
        (1+2*(F*A)*(b : ℝ)^4*((b : ℝ)^d*Real.exp (-min r κ))^2)
      let J := 8*(J₀+(Finset.univ : Finset (Fin d)).sum (fun a => (idealFaceMean p axis a K)^4))
      let idealFourth := 32*(4 : ℝ)^4*((K : ℝ)^4+1)*5^5
      let δ₀ := physicalFaceFailureAtZero n b K B p c κ ζ
      ∀ {Λ : Type} (cuts : Filter Λ) (rate : Λ → I), Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0) →
      ∀ (embed : ∀ top c, (sampleVolume (sites top) c).Dart ↪ ℕ),
      OrderedUpper cuts (fun top i =>
        (∑ j : BoxFaceIndex d (b^top), ∫ z, W top j z.1 *
          (signedBoxFaceCentered (corners top) (inside top) anchor j axis p K (embed top) z)^2
          ∂facePhysicalCoinsLaw (sites top) p (rate i)) / (numCells top : ℝ))
        ((2*(d : ℝ))* (√(√T * √J) * √(√δ₀ * √(2*(J+idealFourth))))) := by
  have hb₀ : 0 < b := by omega
  have hbranch {n : ℕ} : 3 ≤ b^(n+3) :=
    hb.trans (by simpa using Nat.pow_le_pow_right hb₀ (by omega : 1 ≤ n+3))
  obtain ⟨T,hT⟩ := fullBox_weighted_signedFace_le (d := n+3) (by omega) hb₀ hbSize hbranch
    routeDecay hrouteDecay hroute true
  refine ⟨T,?_⟩
  intro anchor p _ hp hp8 hH hB L slice M N K hK c κ ζ r hc hr hDecay hslice hs hmarks hsmall hη
    transverse hne hζ hbudget hcost hseries witness axis d B radius numCells sites base corners inside
    W T₀ A F J₀ J idealFourth δ₀ Λ cuts rate hcut embed
  let E := (((2*(2*radius+1)^d : ℕ) : ℝ)*(2*d : ℕ))
  let U (s : ℝ) := √(√T * √J) * √(√(δ₀+E*s) * √(2*(J+idealFourth)))
  obtain ⟨T',hT'⟩ := fullBox_face_route_weight_fourth_of_witness d b hb₀ hbranch
    routeDecay hrouteDecay hroute true
  let C := (1+max T' 0+J)/2
  have hJ₀ : 0 ≤ J₀ := by dsimp [J₀,F,T₀,A]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hjBound (a : Fin d) : 8*(J₀+(idealFaceMean p axis a K)^4) ≤ J := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add le_rfl (Finset.single_le_sum (f := fun a => (idealFaceMean p axis a K)^4)
      (fun a _ => by positivity) (Finset.mem_univ a))
  have hκ : 0 < κ := hrouteDecay.trans_le hDecay
  have hκsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2 :=
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hDecay))).trans hroute
  letI (a : Fin d) : MeasurableSpace (FacePort a B) := ⊤
  letI (a : Fin d) : DiscreteMeasurableSpace (FacePort a B) := ⟨fun _ => trivial⟩
  have hquarter := (kinetic_quarter_bounds hp hp8 (by linarith)).1
  have hnorm (top : ℕ) : (numCells top : ℝ) = ((b^top : ℕ) : ℝ)^d := Nat.cast_pow ..
  simp_rw [hnorm]
  have hlim : (2*(d : ℝ))*U 0 = (2*(d : ℝ))*(√(√T*√J)*√(√δ₀*√(2*(J+idealFourth)))) := by
    simp [U]
  rw [← hlim]
  apply ordered_boxFaceSum (d := d) (b := b) (by omega) (by omega) radius cuts rate hcut
    _ U (by unfold U; fun_prop) (fun _ => by dsimp [U]; positivity) C (by dsimp [C]; positivity)
  · intro top i j htop hj
    have hS : 0 < b^top := Nat.pow_pos hb₀
    letI : NeZero (b^top) := ⟨hS.ne'⟩
    obtain ⟨hj₀,hCoarse⟩ := boxFaceTail_shell radius hS j hj
    let normal := j.1.1
    let center := (boxFaceIndex d (b^top) j).1
    have hc₀ := fullBoxFace_lowerCellFits (B := B) hb₀ j hj₀ anchor
    let root := originalFaceRoot anchor center normal hc₀
    have hShell (u v : FacePort normal B) :
        HasShell (sites top) (inspectionRegion (root u).val (root v).val radius) := by
      have h (x : FacePort normal B) : HasShell (sites top) (inspectionBox (root x).val radius) :=
        physical_shell_of_coarse_shell anchor center (root x).val (NeZero.pos B) radius
          (geometricFaceBond_root_geometry (sampleVolume (sites top) (fun _ => false)) anchor center normal hc₀ x).1 hCoarse
      exact ⟨fun _ hx => (Finset.mem_union.mp hx).elim (fun hu => (h u).1 hu) (fun hv => (h v).1 hv),
        fun x hx v' => (Finset.mem_union.mp hx).elim (fun ha => (h u).2 x ha v') (fun hb' => (h v).2 x hb' v')⟩
    obtain ⟨cells,hcover,hδ⟩ := fullBox_faceReplayFailure_quarter_le anchor center p (rate i) hp hp8 hH
      normal hb htop L slice M K c κ ζ hc hslice hs hmarks hsmall hη transverse hne hζ hκsmall
      (witness top) hc₀ hShell
    let x := fullBoxFaceFirst hb₀ j
    let y := fullBoxFaceSecond hb₀ j
    have hx : x.val = center := by
      change (boxFaceLink j).1 = (boxFaceIndex d (b^top) j).1
      simp [boxFaceLink,hj₀,boxFaceIndex]
    have hc₁ : cellSites (scaledCellCorner anchor B x.val) B ⊆ sites top := by rwa [hx]
    have hrootEq := originalFaceRoot_center_congr anchor x.val center normal hx hc₁ hc₀
    have hcover' : ∀ z ∈ faceInspectionRegion
        (fun j => (originalFaceRoot anchor x.val normal hc₁ j).val) radius,
        ∃ j ∈ cells, z ∈ cellSites j B := by simpa only [hrootEq] using hcover
    have he := hT hB anchor p (rate i) hp top L slice M N hbudget transverse hne
      (c*((p : ℝ)*(B : ℝ))) r κ hr hDecay hcost hseries (witness top) x y
      normal axis K K (B/4) ((B/4)*(4*searchBudget d K)) hquarter le_rfl le_rfl hK hc₁ cells hcover' (embed top)
    rw [hrootEq] at he
    have hObs := signedBoxFaceCentered_eq_faceScore (corners top) (inside top) anchor j axis p K (embed top) hc₀
    simp_rw [hObs]
    refine he.trans ?_
    dsimp only [U]
    apply mul_le_mul
    · apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hjBound normal)) (Real.sqrt_nonneg _)
    · apply Real.sqrt_le_sqrt
      apply mul_le_mul
      · apply Real.sqrt_le_sqrt
        exact hδ.trans_eq (by dsimp [δ₀,E,physicalFaceFailureAtZero,radius,d,B]; ring)
      · apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left (add_le_add (hjBound normal) le_rfl) (by norm_num)
      · exact Real.sqrt_nonneg _
      · exact Real.sqrt_nonneg _
    · exact Real.sqrt_nonneg _
    · exact Real.sqrt_nonneg _
  · intro top i j htop hj
    let ν := facePhysicalCoinsLaw (sites top) p (rate i)
    let U := signedBoxFaceCentered (corners top) (inside top) anchor j axis p K (embed top)
    let V (z : FacePhysicalCoins (sites top)) := W top j z.1
    have hV : Measurable V := (measurable_of_countable (W top j)).comp measurable_fst
    obtain ⟨hU,hiU,hUfour⟩ := fullBox_centeredFace_fourth p (rate i) hp hB hbSize (by omega)
      transverse hne L slice M N hbudget (c*((p : ℝ)*(B : ℝ))) r κ hr hκ hκsmall
      hcost axis K hseries anchor j (witness top) (embed top)
    have hμ : ENNReal.ofReal (Real.exp (-κ)) ≤ ENNReal.ofReal (Real.exp (-routeDecay)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hDecay))
    have wit : FullBoxWitnessBound anchor B b top p L slice M (c*((p : ℝ)*(B : ℝ)))
        (ENNReal.ofReal (Real.exp (-routeDecay))) :=
      fun n x hn hx i hi => ((witness top) n x hn hx i hi).trans (pow_le_pow_left' hμ _)
    let law := markedFiniteLaw (sites top) p (rate i)
    letI : IsProbabilityMeasure law := by unfold law markedFiniteLaw; infer_instance
    have hπ : MeasurePreserving (Prod.fst : FacePhysicalCoins (sites top) → _) ν law := measurePreserving_fst
    have hiV : Integrable (fun z => (V z)^4) ν :=
      (hπ.integrable_comp ((measurable_of_countable (fun z => (W top j z)^4)).aestronglyMeasurable)).2 Integrable.of_finite
    have hVfour : ∫ z, (V z)^4 ∂ν = ∫ z, (W top j z)^4 ∂law := by
      rw [← hπ.map_eq,integral_map hπ.measurable.aemeasurable
        (measurable_of_countable (fun z => (W top j z)^4)).aestronglyMeasurable]
    apply weighted_payoff_le_fourth V U (fun z => by dsimp [V,W,fullBoxFaceWeight]; positivity)
      hV hU hiV hiU (max T' 0) J
    · rw [hVfour]
      exact (hT' anchor p (rate i) top L slice M (c*((p : ℝ)*(B : ℝ))) wit
        (fullBoxFaceFirst hb₀ j) (fullBoxFaceSecond hb₀ j)).trans (le_max_left ..)
    · exact hUfour.trans (hjBound j.1.1)

end
end LorentzMirror.Affine.Raw
