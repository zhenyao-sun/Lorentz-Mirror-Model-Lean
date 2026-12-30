import LorentzMirror.Affine.FullBoxKineticPair
import LorentzMirror.Affine.CutAveragedExterior

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention Homogenization ClippedProbeScale
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Moments.CutVolume.RouteSection

noncomputable section

variable {d B b top : ℕ} [NeZero B]

/-- The physical post-cut core used by the face failure report is the
one selected by the unsigned kinetic posterior. -/
theorem fullBoxPairCoreRule_physical
    (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ)
    (cuts : CutSample (cellSites anchor (B*b^top)))
    (η : Site d → Bool × Matching d) :
    let sites := cellSites anchor (B*b^top)
    let V := sampleVolume sites cuts
    let w := (sites.restrict η,cuts)
    let base := sampledCellBase sites anchor B L K M h true w
    let ω := fun x => (η x).2
    fullBoxPairCoreRule anchor hb L K M h cuts (fun x => (η x.val).1)
      (fun x => x.1 ∈ sites ∧ Active ω (keptBonds sites V.cuts) x) =
      V.retainedCore (profileEnvironment sites w.1) (finiteMarkField w.1)
        (frontierCorners anchor B b top base) (frontierCorners_inside anchor hb base) := by
  intro sites V w base ω
  classical
  let ξ := profileEnvironment sites w.1
  let s := V.signsOfCoins ξ (fun _ => false)
  let u : FairProfile V.sites V.cuts := ⟨w.1,V.physicalHalfSigns ξ s⟩
  have hlocal (x : Site d) (hx : x ∈ V.sites) : ξ x = ω x := by
    have hx' : x ∈ sites := hx
    simp [ξ,ω,w,profileEnvironment,hx',Finset.restrict]
  have hbits : (fun (x : V.sites) (v : Port d) =>
      @decide ((x.val,v).1 ∈ sites ∧ Active ω (keptBonds sites V.cuts) (x.val,v))
        (Classical.propDecidable _)) =
        observedActiveBits V u := by
    funext x v
    apply decide_eq_decide.mpr
    change x.val ∈ sites ∧ Active ω (keptBonds sites V.cuts) (x.val,v) ↔
      (V.exposureBoxOrientation ξ s).active (x.val,v)
    have he := V.exposureBoxOrientation_active ξ s (x,v)
    have ha := V.active_iff_retention ξ (x,v)
    exact (show _ ↔ V.Active ξ (.inl (x,v)) from
      ⟨fun h => ha.mpr ((V.activity_congr_box ω ξ hlocal (x,v)).mpr h.2),
        fun h => ⟨x.property,(V.activity_congr_box ω ξ hlocal (x,v)).mp (ha.mp h)⟩⟩).trans he.symm
  exact (congrArg (Affine.fullBoxReportCore (B := B) (b := b) (top := top)
    anchor hb L K M h cuts (fun x => (η x.val).1)) hbits).trans
      (Affine.fullBoxReportCore_eq anchor hb L K M h cuts u)

/-- The selected-pair count in the original adaptive field is the
same real expectation as in the unsigned finite full-box reports. -/
theorem fullBox_integral_originalPairs
    (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ)
    (cuts : CutSample (cellSites anchor (B*b^top))) (region : Finset (Site d)) (p : ℝ) :
    let sites := cellSites anchor (B*b^top)
    let V := sampleVolume sites cuts
    let core (w : MarkedSample sites × CutSample sites) :=
      let base := sampledCellBase sites anchor B L K M h true w
      V.retainedCore (profileEnvironment sites w.1) (finiteMarkField w.1)
        (frontierCorners anchor B b top base) (frontierCorners_inside anchor hb base)
    (∫ u, profilePairCount V (fullBoxPairCoreRule anchor hb L K M h cuts) region u
        ∂fairProfileLaw V.sites V.cuts p) =
      ∫ η, ((selectedSamePathPairs V (fun x => (η x).2)
        (core (sites.restrict η,cuts)) region).card : ℝ) ∂markedEnvironmentLaw d p := by
  intro sites V core
  rw [integral_profilePairCount_physical]
  apply integral_congr_ae
  filter_upwards [] with η
  exact congrArg (fun C : Finset (Site d) => ((selectedSamePathPairs V (fun x => (η x).2) C region).card : ℝ))
    (fullBoxPairCoreRule_physical anchor hb L K M h cuts η)

/-- Exact post-cut retained core used by the kinetic pair report. -/
noncomputable def fullBoxKineticCore (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ)
    (w : MarkedSample (cellSites anchor (B*b^top)) × CutSample (cellSites anchor (B*b^top))) :
    Finset (Site d) :=
  let sites := cellSites anchor (B*b^top)
  let V := sampleVolume sites w.2
  let base := sampledCellBase sites anchor B L K M h true w
  V.retainedCore (profileEnvironment sites w.1) (finiteMarkField w.1)
    (frontierCorners anchor B b top base) (frontierCorners_inside anchor hb base)

/-- The count on the full outside field is a function of its physical
finite marked projection at fixed cuts. -/
theorem fullBox_originalPairCount_loc
    (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ)
    (cuts : CutSample (cellSites anchor (B*b^top))) (region : Finset (Site d))
    (η : Site d → Bool × Matching d) :
    let sites := cellSites anchor (B*b^top)
    let V := sampleVolume sites cuts
    let w := (sites.restrict η,cuts)
    let core := fullBoxKineticCore anchor hb L K M h w
    (selectedSamePathPairs V (fun x => (η x).2) core region).card =
      (selectedSamePathPairs V (profileEnvironment sites w.1) core region).card := by
  intro sites V w core
  have hs : V.scatter (fun x => (η x).2) = V.scatter (profileEnvironment sites w.1) := by
    funext x
    cases x with
    | inl x =>
      have hx : x.1.val ∈ sites := x.1.property
      simp [CutVolume.scatter,profileEnvironment,w,hx]
    | inr x => rfl
  exact selectedSamePathPairs_card_scatter_congr V hs core region

/-- Kinetic scale bound for the actual full-box count averaged over the
independent physical cuts. The denominator is the original ordered
face count squared, and the sign and matching averages use the same
post-cut core as the exterior selector. -/
theorem fullBox_original_lintegral_kineticPairs {n b top : ℕ}
    (anchor center : Site (n+3)) (p rate : I) [NeZero (box (p : ℝ))]
    (hp : 0 < (p : ℝ)) (hH : 1 ≤ logDensity (p : ℝ))
    (a : Fin (n+3)) (hb : 3 ≤ b)
    (L sliceCap M K : ℕ) (c : ℝ) (hc : 0 < c)
    (hK : sliceCap < box (p : ℝ)) (hs : 2 * ((n+3 : ℕ) : ℝ) < c*((p : ℝ)*(box (p : ℝ) : ℝ)))
    (hmarks : (L : ℝ) ≤ 2*((p : ℝ)*(box (p : ℝ) : ℝ)))
    (hsmall : 4*(sliceCap*(box (p : ℝ))^(n+1)) ≤ (box (p : ℝ))^(n+2))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (root : FacePort a (box (p : ℝ)) → Site (n+3))
    (hroot : ∀ r, root r ∈ cellSites (scaledCellCorner anchor (box (p : ℝ)) center) (box (p : ℝ))) :
    let d := n+3
    let B := box (p : ℝ)
    let sites := cellSites anchor (B*b^top)
    let region := faceInspectionRegion root ((K+1)*(B/4)+1)
    let core (w : MarkedSample sites × CutSample sites) :=
      fullBoxKineticCore anchor (by omega : 0 < b) L sliceCap M (c*((p : ℝ)*(B : ℝ))) w
    let η := ((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let G := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    let cA := 8+128*(d : ℝ)^2/c^2
    let cM := 2*G*(10*cA+20)
    let ℓ := kineticFaceFactor d K
    (∫⁻ cuts, (∫⁻ ζ, (selectedSamePathPairs (sampleVolume sites cuts) (fun x => (ζ x).2)
        (core (sites.restrict ζ,cuts)) region).card / (Fintype.card (FacePort a B) : ℝ≥0∞)^2
        ∂markedEnvironmentLaw d (p : ℝ)) ∂cutLaw sites rate) ≤
      ENNReal.ofReal ((16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*((p : ℝ)*(B : ℝ)))^5*(p : ℝ)^2) := by
  intro d B sites region core η G cA cM ℓ
  let C : ℝ := (16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*((p : ℝ)*(B : ℝ)))^5*(p : ℝ)^2
  let N : ℝ := (Fintype.card (FacePort a B) : ℝ)^2
  have hN : 0 < N := by
    dsimp only [N]
    rw [card_facePort]
    exact pow_pos (by exact_mod_cast (Nat.pow_pos (NeZero.pos B) : 0 < B^(d-1))) 2
  have hpoint (cuts : CutSample sites) :
      (∫⁻ ζ, (selectedSamePathPairs (sampleVolume sites cuts) (fun x => (ζ x).2)
          (core (sites.restrict ζ,cuts)) region).card / (Fintype.card (FacePort a B) : ℝ≥0∞)^2
          ∂markedEnvironmentLaw d (p : ℝ)) ≤ ENNReal.ofReal C := by
    let V := sampleVolume sites cuts
    let F (w : MarkedSample sites) : ℝ :=
      ((selectedSamePathPairs V (profileEnvironment sites w) (core (w,cuts)) region).card : ℝ) / N
    have hf : Integrable (F ∘ sites.restrict) (markedEnvironmentLaw d (p : ℝ)) := by
      apply Integrable.comp_measurable _ sites.measurable_restrict
      rw [markedEnvironmentLaw_map_profile]
      exact Integrable.of_finite
    have hF (ζ : Site d → Bool × Matching d) :
        (F ∘ sites.restrict) ζ =
          (selectedSamePathPairs V (fun x => (ζ x).2) (core (sites.restrict ζ,cuts)) region).card / N := by
      dsimp only [F,Function.comp_apply]
      rw [fullBox_originalPairCount_loc anchor (by omega : 0 < b)
        L sliceCap M (c*((p : ℝ)*(B : ℝ))) cuts region ζ]
    have hnonneg : 0 ≤ᵐ[markedEnvironmentLaw d (p : ℝ)] (F ∘ sites.restrict) :=
      ae_of_all _ fun _ => div_nonneg (Nat.cast_nonneg _) hN.le
    have hident : (∫⁻ ζ, (selectedSamePathPairs V (fun x => (ζ x).2)
        (core (sites.restrict ζ,cuts)) region).card / (Fintype.card (FacePort a B) : ℝ≥0∞)^2
        ∂markedEnvironmentLaw d (p : ℝ)) =
        ENNReal.ofReal (∫ ζ, (F ∘ sites.restrict) ζ ∂markedEnvironmentLaw d (p : ℝ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf hnonneg]
      apply lintegral_congr
      intro ζ
      rw [hF,ENNReal.ofReal_div_of_pos hN,ENNReal.ofReal_natCast]
      simp [N, ENNReal.ofReal_pow]
    rw [hident]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (∫ ζ, ((selectedSamePathPairs V (fun x => (ζ x).2)
          (core (sites.restrict ζ,cuts)) region).card : ℝ) ∂markedEnvironmentLaw d (p : ℝ)) / N := by
        simp_rw [hF]
        rw [integral_div]
      _ ≤ _ := by
        have he := fullBox_integral_originalPairs anchor (by omega : 0 < b)
          L sliceCap M (c*((p : ℝ)*(B : ℝ))) cuts region (p : ℝ)
        exact (congrArg (fun x : ℝ => x/N) he.symm).le.trans
          (fullBox_integral_kineticPairs (b := b) (top := top) anchor center p hp p.property.2 hH
            a hb L sliceCap M K c hc hK hs hmarks hsmall hη transverse hne root hroot cuts)
  exact (lintegral_mono hpoint).trans_eq (by rw [lintegral_const,measure_univ,mul_one])


/-- Convert the annealed physical count into the selected cross-window
failure probability on the original padded experiment. -/
theorem fullBox_originalFaceCross_kinetic {n b top : ℕ}
    (anchor center : Site (n+3)) (p rate : I) [NeZero (box (p : ℝ))]
    (hp : 0 < (p : ℝ)) (hH : 1 ≤ logDensity (p : ℝ))
    (a : Fin (n+3)) (hb : 3 ≤ b)
    (L sliceCap M K : ℕ) (c : ℝ) (hc : 0 < c)
    (hK : sliceCap < box (p : ℝ)) (hs : 2 * ((n+3 : ℕ) : ℝ) < c*((p : ℝ)*(box (p : ℝ) : ℝ)))
    (hmarks : (L : ℝ) ≤ 2*((p : ℝ)*(box (p : ℝ) : ℝ)))
    (hsmall : 4*(sliceCap*(box (p : ℝ))^(n+1)) ≤ (box (p : ℝ))^(n+2))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    [MeasurableSpace (FacePort a (box (p : ℝ)))]
    [MeasurableSingletonClass (FacePort a (box (p : ℝ)))]
    (root : FacePort a (box (p : ℝ)) → Site (n+3))
    (hroot : ∀ r, root r ∈ cellSites (scaledCellCorner anchor (box (p : ℝ)) center) (box (p : ℝ)))
    (hp8 : (p : ℝ) ≤ 1/8) (plane : ℤ)
    (hinj : Function.Injective root) (hplane : ∀ r, root r a = plane) :
    let d := n+3
    let B := box (p : ℝ)
    let sites := cellSites anchor (B*b^top)
    let μ := (faceExperimentLaw sites p rate).prod
      (uniformOn (Set.univ : Set (FacePort a B × FacePort a B)))
    let core (w : MarkedSample sites × CutSample sites) :=
      fullBoxKineticCore anchor (by omega : 0 < b) L sliceCap M (c*((p : ℝ)*(B : ℝ))) w
    let η := ((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let G := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    let cA := 8+128*(d : ℝ)^2/c^2
    let cM := 2*G*(10*cA+20)
    let ℓ := kineticFaceFactor d K
    let hc₀ := (kinetic_quarter_bounds hp hp8 hH).1
    μ {z | selectedAdaptiveCross (sampleVolume sites z.1.2)
        (core (sites.restrict (faceExperimentPhysical z.1).1,z.1.2))
        root z.2.1 z.2.2 (B/4) a K hc₀ (faceExperimentPhysical z.1).1} ≤
      (((2*d+1)^K : ℕ) : ℝ≥0∞)^2 *
        ENNReal.ofReal ((16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*((p : ℝ)*(B : ℝ)))^5*(p : ℝ)^2) := by
  intro d B sites μ core η G cA cM ℓ hc₀
  let : Nonempty (FacePort a B) := Fintype.card_pos_iff.mp (by
    rw [card_facePort]
    exact Nat.pow_pos (NeZero.pos B))
  refine (originalFaceCross_charge p rate core root (B/4) a plane hinj hplane K hc₀).trans ?_
  exact mul_le_mul' le_rfl (fullBox_original_lintegral_kineticPairs (b := b) (top := top)
    anchor center p rate hp hH a hb L sliceCap M K c hc hK hs hmarks hsmall hη transverse hne root hroot)


end
end LorentzMirror.Affine.Raw
