import LorentzMirror.Moments.FullBoxOldRepresenter
import LorentzMirror.Moments.PhysicalTransferDepth
import LorentzMirror.Moments.FullBoxOldMass
import LorentzMirror.Moments.OldMeanResolvent
import LorentzMirror.Moments.OldPhysicalGrounding

namespace LorentzMirror.Moments
open CutVolume CutVolume.RouteSection LorentzMirror.Retention MeasureTheory
  LorentzMirror.Homogenization DirectedNetwork
open scoped Classical BigOperators ENNReal unitInterval

private theorem physicalMean_nonneg {d B : ℕ} [NeZero B] {V : CutVolume d}
    {ω : Environment d} {mark : Site d → Bool} {real : Finset (Site d)}
    (X : PhysicalCellMeans V ω mark B real) (u : V.Interior ω X.core → ℝ)
    (hu : ∀ x, 0 ≤ u x) (i : real) : 0 ≤ X.mean u i := by
  unfold PhysicalCellMeans.mean
  exact div_nonneg (Finset.sum_nonneg fun l _ =>
    div_nonneg (Finset.sum_nonneg fun k _ => hu _) (by positivity)) (by positivity)

set_option maxHeartbeats 500000 in
/-- The conditional all-ones estimate on a good old full box. The
projection masses and straight representers are fixed before cuts.
Only the compared potential and its post-cut energy vary with the cuts. -/
theorem fullBox_groundedOnes_cond_goodOld (n B b top : ℕ) [NeZero B] (hb : 3 ≤ b)
    (anchor : Site (n+3)) (z : MarkedSample (cellSites anchor (B*b^top)))
    (L K M : ℕ) (slope : ℝ) (hK : K < B) (hs : 2 * ((n+3 : ℕ) : ℝ) < slope)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (axis : Fin (n+3)) (rate : I) (hr : 0 < (rate : ℝ)) :
    let hb₀ : 0 < b := by omega
    let branch : 3 ≤ b^(n+3) := hb.trans (by simpa using Nat.pow_le_pow_right hb₀ (show 1 ≤ n+3 by omega))
    let sites := cellSites anchor (B*b^top)
    let ω := extendSample sites (fun x => (z x).2)
    let mark := sampleMark z
    let old := uncutCellBase sites anchor B L K M slope z
    let face := B^((n+3)-1) - 2*(K*B^((n+3)-2))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let H : ℝ := 64 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2
    let Q : ℝ := 8 * (L : ℝ) + 2*H
    let rad := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 * ((10*Q+20)/face)
    let K₀ : ℝ := 16*(L : ℝ)+8+2*H
    let depth := projectionDepthTotal (top := top) (roots := ({0} : Finset (Site (n+3))))
      hb₀ branch old ((b : ℝ)^(2*(n+3)+1))
    let v := (B : ℝ)^(n+3)
    let err := 3*((sites.card : ℝ)*(8*(L : ℝ)*(L+1)+2*H*(L+1)) +
      (2*((10*Q+20)/face)+2*H)*v^2*depth)
    (∀ x, mark x = false → ω x = Matching.straight (n+3)) →
    physicalTileGood b old top 0 → 0 < face → η < 1 →
    let select := fullBoxMomentCoreRule (B := B) (top := top) anchor hb₀ L K M slope
    (∫ cut, (sampleVolume sites cut).markedProfileOnesTotal (select cut) z ∂cutLaw sites rate) ≤
      2*(err+(8*max rad 0+2*K₀)*oldProjectedMassSq (top := top) hb₀ branch old v/(rate : ℝ)) := by
  intro hb₀ branch sites ω mark old face η H Q rad K₀ depth v err blank hroot hface hη select
  let V₀ : CutVolume (n+3) := ⟨sites,fun _ => false⟩
  let X₀ := momentCellMeans (V := V₀) (ω := ω) (mark := mark) anchor hb₀ L K M slope
    hK transverse hne hs blank hroot
  let signs₀ := V₀.markedProfileReferenceSigns z
  let O₀ := V₀.orientationFromSigns ω X₀.core (V₀.pathSignsOfHalfSigns ω signs₀)
  have hexpand₀ : X₀.Expands slope :=
    momentCellMeans_expands anchor hb₀ L K M slope hK transverse hne hs blank hroot
  have hslope : 0 < slope := (by positivity : 0 ≤ 2*((n+3 : ℕ) : ℝ)).trans_lt hs
  choose line many using momentCellMeans_oldLine (V := V₀) (ω := ω) (mark := mark)
    anchor hb₀ L K M slope hK transverse hne axis hs blank hroot
  let ghost : Site (n+3) := fun j => if j = axis then 1 else 0
  have hghost : axisStep 0 ghost axis := by
    refine ⟨by simp [ghost],fun j hj => ?_⟩
    simp [ghost,hj]
  have hv : ∀ x ∈ sites, ∃ y, (tileParent b)^[top] y ∈ ({0} : Finset (Site (n+3))) ∧
      x ∈ cellSites (scaledCellCorner X₀.origin B y) B := fun x hx => fullBox_cell_cover anchor x hx
  have hloss₀ : X₀.HasFaceLoss (K * B^((n+3)-2)) :=
    momentCellMeans_hasFaceLoss anchor hb₀ L K M slope hK transverse hne hs blank hroot
  have htop₀ (x : Site (n+3)) (hx : x ∈ ({0} : Finset _)) : physicalTileGood b old top x :=
    (Finset.mem_singleton.mp hx).symm ▸ hroot
  obtain ⟨r,hradius,hrep⟩ := X₀.oldStraightMean_representers b n top hb old 0 ghost axis hroot hghost
    hv (face : ℝ) (by exact_mod_cast hface)
    (fun i j a _ => by exact_mod_cast X₀.sharedPorts_of_faceLoss hloss₀ i j a)
    (fun i v _ => by exact_mod_cast X₀.outerPorts_of_faceLoss hloss₀ i v.1)
    O₀ (fun _ => rfl) hslope hexpand₀ hη
  let edge := oldStraightEdges O₀ mark
  let root : Finset (Site (n+3)) := {0}
  let s₀ := physicalTileFrontier b top old root top
  let htop (x : Site (n+3)) (hx : x ∈ root) : physicalTileGood b old top x :=
    (Finset.mem_singleton.mp hx).symm ▸ hroot
  let q := retainedProjection hb₀ branch old root htop
  letI := fullBottomFintype (top := top) hb₀ root
  let fixed (i : s₀) := pushCellMass (fun x => (q x).target) (fun _ => v) i
  have hfixed : (∑ i : s₀, (fixed i)^2) = oldProjectedMassSq (top := top) hb₀ branch old v := by
    rw [oldProjectedMassSq,dite_eq_left hroot]
  let pick (i : s₀) : Fin (X₀.markCount i (line i).val (line i).property+1) := 0
  let bond (i : s₀) := markedLineGroundBond (corner := X₀.corner i) (line i).val (X₀.point (line i) (pick i))
  let bond' (i : s₀) : internalBonds sites := ⟨bond i, X₀.firstMarkBond_mem_internal i (line i) (many i)⟩
  have hbond : Function.Injective bond' := by
    have h := (X₀.actualCellGrounding_firstMark_budget line many (E := edge)).1
    exact fun _ _ he => h (congrArg Subtype.val he)
  let pay (cut : CutSample sites) := groundingBudget rate fixed r (fun i => cut (bond' i)) K₀
  have hpay (cut) : 0 ≤ pay cut := by dsimp [pay,groundingBudget,K₀,H]; positivity
  have herror : 0 ≤ err := by
    have hd : 0 ≤ depth := by unfold depth projectionDepthTotal; positivity
    dsimp [err,Q,H,v]
    positivity
  have hR : ∀ i, ∑ e, (r i e)^2 ≤ rad := by
    intro i
    simpa only [rad,η,Q,H,show X₀.maxMarks = L from rfl,show (2 : ℝ) * (64 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2) =
      128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2 by ring] using hradius i
  have hcost := integral_groundingBudget_cutLaw_le sites rate hr bond' hbond fixed r K₀ rad hR
  have hpoint (cut : CutSample sites) : (sampleVolume sites cut).markedProfileOnesTotal
      (select cut) z ≤ 2*(err+pay cut) := by
    let V₁ := sampleVolume sites cut
    let new := sampledCellBase sites anchor B L K M slope true (z,cut)
    have hm : ∀ x, old x → new x :=
      momentCellBase_uncut_to_sample sites cut ω mark anchor B L K M slope
    have hnew : physicalTileGood b new top 0 :=
      goodAt_mono (L := fun _ => Site (n+3)) (fun _ => physicalChildren b) hm top 0 hroot
    let X₁ := momentCellMeans (V := V₁) (ω := ω) (mark := mark) anchor hb₀ L K M slope
      hK transverse hne hs blank hnew
    let s₁ := physicalTileFrontier b top new root top
    let incl := physicalTileFrontier_mono_base (top := top) hb₀ hm root top
    let oldCut : PhysicalBond (n+3) → Bool := fun _ => false
    let newCut := V₁.cut
    have hcut : ∀ e, oldCut e = true → newCut e = true := by simp [oldCut]
    have hx (i : s₁) : (tileParent b)^[top] i.val ∈ root :=
      ((mem_physicalTileFrontier_chain hb₀ new root top le_rfl i.val).mp i.property).1
    let start : s₁ ↪ FullBottom b top root :=
      ⟨fun i => ⟨i.val,hx i⟩,fun _ _ he => Subtype.ext (congrArg (fun x : FullBottom b top root => x.val) he)⟩
    let dest (x : FullBottom b top root) := (q x).target
    let oldIncl := X₀.corners_mono_aligned X₁ incl rfl
    let emb := oldCoreVertexEmbedding sites ω mark oldCut newCut hcut X₀.corners X₁.corners oldIncl
      X₀.corners_inside X₁.corners_inside
    let refs := V₁.markedProfileReferenceSigns z
    let O₁ := V₁.orientationFromSigns ω X₁.core (V₁.pathSignsOfHalfSigns ω refs)
    let G := V₁.directed ω X₁.core O₁
    let U := (G.grounded_existsUnique (V₁.reachesGround ω X₁.core O₁) (fun _ => 1)).exists.choose
    have hu : G.grounded U = fun _ => 1 :=
      (G.grounded_existsUnique (V₁.reachesGround ω X₁.core O₁) (fun _ => 1)).exists.choose_spec
    have hcore : select cut (fun i => (z i).1) (observedActiveBits V₁ ⟨z,refs⟩) = X₁.core := by
      refine (fullBoxMomentCoreRule_observed anchor hb₀ L K M slope cut ⟨z,refs⟩).trans ?_
      unfold PhysicalCellMeans.core
      congr 1
      exact (momentCellMeans_corners anchor hb₀ L K M slope hK transverse hne hs blank hnew).symm
    have htot : V₁.markedProfileOnesTotal (select cut) z = ∑ x, U x := by
      unfold markedProfileOnesTotal fairProfileOnesTotal
      change (let k := select cut (fun i => (z i).1) (observedActiveBits V₁ ⟨z,refs⟩)
              let O := V₁.orientationFromSigns ω k (V₁.pathSignsOfHalfSigns ω refs)
              let G' := V₁.directed ω k O
              ∑ x, (G'.grounded_existsUnique (V₁.reachesGround ω k O) (fun _ => 1)).exists.choose x) = _
      rw [hcore]
    rw [htot]
    haveI (i : s₀) : Nonempty (X₀.Lines i) := ⟨line i⟩
    have hloss : X₁.HasFaceLoss (K * B^((n+3)-2)) :=
      momentCellMeans_hasFaceLoss anchor hb₀ L K M slope hK transverse hne hs blank hnew
    have hexpand : X₁.Expands slope :=
      momentCellMeans_expands anchor hb₀ L K M slope hK transverse hne hs blank hnew
    obtain ⟨cell,_,hmle,htransfer⟩ :=
      PhysicalCellMeans.physicalOldMean_transfer_depth b n top hb hm root htop sites ω mark
        oldCut newCut hcut X₀ X₁ rfl (fullBox_cell_cover anchor) (face : ℝ)
        (by exact_mod_cast hface)
        (fun i j a _ => by exact_mod_cast X₁.sharedPorts_of_faceLoss hloss i j a)
        (fun i v _ => by exact_mod_cast X₁.outerPorts_of_faceLoss hloss i v.1) O₁ hslope hexpand
    letI : Fintype (V₁.Interior ω X₁.core) := V₁.instFintypeInterior ω X₁.core
    letI : Fintype (V₁.Arrow ω X₁.core O₁) := V₁.instFintypeArrow ω X₁.core O₁
    let m := @pushCellMass (V₁.Interior ω X₁.core) s₁ (V₁.instFintypeInterior ω X₁.core) cell (fun _ => 1)
    let mo := pushCellMass (dest ∘ start) m
    have hle (i : s₀) : mo i ≤ fixed i := pushCellMass_embed_le start dest m v (by positivity) hmle i
    let mean (u : V₁.Interior ω X₁.core → ℝ) (i : s₀) := X₀.mean (u ∘ emb) i
    have hmean (u) (hu : ∀ x, 0 ≤ u x) (i : s₀) : 0 ≤ mean u i :=
      physicalMean_nonneg X₀ (u ∘ emb) (fun x => hu (emb x)) i
    let all := @Finset.univ (V₁.Interior ω X₁.core) (V₁.instFintypeInterior ω X₁.core)
    have htransfer' (u : V₁.Interior ω X₁.core → ℝ) :
        ((∑ x ∈ all, u x) - ∑ i, mo i * mean u i)^2 ≤ err * G.energy u := by
      have he := htransfer u
      simp only [show X₁.maxMarks = L from rfl] at he
      refine le_of_eq_of_le ?_ (he.trans_eq ?_)
      · congr 1
      · rfl
    have hedge (e) (he : e ∈ edge) : OldSubnetworkEdge mark e.val := (Finset.mem_filter.mp he).2
    have hbudget (u : V₁.Interior ω X₁.core → ℝ) :
        (∑ i, fixed i * mean u i)^2 ≤ pay cut * G.energy u := by
      have he := PhysicalCellMeans.oldPhysicalMeans_grounding_budget sites ω mark oldCut newCut hcut s₀ X₀
        X₁.corners oldIncl X₁.corners_inside X₁.corners_disjoint line pick hslope hexpand₀
        O₀ O₁ edge hedge r hrep rate fixed u
      have hflags (i : s₀) : newCut (bond i) = cut (bond' i) := by
        simp only [newCut,V₁,sampleVolume]
        rw [dite_eq_left (show bond i ∈ internalBonds sites from (bond' i).property)]
      have hf : (fun i : s₀ => newCut (bond i)) = fun i => cut (bond' i) := funext hflags
      have hc : 16 * (X₀.maxMarks : ℝ) + 8 +
          128 * ((n+3 : ℕ) : ℝ)^2 * X₀.maxMarks * (X₀.maxMarks+1 : ℝ)^2 / slope^2 = K₀ := by
        rw [show X₀.maxMarks = L from rfl]
        dsimp only [K₀,H]
        ring
      change _ ≤ groundingBudget rate fixed r (fun i => newCut (bond i)) _ * _ at he
      rw [hf,hc] at he
      exact he
    let canonical := V₁.instFintypeInterior ω X₁.core
    have hrs := @DirectedNetwork.grounded_ones_le_oldMean_transfer _ _ _ _ canonical _ _
      G (V₁.reachesGround ω X₁.core O₁) mean mo fixed hle hmean err (pay cut)
      htransfer' hbudget U hu (add_nonneg herror (hpay cut))
    exact hrs
  calc
    _ ≤ ∫ c, 2*(err+pay c) ∂cutLaw sites rate := integral_mono Integrable.of_finite Integrable.of_finite hpoint
    _ = 2*(err+∫ c, pay c ∂cutLaw sites rate) := by
      rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,integral_const]
      simp
    _ ≤ _ := by
      rw [← hfixed]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hcost) (by norm_num)

end LorentzMirror.Moments
