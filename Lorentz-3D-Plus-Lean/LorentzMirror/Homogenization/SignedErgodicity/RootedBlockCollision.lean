import LorentzMirror.Affine.FullBoxOriginalKineticPair
import LorentzMirror.Homogenization.SignedErgodicity.CollisionChart
import LorentzMirror.Homogenization.SignedErgodicity.BlockAncestorCount
import LorentzMirror.Homogenization.RootedZeroCutLongJumpLaw
import LorentzMirror.Homogenization.SignedErgodicity.UnsignedCorrelation

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open Moments Retention Affine.Raw
open Moments.CutVolume

variable {b d B : ℕ} [NeZero B] [NeZero b]

/-- For arbitrary original marks and matchings, the uncut ambient
retention calculation uses exactly the finite report's core. -/
theorem uncenteredMarkedGridCore_eq_kinetic (top L K M : ℕ) (slope : ℝ)
    (field : Site d → Bool × Matching d) :
    let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
    let sites := cellSites anchor (B*b^top)
    uncenteredMarkedGridCore (B := B) (b := b) L M K slope
      (fun x => (field x).1) (fun x => (field x).2) (fun _ => false) top =
        fullBoxKineticCore anchor (NeZero.pos b) L K M slope (sites.restrict field,fun _ => false) := by
  intro anchor sites
  let V := sampleVolume sites (fun _ => false)
  let w := sites.restrict field
  let ω : Environment d := fun x => (field x).2
  let η := profileEnvironment sites w
  have hs : cube d (B*b^top) = sites := cube_eq_cellSites_centered _ _
  have hcut : V.cut = (fun _ => false) :=
    congrArg CutVolume.cut (sampleVolume_false_cuts sites)
  have hlocal (x : Site d) (hx : x ∈ sites) :
      field x = (Moments.sampleMark w x,η x) := by
    simp [w,η,Moments.sampleMark,profileEnvironment,extendSample,hx]
  have hω (x : Site d) (hx : x ∈ V.sites) : ω x = η x :=
    congrArg Prod.snd (hlocal x hx)
  have hact (a : State d) (ha : a.1 ∈ cube d (B*b^top)) :
      Active ω (keptBonds (cube d (B*b^top)) (cutSet (fun _ => false))) a ↔
        Active η (keptBonds (cube d (B*b^top)) (cutSet V.cut)) a := by
    rw [hs,← hcut]
    exact active_boxMatching_congr V ω η hω a.1 (show a.1 ∈ sites from hs ▸ ha) a.2
  let u : FairProfile V.sites V.cuts := ⟨w,V.markedProfileReferenceSigns w⟩
  exact (uncenteredMarkedGridCore_congr_active b top (NeZero.pos b) L K M slope _ _ ω η _ _
    (fun x hx => congrArg Prod.fst (hlocal x (hs ▸ hx))) hact).trans
    ((uncenteredMarkedGridCore_eq_report b top (NeZero.pos b) L K M slope (fun _ => false) u).trans
      (fullBoxMomentCoreRule_observed anchor (NeZero.pos b) L K M slope (fun _ => false) u))

/-- The actual core count in a fixed block about the root is
eventually bounded by the finite ambient-box count centered at the
same uniform root, with the ambient field obtained by the exact
translation of the original rooted field. -/
theorem ae_zeroBlockCollision_eventually_le (hb : 1 < b) (p : ℝ)
    (L K M : ℕ) (slope : ℝ) (R : ℕ) :
    ∀ᵐ z ∂unsignedZeroLaw b d p, ∀ᶠ top in atTop,
      let digits := fun j k => z.1 (j,k)
      let c := digitAmbientRoot digits top
      let x := ambientCellCorner B c
      let field := fun y => z.2 (-x+y)
      let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
      let sites := cellSites anchor (B*b^top)
      let V := sampleVolume sites (fun _ => false)
      let core := fullBoxKineticCore anchor (NeZero.pos b) L K M slope
        (sites.restrict field,fun _ => false)
      let region := cellSites x (B*R)
      zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M K slope z)
        (cellSites 0 (B*R) ×ˢ (Finset.univ : Finset (Port d))) ≤
        (selectedSamePathPairs V (fun y => (field y).2) core region).card := by
  let μ := unsignedZeroLaw b d p
  have hm : MeasurePreserving (Prod.fst : RootedZeroCutSample b d → _) μ (gridDigitLaw b d) := by
    letI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
    exact measurePreserving_fst (μ := gridDigitLaw b d) (ν := markedEnvironmentLaw d p)
  filter_upwards [hm.quasiMeasurePreserving.ae
    (digitRootBox_exhausts_ae (b := b) (d := d) (B := B) hb (NeZero.pos B))] with z hz
  let digits := fun j k => z.1 (j,k)
  let ω : Environment d := fun y => (z.2 y).2
  let region := cellSites (0 : Site d) (B*R)
  let S := region ×ˢ (Finset.univ : Finset (Port d))
  let cores := finiteMarkedGridCore (B := B) L M K slope (fun y => (z.2 y).1) ω digits (fun _ => false)
  have hlim := eventually_zeroCoreCollisionCount_le ω
    (zeroSampleCore (B := B) L M K slope z) S region (fun a ha => (Finset.mem_product.mp ha).1)
    (digitRootBox B digits) (fun _ _ => false) cores hz (fun _ => Eventually.of_forall fun _ => rfl)
    (fun _ hx => hx)
  filter_upwards [hlim] with top htop
  dsimp only
  let c := digitAmbientRoot digits top
  let x := ambientCellCorner B c
  let field := fun y => z.2 (-x+y)
  let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
  let sites := cellSites anchor (B*b^top)
  let V := sampleVolume sites (fun _ => false)
  let core := fullBoxKineticCore anchor (NeZero.pos b) L K M slope (sites.restrict field,fun _ => false)
  let ξ : Environment d := fun y => (field y).2
  let reg := cellSites x (B*R)
  have hreg : rebaseBox reg x = region := by
    ext y
    rw [mem_rebaseBox]
    simp only [reg,region,mem_cellSites_iff_coordinates,Pi.add_apply,Pi.zero_apply]
    exact forall_congr' fun i => by constructor <;> intro h <;> omega
  have hxV : rebaseVolume V x = CutVolume.mk (digitRootBox B digits top) (fun _ => false) := by
    rw [show V = _ from sampleVolume_false_cuts sites]
    change CutVolume.mk (rebaseBox sites x) (fun _ => false) = _
    have hbEq : cube d (B*b^top) = sites := cube_eq_cellSites_centered _ _
    rw [← hbEq]
    rfl
  have hfield : (fun y => (field (x+y)).1) = fun y => (z.2 y).1 := by
    funext y
    simp [field,← add_assoc]
  have hmatch : translate x ξ = ω := by
    funext y
    simp [translate,ξ,ω,field,← add_assoc]
  have hcore := finiteMarkedGridCore_eq_rebase_uncentered (B := B) L M K slope
    (fun y => (field y).1) ξ (fun _ => false) digits top
  dsimp only at hcore
  change finiteMarkedGridCore (B := B) L M K slope (fun y => (field (x+y)).1)
    (translate x ξ) digits (fun _ => false) top = _ at hcore
  rw [hfield,hmatch,uncenteredMarkedGridCore_eq_kinetic (b := b) top L K M slope field] at hcore
  have hr : rebaseBox core x = cores top := hcore.symm
  have hp := selectedSamePathPairs_rebase_le V ξ core reg x
  rw [hxV,hmatch,hr,hreg] at hp
  exact htop.trans hp

end LorentzMirror.Homogenization
