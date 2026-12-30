import LorentzMirror.Affine.UnsignedPosteriorFibre

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume.SameUnsignedExposure

open Moments DirectedNetwork

variable {d : ℕ} {V : CutVolume d} {ω η ζ : Environment d} {core : Finset (Site d)}

theorem trans (H : SameUnsignedExposure V ω η core) (K : SameUnsignedExposure V η ζ core) :
    SameUnsignedExposure V ω ζ core :=
  ⟨fun x hx hc => (H.outside x hx hc).trans (K.outside x hx hc), fun x => (H.active x).trans (K.active x)⟩

theorem jump_trans (H : SameUnsignedExposure V ω η core) (K : SameUnsignedExposure V η ζ core)
    (e : V.Jump ω core) :
    (H.trans K).jump e = K.jump (H.jump e) := by
  apply Subtype.ext
  apply Subtype.ext
  simp

variable (H : SameUnsignedExposure V ω η core) (R : V.Orientation ω core)

/-- Transport reference directions as well as the labels. This differs
from reorienting arrows to the direction observed in the posterior. -/
noncomputable def fixedReferenceEquiv :
    V.Arrow ω core R ≃ V.Arrow η core (H.symm.pullOrientation R) :=
  (H.symm.pullArrowEquiv R).symm

theorem fixedReferenceEquiv_jump (e : V.Arrow ω core R) :
    (H.fixedReferenceEquiv R e).val = H.jump e.val := by
  have he : H.symm.jump (H.fixedReferenceEquiv R e).val = e.val := by
    exact congrArg Subtype.val ((H.symm.pullArrowEquiv R).apply_symm_apply e)
  apply Subtype.ext
  apply Subtype.ext
  calc
    _ = (H.symm.jump (H.fixedReferenceEquiv R e).val).val.val := by rw [H.symm.jump_val]
    _ = _ := by rw [he, H.jump_val]

theorem fixedReference_dual (a : V.Arrow ω core R → ℝ) :
    let G := V.directed ω core R
    let G' := V.directed η core (H.symm.pullOrientation R)
    dualEnergy G' (V.reachesGround η core (H.symm.pullOrientation R))
      (loadedCharge (incidenceCharge G' LinearMap.id) (a ∘ (H.fixedReferenceEquiv R).symm)) =
    dualEnergy G (V.reachesGround ω core R)
      (loadedCharge (incidenceCharge G LinearMap.id) a) := by
  dsimp only
  let E := H.symm.pullArrowEquiv R
  have he : (a ∘ E) ∘ E.symm = a := by funext e; simp
  have h := H.symm.pull_dual_incidence R (a ∘ E)
  rw [he] at h
  exact h.symm

end LorentzMirror.Affine.CutVolume.SameUnsignedExposure

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork
open Affine.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω η : Environment d) (s : V.PathSigns η)
    (core : Finset (Site d)) (H : SameUnsignedExposure V ω η core)
    (flags : V.sites → Bool)
    (hblank : ∀ x, flags x = false → η x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation η s
local notation "C" => V.exposureCompression η s core flags hblank
local notation "W" => V.exposure_feasible η s core flags hblank
local notation "known" => V.exposureKnown η core

include hcore in
/-- On an oriented report, the reference matching may come from any
sample in its unsigned fibre. The reindexing keeps the same signed
weights, exact diagonal and grounded dual on that reference graph. -/
theorem decodedFair_fixedReference_split (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (known) (W))) ≠ 0)
    (R : V.Orientation ω core) (w : V.Arrow ω core R → ℝ) :
    let O := V.orientationFromSigns η core s
    let load := fun e : V.Arrow ω core R => w e * Moments.CutVolume.realSign (O.forward (H.jump e.val))
    let G := V.directed ω core R
    let D := dualEnergy G (V.reachesGround ω core R) (loadedCharge (incidenceCharge G LinearMap.id) load)
    (∑ X : ((C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known)),
      ((B).fairJointAtom flags (known) (W) p X).toReal *
      (let ζ := decodedFairEnvironment V η s core flags hblank X
       let K := decodedFair_sameUnsigned V η s core flags hblank X
       ∑ q : V.PathRepresentative ζ,
         (∑ e : V.Arrow ω core R,
           if fullPathLabel V ζ core ((H.trans K).jump e.val) = q then load e else 0)^2)) ≤
      (∑ e, (w e)^2) + D := by
  intro O load G D
  let R' := H.symm.pullOrientation R
  let E := H.fixedReferenceEquiv R
  let w' := w ∘ E.symm
  have h := decodedFair_common_unsigned_split V η s core flags hblank hcore p hpos R' w'
  dsimp only at h
  have hload : (fun e : V.Arrow η core R' => w' e * Moments.CutVolume.realSign (O.forward e.val)) =
      load ∘ E.symm := by
    funext e
    change w' e * Moments.CutVolume.realSign (O.forward e.val) =
      w' e * Moments.CutVolume.realSign (O.forward (H.jump (E.symm e).val))
    rw [← H.fixedReferenceEquiv_jump R, E.apply_symm_apply]
  rw [hload, H.fixedReference_dual R load] at h
  have hdiag : (∑ e, (w' e)^2) = ∑ e, (w e)^2 := by
    symm
    apply Finset.sum_equiv E
    · simp
    · intro e _
      simp [w']
  rw [hdiag] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro X _
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_equiv E
  · simp
  · intro e _
    have hw := congrFun hload (E e)
    simp only [Function.comp_apply, E.symm_apply_apply] at hw
    rw [hw]
    rw [show (E e).val = H.jump e.val from H.fixedReferenceEquiv_jump R e]
    rw [SameUnsignedExposure.jump_trans]

end LorentzMirror.Affine.Raw
