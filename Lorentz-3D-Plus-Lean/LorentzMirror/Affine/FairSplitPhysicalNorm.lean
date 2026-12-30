import LorentzMirror.Affine.FairSignedSplit
import LorentzMirror.Affine.PosteriorMidpointDual
import LorentzMirror.Affine.PhysicalUnsignedSplit
import LorentzMirror.Affine.SelectedJumpLabels
import LorentzMirror.Moments.DirectedReach

open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
    (core : Finset (Site d)) (flags : V.sites → Bool)
    (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation ω s
local notation "C" => V.exposureCompression ω s core flags hblank
local notation "W" => V.exposure_feasible ω s core flags hblank
local notation "known" => V.exposureKnown ω core
local notation "N" => V.directed ω core (V.orientationFromSigns ω core s)
local notation "J" => V.exposureJumpLabelEquiv ω s core flags hblank hcore
set_option quotPrecheck false in
local notation "S" => (C).graph.supportGraph

def supportSite (v : V.Interior ω core ⊕ V.Terminal) : Option (Site d) :=
  v.elim (fun x => some x.val.val) (fun _ => none)

private theorem supportSite_activeTail (e : V.Jump ω core) :
    supportSite V ω core (V.activeTail ω core e) = V.vertexSite (V.tail ω core e) := by
  unfold Moments.CutVolume.activeTail
  split <;> rename_i x hx <;> exact congrArg V.vertexSite hx.symm

private theorem supportSite_tail (e : (C).Label) :
    supportSite V ω core ((N).tail (J e)) = (C).graph.tail e := by
  change supportSite V ω core (V.activeTail ω core (J e).val) = _
  rw [supportSite_activeTail,V.exposureJumpLabel_tail_site]

theorem supportSite_head (e : (C).Label) :
    supportSite V ω core ((N).head (J e)) = (C).graph.head e := by
  change supportSite V ω core (V.activeTail ω core (V.reverseJump ω core (J e).val)) = _
  rw [supportSite_activeTail]
  exact V.exposureJumpLabel_head_site ω s core flags hblank hcore e

private theorem exists_outgoing (x : V.Interior ω core) :
    ∃ e : V.Arrow ω core (V.orientationFromSigns ω core s), (N).tail e = .inl x := by
  by_contra! h
  have hd := (N).positive_outDegree (V.physicalOrientation_reachesSink ω core s) x
  simp [outDegree,outFlux,h] at hd

/-- Each occupied site in the supported posterior graph is exactly
one physical interior vertex, identified by its actual site. -/
noncomputable def physicalInteriorSupport :
    V.Interior ω core ≃ (C).graph.OccupiedSite := by
  let f (x : V.Interior ω core) : (C).graph.OccupiedSite :=
    ⟨x.val.val,by
      intro h
      obtain ⟨e,he⟩ := exists_outgoing V ω s core x
      let j := (J).symm e
      have hs := supportSite_tail V ω s core flags hblank hcore j
      change supportSite V ω core ((N).tail (J ((J).symm e))) = _ at hs
      rw [Equiv.apply_symm_apply, he] at hs
      exact h j hs.symm⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun a : (C).graph.OccupiedSite => a.val) h))
  · intro b
    have hb : ¬ ∀ e, (C).graph.tail e ≠ some b.val := b.property
    push Not at hb
    obtain ⟨e,he⟩ := hb
    have hs := supportSite_tail V ω s core flags hblank hcore e
    rw [he] at hs
    cases hd : (N).tail (J e) with
    | inl x =>
      rw [hd] at hs
      exact ⟨x,Subtype.ext (Option.some.inj hs)⟩
    | inr t => rw [hd] at hs; cases hs

local notation "i" => physicalInteriorSupport V ω s core flags hblank hcore

theorem support_tail (e : (C).Label) :
    (S).tail e = ((N).tail (J e)).elim (fun x => some (i x)) (fun _ => none) := by
  have hs := supportSite_tail V ω s core flags hblank hcore e
  cases ht : (N).tail (J e) with
  | inl x =>
    rw [ht] at hs
    exact ((C).graph.support_tail_iff e (i x)).mpr hs.symm
  | inr t =>
    rw [ht] at hs
    cases h : (S).tail e with
    | none => rfl
    | some u =>
      have h' := ((C).graph.support_tail_iff e u).mp h
      rw [← hs] at h'
      cases h'

theorem support_head (e : (C).Label) :
    (S).head e = ((N).head (J e)).elim (fun x => some (i x)) (fun _ => none) := by
  have hs := supportSite_head V ω s core flags hblank hcore e
  cases ht : (N).head (J e) with
  | inl x =>
    rw [ht] at hs
    exact ((C).graph.support_head_iff e (i x)).mpr hs.symm
  | inr t =>
    rw [ht] at hs
    cases h : (S).head e with
    | none => rfl
    | some u =>
      have h' := ((C).graph.support_head_iff e u).mp h
      rw [← hs] at h'
      cases h'

theorem support_physical_energy (u : (C).graph.OccupiedSite → ℝ) :
    (S).edgeEnergy u = (N).energy (u ∘ i) := by
  unfold ArrowGraph.edgeEnergy energy energyPair
  apply Finset.sum_equiv J (by simp)
  intro e _
  rw [support_head V ω s core flags hblank hcore,support_tail V ω s core flags hblank hcore]
  unfold gradient
  cases (N).head (J e) <;> cases (N).tail (J e) <;>
    simp [ArrowGraph.grounded,← sq] <;> ring

/-- The oriented report incidence charge is exactly the physical
charge. Boundary values are zero on both graphs, including jumps
between two terminal darts. -/
theorem support_physical_incidence (u : (C).graph.OccupiedSite → ℝ) (w : (C).Label → ℝ) :
    (∑ e, w e * (ArrowGraph.grounded u ((S).tail e) + ArrowGraph.grounded u ((S).head e))) =
      ∑ x, (u ∘ i) x *
        loadedCharge (incidenceCharge (N) LinearMap.id) (w ∘ (J).symm) x := by
  rw [pair_loadedCharge]
  simp only [pair_incidenceCharge,LinearMap.id_apply]
  apply Finset.sum_equiv J (by simp)
  intro e _
  rw [support_head V ω s core flags hblank hcore,support_tail V ω s core flags hblank hcore]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  cases (N).head (J e) <;> cases (N).tail (J e) <;> rfl

/-- On an actual oriented fair report the normalized signed split
cost is the precise physical grounded incidence dual energy. -/
theorem decodedFair_physical_split_exact_dual (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (known) (W))) ≠ 0)
    (w : (C).Label → ℝ) :
    let r := loadedCharge (incidenceCharge (N) LinearMap.id) (w ∘ (J).symm)
    let D := dualEnergy (N) (V.reachesGround ω core (V.orientationFromSigns ω core s)) r
    (∑ X : ((C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known)),
      ((B).fairJointAtom flags (known) (W) p X).toReal *
      (let η := decodedFairEnvironment V ω s core flags hblank X
       let label := (decodedFair_pathSquare_identified V ω s core flags hblank hcore w X).choose
       ∑ q : V.PathRepresentative η,
         (∑ e, if Affine.CutVolume.fullPathLabel V η core (label e).val = q then w e else 0)^2)) ≤
      (∑ e, (w e)^2) + D := by
  dsimp only
  apply decodedFair_physical_signed_split V ω s core flags hblank hcore p hpos w _
  · exact (N).energy_nonneg _
  · intro u
    rw [support_physical_incidence V ω s core flags hblank hcore,
      support_physical_energy V ω s core flags hblank hcore]
    exact pair_le_dualEnergy (N) _ _ _

include hcore in
/-- The oriented posterior bound in the common unsigned arrow labels.
The signed load depends only on the report's direction at the reference
dart. The squared diagonal retains precisely the unsigned coefficients. -/
theorem decodedFair_common_unsigned_split (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (known) (W))) ≠ 0)
    (R : V.Orientation ω core) (w : V.Arrow ω core R → ℝ) :
    let O := V.orientationFromSigns ω core s
    let load := fun e : V.Arrow ω core R => w e * Moments.CutVolume.realSign (O.forward e.val)
    let G := V.directed ω core R
    let D := dualEnergy G (V.reachesGround ω core R)
      (loadedCharge (incidenceCharge G LinearMap.id) load)
    (∑ X : ((C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known)),
      ((B).fairJointAtom flags (known) (W) p X).toReal *
      (let η := decodedFairEnvironment V ω s core flags hblank X
       let H := decodedFair_sameUnsigned V ω s core flags hblank X
       ∑ q : V.PathRepresentative η,
         (∑ e : V.Arrow ω core R,
           if Affine.CutVolume.fullPathLabel V η core (H.jump e.val) = q then load e else 0)^2)) ≤
      (∑ e, (w e)^2) + D := by
  intro O load G D
  let A := Affine.CutVolume.arrowEquiv V ω core R O
  let weights : (C).Label → ℝ := load ∘ A.symm ∘ (J).toFun
  have h := decodedFair_physical_split_exact_dual V ω s core flags hblank hcore p hpos weights
  have hweights : weights ∘ (J).symm = load ∘ A.symm := by
    funext e
    simp [weights]
  have hdual : dualEnergy (N) (V.reachesGround ω core O)
      (loadedCharge (incidenceCharge (N) LinearMap.id) (weights ∘ (J).symm)) = D := by
    rw [hweights]
    exact Affine.CutVolume.dualIncidence_changeArrow V ω core R O LinearMap.id load
  have hcoeff (e : V.Arrow ω core R) : weights ((J).symm (A e)) = load e := by
    change load (A.symm ((J) ((J).symm (A e)))) = load e
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hdiag : (∑ e, (weights e)^2) = ∑ e, (w e)^2 := by
    symm
    apply Finset.sum_equiv (A.trans (J).symm)
    · simp
    · intro e _
      rw [Equiv.trans_apply, hcoeff]
      change (w e)^2 = (w e * Moments.CutVolume.realSign (O.forward e.val))^2
      cases O.forward e.val <;> simp [Moments.CutVolume.realSign]
  dsimp only at h
  rw [hdual, hdiag] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro X _
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_equiv (A.trans (J).symm)
  · simp
  · intro e _
    simp only [Equiv.trans_apply, hcoeff]
    have he := decodedFair_label_eq_common V ω s core flags hblank hcore weights X ((J).symm (A e))
    dsimp only at he
    rw [Equiv.apply_symm_apply] at he
    rw [he]
    let η := decodedFairEnvironment V ω s core flags hblank X
    let H := decodedFair_sameUnsigned V ω s core flags hblank X
    have hl : Affine.CutVolume.fullPathLabel V η core (H.jump (A e).val) =
        Affine.CutVolume.fullPathLabel V η core (H.jump e.val) := by
      change Affine.CutVolume.fullPathLabel V η core
        (H.jump (Affine.CutVolume.changeArrow V ω core R O e).val) = _
      by_cases hf : O.forward e.val = true
      · simp [Affine.CutVolume.changeArrow, hf]
      · simp only [Affine.CutVolume.changeArrow, dite_eq_right hf, H.jump_reverse]
        exact fullPathLabel_reverse V η core (H.jump e.val)
    rw [hl]

end LorentzMirror.Affine.Raw
