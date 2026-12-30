import LorentzMirror.Affine.PhysicalUnsignedSplit
import LorentzMirror.Affine.PhysicalWindowEdges
import LorentzMirror.Affine.ExteriorReports
import LorentzMirror.Moments.PhysicalExposureBridge

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω η : Environment d) (core : Finset (Site d))

/-- This report forgets directions and the hidden core matching.
It keeps the active dart mask and the outside-core matching. -/
structure SameUnsignedExposure : Prop where
  outside : ∀ x ∈ V.sites, x ∉ core → ω x = η x
  active : ∀ x : V.PortAt, V.Active ω (.inl x) ↔ V.Active η (.inl x)

namespace SameUnsignedExposure

variable {V ω η core}
  (h : SameUnsignedExposure V ω η core)

include h in
theorem symm : SameUnsignedExposure V η ω core :=
  ⟨fun x hx hc => (h.outside x hx hc).symm, fun x => (h.active x).symm⟩

include h in
theorem active_dart (x : V.Dart) : V.Active ω x ↔ V.Active η x := by
  cases x with
  | inl x => exact h.active x
  | inr t => exact iff_of_true (V.terminal_active ω t) (V.terminal_active η t)

private def erasedJump (ω : Environment d) (e : V.Jump ω core) : ErasedLink V ω core :=
  ⟨e.val.val,congrArg Subtype.val e.property⟩

private theorem erasedJump_reverse (ω : Environment d) (e : V.Jump ω core) :
    erasedJump (core := core) ω (V.reverseJump ω core e) =
      (erasedAlternating V ω core).opposite (erasedJump ω e) := by
  obtain ⟨j, hj, _, hr, _⟩ := activeJump_of_erasedTrace V ω core (erasedJump ω e) e.val.property
  have he : j = e := Subtype.ext (Subtype.ext hj)
  subst j
  exact Subtype.ext hr

private def altEquiv {X : Type*} {A B : Alternating X} (he : A = B) : A.Stop ≃ B.Stop := by
  subst B
  exact Equiv.refl _

private theorem altEquiv_val {X : Type*} {A B : Alternating X} (he : A = B) (e : A.Stop) :
    (altEquiv he e).val = e.val := by
  subst B
  rfl

private theorem altEquiv_reverse {X : Type*} [Finite X] {A B : Alternating X}
    (he : A = B) (e : A.Stop) : altEquiv he (A.opposite e) = B.opposite (altEquiv he e) := by
  subst B
  rfl

private noncomputable def erasedEquiv : ErasedLink V ω core ≃ ErasedLink V η core :=
  altEquiv (Raw.erasedAlternating_congr V ω η core h.outside)

private theorem erasedEquiv_val (e : ErasedLink V ω core) : (h.erasedEquiv e).val = e.val :=
  altEquiv_val _ e

private theorem erasedEquiv_reverse (e : ErasedLink V ω core) :
    h.erasedEquiv ((erasedAlternating V ω core).opposite e) =
      (erasedAlternating V η core).opposite (h.erasedEquiv e) :=
  altEquiv_reverse _ e

/-- Recover a physical jump in any completion with the same unsigned
report. Its underlying initial dart is kept verbatim. -/
noncomputable def jump (e : V.Jump ω core) : V.Jump η core :=
  let r := h.erasedEquiv (erasedJump ω e)
  ⟨⟨r.val,(h.active_dart _).mp ((h.erasedEquiv_val (erasedJump ω e)).symm ▸ e.val.property)⟩,
    Subtype.ext r.property⟩

@[simp] theorem jump_val (e : V.Jump ω core) : (h.jump e).val.val = e.val.val :=
  h.erasedEquiv_val _

theorem jump_reverse (e : V.Jump ω core) :
    h.jump (V.reverseJump ω core e) = V.reverseJump η core (h.jump e) := by
  apply Subtype.ext
  apply Subtype.ext
  change (h.erasedEquiv (erasedJump ω (V.reverseJump ω core e))).val =
    (erasedJump η (V.reverseJump η core (h.jump e))).val
  rw [erasedJump_reverse,erasedJump_reverse,h.erasedEquiv_reverse]
  rfl

noncomputable def jumpEquiv : V.Jump ω core ≃ V.Jump η core :=
  ⟨h.jump,h.symm.jump,
    fun e => Subtype.ext (Subtype.ext (by simp)),
    fun e => Subtype.ext (Subtype.ext (by simp))⟩

theorem tail_jump (e : V.Jump ω core) : V.tail η core (h.jump e) = V.tail ω core e :=
  congrArg V.endpoint (h.jump_val e)

noncomputable def interior (x : V.Interior ω core) : V.Interior η core :=
  ⟨x.val,h.jump x.property.choose,(h.tail_jump _).trans x.property.choose_spec⟩

noncomputable def interiorEquiv : V.Interior ω core ≃ V.Interior η core :=
  ⟨h.interior,h.symm.interior,fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩

theorem activeTail_jump (e : V.Jump ω core) :
    V.activeTail η core (h.jump e) =
      (V.activeTail ω core e).map h.interior id := by
  let forget {ζ : Environment d} := Sum.map (Subtype.val : V.Interior ζ core → _) (id : V.Terminal → _)
  have hi : Function.Injective (forget (ζ := η)) := Sum.map_injective.mpr
    ⟨Subtype.val_injective, Function.injective_id⟩
  have hf {ζ : Environment d} (j : V.Jump ζ core) :
      forget (V.activeTail ζ core j) = V.tail ζ core j := by
    unfold Moments.CutVolume.activeTail
    split <;> rename_i x hx <;> exact hx.symm
  apply hi
  rw [hf,h.tail_jump,← hf]
  cases V.activeTail ω core e <;> rfl

/-- Read an oriented report on the fixed reference darts. -/
noncomputable def pullOrientation (O : V.Orientation η core) : V.Orientation ω core where
  forward e := O.forward (h.jump e)
  reverse_forward e := by rw [h.jump_reverse,O.reverse_forward]

noncomputable def pullArrowEquiv (O : V.Orientation η core) :
    V.Arrow ω core (h.pullOrientation O) ≃ V.Arrow η core O where
  toFun e := ⟨h.jump e.val,e.property⟩
  invFun e := ⟨h.jumpEquiv.symm e.val,by
    change O.forward (h.jumpEquiv (h.jumpEquiv.symm e.val)) = true
    rw [Equiv.apply_symm_apply]
    exact e.property⟩
  left_inv e := Subtype.ext (h.jumpEquiv.symm_apply_apply e.val)
  right_inv e := Subtype.ext (h.jumpEquiv.apply_symm_apply e.val)

variable (O : V.Orientation η core)

local notation "G" => V.directed ω core (h.pullOrientation O)
local notation "G'" => V.directed η core O
local notation "A" => h.pullArrowEquiv O
local notation "J" => h.interiorEquiv

theorem pullArrow_tail (e : V.Arrow ω core (h.pullOrientation O)) :
    (G').tail (A e) = ((G).tail e).map J id := h.activeTail_jump e.val

theorem pullArrow_head (e : V.Arrow ω core (h.pullOrientation O)) :
    (G').head (A e) = ((G).head e).map J id := by
  change V.activeTail η core (V.reverseJump η core (h.jump e.val)) =
    (V.activeTail ω core (V.reverseJump ω core e.val)).map J id
  rw [← h.jump_reverse]
  exact h.activeTail_jump _

private theorem zeroExtend_pull (t : V.Interior ω core → ℝ)
    (v : V.Interior ω core ⊕ V.Terminal) :
    zeroExtend (t ∘ (J).symm) (v.map J (id : V.Terminal → _)) = zeroExtend t v := by
  cases v <;> simp

theorem pull_energy (t : V.Interior ω core → ℝ) :
    (G').energy (t ∘ (J).symm) = (G).energy t := by
  unfold energy energyPair
  symm
  apply Finset.sum_equiv A (by simp)
  intro e _
  simp only [gradient,pullArrow_head,pullArrow_tail,zeroExtend_pull]

theorem pull_pair_loadedCharge (a : V.Arrow ω core (h.pullOrientation O) → ℝ)
    (t : V.Interior ω core → ℝ) :
    (∑ y, (t ∘ (J).symm) y * loadedCharge (incidenceCharge (G') LinearMap.id) (a ∘ (A).symm) y) =
      ∑ x, t x * loadedCharge (incidenceCharge (G) LinearMap.id) a x := by
  rw [pair_loadedCharge,pair_loadedCharge]
  simp only [pair_incidenceCharge,LinearMap.id_apply]
  symm
  apply Finset.sum_equiv A (by simp)
  intro e _
  simp only [Function.comp_apply,Equiv.symm_apply_apply,pullArrow_head,pullArrow_tail,zeroExtend_pull]

private theorem dual_le_of_pair {X Y Z : Type*} [Fintype X] [Fintype Z]
    (N : DirectedNetwork X Y Z) (hg : N.ReachesGround) (r : X → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (test : ∀ t, |∑ x, t x * r x| ≤ √C * √(N.energy t)) :
    dualEnergy N hg r ≤ C := by
  apply dualEnergy_le_of_pair_sq N hg _ C hC
  intro t
  have h := test t
  have hpos : 0 ≤ √C * √(N.energy t) := by positivity
  have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt hC,Real.sq_sqrt (N.energy_nonneg t)] at ht

/-- A common unsigned report fixes the exact incidence dual norm,
even across completions with different hidden core matchings. -/
theorem pull_dual_incidence (a : V.Arrow ω core (h.pullOrientation O) → ℝ) :
    dualEnergy (G') (V.reachesGround η core O)
      (loadedCharge (incidenceCharge (G') LinearMap.id) (a ∘ (A).symm)) =
    dualEnergy (G) (V.reachesGround ω core (h.pullOrientation O))
      (loadedCharge (incidenceCharge (G) LinearMap.id) a) := by
  let r := loadedCharge (incidenceCharge (G) LinearMap.id) a
  let r' := loadedCharge (incidenceCharge (G') LinearMap.id) (a ∘ (A).symm)
  let D := dualEnergy (G) (V.reachesGround ω core (h.pullOrientation O)) r
  let D' := dualEnergy (G') (V.reachesGround η core O) r'
  have hD : 0 ≤ D := (G).energy_nonneg _
  have hD' : 0 ≤ D' := (G').energy_nonneg _
  change D' = D
  apply le_antisymm
  · apply dual_le_of_pair _ _ _ _ hD
    intro t
    let u := t ∘ J
    have he : u ∘ (J).symm = t := by funext x; simp [u]
    rw [← he,h.pull_pair_loadedCharge O a u,h.pull_energy O u]
    exact pair_le_dualEnergy (G) _ r u
  · apply dual_le_of_pair _ _ _ _ hD'
    intro t
    rw [← h.pull_pair_loadedCharge O a t,← h.pull_energy O t]
    exact pair_le_dualEnergy (G') _ r' (t ∘ (J).symm)

/-- One reference arrow label survives both a change of hidden
matching and a change of orientation. -/
noncomputable def referenceArrowEquiv (R : V.Orientation ω core) :
    V.Arrow ω core R ≃ V.Arrow η core O :=
  (arrowEquiv V ω core R (h.pullOrientation O)).trans (h.pullArrowEquiv O)

/-- Transport the report's signed weights all the way back to the
single common unsigned graph used by the covariance test. -/
theorem reference_dual_incidence (R : V.Orientation ω core) (a : V.Arrow ω core R → ℝ) :
    dualEnergy (G') (V.reachesGround η core O)
      (loadedCharge (incidenceCharge (G') LinearMap.id) (a ∘ (h.referenceArrowEquiv O R).symm)) =
    dualEnergy (V.directed ω core R) (V.reachesGround ω core R)
      (loadedCharge (incidenceCharge (V.directed ω core R) LinearMap.id) a) := by
  let E := arrowEquiv V ω core R (h.pullOrientation O)
  have he : a ∘ (h.referenceArrowEquiv O R).symm = (a ∘ E.symm) ∘ (A).symm := rfl
  rw [he,h.pull_dual_incidence O (a ∘ E.symm)]
  exact dualIncidence_changeArrow V ω core R (h.pullOrientation O) LinearMap.id a

/-- The actual report consisting of the known outside pairs and the
active incidences identifies a common unsigned completion class. -/
theorem of_reports (s : V.PathSigns ω) (t : V.PathSigns η)
    (ha : ∀ x : V.PortAt, (V.exposureBoxOrientation ω s).active x.state ↔
      (V.exposureBoxOrientation η t).active x.state)
    (hk : V.exposureKnown ω core = V.exposureKnown η core) :
    SameUnsignedExposure V ω η core := by
  constructor
  · intro x hx hc
    apply Subtype.ext
    funext v
    have he := congrFun (congrFun hk ⟨x,hx⟩) v
    simpa only [Moments.CutVolume.exposureKnown,ite_eq_right hc,Option.some.injEq] using he
  · intro x
    rw [← V.exposureBoxOrientation_active ω s, ← V.exposureBoxOrientation_active η t]
    exact ha x

private theorem outward_of_active_site {ζ : Environment d} (s : V.PathSigns ζ)
    (a : V.ActiveDart ζ) (x : V.PortAt) (hx : a.val = .inl x) :
    (V.exposureBoxOrientation ζ s).outward x.state ↔ s.forward (V.pathEntry ζ a) = true := by
  have ha : V.Active ζ (.inl x) := hx ▸ a.property
  let b : Retention.ActiveHalf ζ V.sites V.cuts :=
    ⟨x.state, x.1.property, (V.active_iff_retention ζ x).mp ha⟩
  have he : V.activeHalfDart ζ b = a := Subtype.ext hx.symm
  change (∃ hb : x.1.val ∈ V.sites ∧ _, (V.physicalHalfSigns ζ s).sign ⟨x.state,hb⟩ = true) ↔ _
  rw [← he]
  exact ⟨fun ⟨hb,hs⟩ => hs,fun hs => ⟨b.property,hs⟩⟩

theorem forward_eq_of_report (s : V.PathSigns ω) (t : V.PathSigns η)
    (hreport : V.exposureBoxOrientation ω s = V.exposureBoxOrientation η t)
    (e : V.Jump ω core) :
    (V.orientationFromSigns η core t).forward (h.jump e) =
      (V.orientationFromSigns ω core s).forward e := by
  have he : (h.jump e).val.val = e.val.val := h.jump_val e
  change t.forward (V.pathEntry η (h.jump e).val) = s.forward (V.pathEntry ω e.val)
  cases hd : e.val.val with
  | inl x =>
    apply Bool.eq_iff_iff.mpr
    rw [← outward_of_active_site s e.val x hd,
      ← outward_of_active_site t (h.jump e).val x (he.trans hd),hreport]
  | inr a =>
    let eω := (V.alternating ω ∅).cross e.val
    let eη := (V.alternating η ∅).cross (h.jump e).val
    have hω : eω.val = .inl a.val := by
      change V.cross e.val.val = _
      rw [hd]
      rfl
    have hη : eη.val = .inl a.val := by
      change V.cross (h.jump e).val.val = _
      rw [he,hd]
      rfl
    have hb : t.forward (V.pathEntry η eη) = s.forward (V.pathEntry ω eω) := by
      apply Bool.eq_iff_iff.mpr
      rw [← outward_of_active_site s eω a.val hω, ← outward_of_active_site t eη a.val hη,hreport]
    change t.forward (V.pathEntry η ((V.alternating η ∅).cross (h.jump e).val)) =
      s.forward (V.pathEntry ω ((V.alternating ω ∅).cross e.val)) at hb
    rw [V.pathEntry_cross,V.pathEntry_cross,t.opposite_forward,s.opposite_forward] at hb
    simpa only [Bool.not_not] using congrArg Bool.not hb

/-- Reading directions on fixed reference darts factors through the
oriented report, for both interior and terminal darts. -/
theorem pullOrientation_eq_of_report (s : V.PathSigns ω) (t : V.PathSigns η)
    (hreport : V.exposureBoxOrientation ω s = V.exposureBoxOrientation η t) :
    h.pullOrientation (V.orientationFromSigns η core t) = V.orientationFromSigns ω core s := by
  have extFord {u v : V.Orientation ω core} (hf : u.forward = v.forward) : u = v := by
    cases u
    cases v
    congr
  exact extFord (funext (h.forward_eq_of_report s t hreport))

end SameUnsignedExposure

end LorentzMirror.Affine.CutVolume
