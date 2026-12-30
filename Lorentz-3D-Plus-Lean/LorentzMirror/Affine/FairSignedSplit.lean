import LorentzMirror.Affine.FairPhysicalRealization
import LorentzMirror.Affine.MidpointGreen
import LorentzMirror.Affine.CommonUnsignedExposure

open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention MeasureTheory

variable {d : ℕ} (V : CutVolume d)

/-- The physical same-path square with arbitrary signed weights,
indexed by the actual reported first-return arrows. -/
noncomputable def physicalReportedPathSquare
    (ω : Environment d) (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)
    (w : (V.exposureCompression ω s core flags hblank).Label → ℝ) : ℝ :=
  ∑ q : V.PathRepresentative ω,
    (∑ e, if Affine.CutVolume.fullPathLabel V ω core
        ((V.exposureJumpLabelEquiv ω s core flags hblank hcore) e).val = q then w e else 0)^2

private theorem grouped_signed_square {E R : Type*} [Fintype E] [Fintype R] [DecidableEq R]
    (f : E → R) (w : E → ℝ) :
    (∑ q : R, (∑ e, if f e = q then w e else 0)^2) =
      ∑ e, ∑ j, if f e = f j then w e * w j else 0 := by
  simp only [pow_two,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have he (q : R) :
      (if f e = q then w e else 0) * (if f j = q then w j else 0) =
        if f e = q then (if f e = f j then w e * w j else 0) else 0 := by
    by_cases h : f e = q
    · subst q
      by_cases h' : f e = f j
      · simp [h']
      · simp [h',Ne.symm h']
    · simp [h]
  simp_rw [he]
  rw [Finset.sum_eq_single (f e)]
  · simp only [ite_true]
  · intro q _ hq
    simp only [ite_eq_right (Ne.symm hq)]
  · simp

/-- The exact signed mass matches the supported-completion square
sample by sample. Each term uses the original directed arrow label. -/
theorem physicalReportedPathSquare_eq_support
    (ω : Environment d) (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)
    (P : (V.exposureBoxOrientation ω s).ActiveCompletions flags (V.exposureKnown ω core))
    (hP : (V.exposureBoxOrientation ω s).Realizes ω P.val)
    (w : (V.exposureCompression ω s core flags hblank).Label → ℝ) :
    let B := V.exposureBoxOrientation ω s
    let W := V.exposure_feasible ω s core flags hblank
    let C := V.exposureCompression ω s core flags hblank
    let Q : C.graph.supportGraph.AcyclicAssignments := B.supportedCompletionsEquiv flags (V.exposureKnown ω core) W
      (B.compressedCompletionsEquiv flags (V.exposureKnown ω core) W P)
    physicalReportedPathSquare V ω s core flags hblank hcore w =
      ∑ z, (C.graph.supportGraph.terminalPathMass Q.val Q.property id w z)^2 := by
  let B := V.exposureBoxOrientation ω s
  let W := V.exposure_feasible ω s core flags hblank
  let C := V.exposureCompression ω s core flags hblank
  let f (e : C.Label) := Affine.CutVolume.fullPathLabel V ω core
    ((V.exposureJumpLabelEquiv ω s core flags hblank hcore) e).val
  let Q := B.supportedCompletionsEquiv flags (V.exposureKnown ω core) W
      (B.compressedCompletionsEquiv flags (V.exposureKnown ω core) W P)
  change _ = ∑ z, (C.graph.supportGraph.terminalPathMass Q.val Q.property
    (id : C.Label → C.Label) w z)^2
  rw [C.graph.supportGraph.sum_terminalPathMass_sq Q.val Q.property (id : C.Label → C.Label) w]
  change (∑ q : V.PathRepresentative ω, (∑ e, if f e = q then w e else 0)^2) = _
  refine (grouped_signed_square f w).trans ?_
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  have h := V.exposure_pathLabel_eq_iff_support_terminalOf_eq ω s core flags hblank hcore P hP e j
  by_cases hf : f e = f j
  · exact (ite_eq_left hf).trans (ite_eq_left (h.mp hf)).symm
  · exact (ite_eq_right hf).trans (ite_eq_right (h.not.mp hf)).symm

/-- The departure dart can be read from the report alone, including
terminal incidences. Neither hidden matching nor a path representative
is needed. -/
def orientedLabelDart (B : BoxOrientation V.sites V.cuts) : B.Label → V.Dart
  | .inl e => .inl (⟨e.val.1, e.property.1⟩, e.val.2)
  | .inr e =>
    let x : V.PortAt := (⟨e.val.val.1, e.val.property.1⟩, e.val.val.2)
    .inr ⟨x, (V.terminated_iff_not_kept x).2 e.property⟩

noncomputable def orientedReportDeparture (B : BoxOrientation V.sites V.cuts) (flags : V.sites → Bool)
    (known : V.sites → Port d → Option (Port d)) (W : Nonempty (B.ActiveCompletions flags known))
    (e : (B.physicalCompression flags known W).Label) : Option V.Dart :=
  ((B.physicalCompression flags known W).route e).head?.map (orientedLabelDart V B)

theorem orientedReportDeparture_eq (ω : Environment d) (s : V.PathSigns ω)
    (core : Finset (Site d)) (flags : V.sites → Bool)
    (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)
    (e : (V.exposureCompression ω s core flags hblank).Label) :
    orientedReportDeparture V (V.exposureBoxOrientation ω s) flags (V.exposureKnown ω core)
      (V.exposure_feasible ω s core flags hblank) e =
      some ((V.exposureJumpLabelEquiv ω s core flags hblank hcore) e).val.val := by
  unfold orientedReportDeparture
  change ((V.exposureCompression ω s core flags hblank).route e).head?.map _ = _
  rw [(V.exposureRouteStarts ω s core flags hblank).head_eq e,
    V.exposureJumpLabel_dart]
  suffices ∀ a : (V.exposureBoxOrientation ω s).Label,
    orientedLabelDart V (V.exposureBoxOrientation ω s) a = (V.elementaryLabelDart ω s a).val by
    rw [Option.map_some, this]
    rfl
  intro a
  cases a <;> rfl

/-- With a realized oriented report, the physical path square is
available on its original label type, without moving the weights. -/
theorem physicalReportedPathSquare_of_reports
    (ω : Environment d) (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)
    (B : BoxOrientation V.sites V.cuts) (known : V.sites → Port d → Option (Port d))
    (hB : B = V.exposureBoxOrientation ω s) (hknown : known = V.exposureKnown ω core)
    (W : Nonempty (B.ActiveCompletions flags known)) (P : B.ActiveCompletions flags known)
    (hP : B.Realizes ω P.val)
    (w : (B.physicalCompression flags known W).Label → ℝ) :
    let C := B.physicalCompression flags known W
    let Q := B.supportedCompletionsEquiv flags known W (B.compressedCompletionsEquiv flags known W P)
    ∃ label : C.Label ≃ V.Arrow ω core (V.orientationFromSigns ω core s),
      (∀ e, orientedReportDeparture V B flags known W e = some (label e).val.val) ∧
      (∑ q : V.PathRepresentative ω,
        (∑ e, if Affine.CutVolume.fullPathLabel V ω core (label e).val = q then w e else 0)^2) =
        ∑ z, (C.graph.supportGraph.terminalPathMass Q.val Q.property id w z)^2 := by
  subst B
  subst known
  exact ⟨V.exposureJumpLabelEquiv ω s core flags hblank hcore,
    orientedReportDeparture_eq V ω s core flags hblank hcore,
    physicalReportedPathSquare_eq_support V ω s core flags hblank hcore P hP w⟩

section Decode

variable (ω : Environment d) (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation ω s
local notation "C" => V.exposureCompression ω s core flags hblank
local notation "W" => V.exposure_feasible ω s core flags hblank
local notation "known" => V.exposureKnown ω core
set_option quotPrecheck false in
local notation "XType" => ((C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known))

noncomputable def decodedFairSigns (X : XType) :
    V.PathSigns (decodedFairEnvironment V ω s core flags hblank X) :=
  V.pathSignsOfHalfSigns _ ((B).compressedFairProfile flags (known) (W) X).2

theorem decodedFair_reports (X : XType) :
    let η := decodedFairEnvironment V ω s core flags hblank X
    let ζ := decodedFairSigns V ω s core flags hblank X
    (B) = V.exposureBoxOrientation η ζ ∧ (known) = V.exposureKnown η core ∧
      ∀ x : V.sites, flags x = false → η x.val = Matching.straight d := by
  let a := (B).compressedFairProfile flags (known) (W) X
  let η := decodedFairEnvironment V ω s core flags hblank X
  have ha : a ∈ Finset.univ.map ((B).compressedFairProfile flags (known) (W)) :=
    Finset.mem_map.mpr ⟨X,Finset.mem_univ _,rfl⟩
  obtain ⟨hobs,hs⟩ := ((B).mem_compressedFairProfile_iff flags (known) (W) a).mp ha
  have hB : (B) = V.exposureBoxOrientation η (decodedFairSigns V ω s core flags hblank X) :=
    (V.exposureBoxOrientation_of_fairProfile ω s flags (known) a hobs hs).symm
  have hvalue (x : V.sites) : η x.val = (a.1 x).2 := by
    change profileEnvironment V.sites a.1 x.val = _
    rw [profileEnvironment,dite_eq_left x.property]
  refine ⟨hB,?_,fun x hx => (hvalue x).trans ((hobs.1 x).2 hx)⟩
  funext x p
  by_cases hx : x.val ∈ core
  · simp [Moments.CutVolume.exposureKnown,hx]
  · have hp : (known) x p = some (ω x.val p) := by simp [Moments.CutVolume.exposureKnown,hx]
    change V.exposureKnown ω core x p = V.exposureKnown η core x p
    rw [hp]
    simp only [Moments.CutVolume.exposureKnown,ite_eq_right hx,hvalue x,
      Option.some.injEq]
    exact (hobs.2.1 x p _ hp).symm

/-- Both masks in the unsigned report are fixed on the actual fair
posterior, even as the hidden core matching varies. -/
theorem decodedFair_sameUnsigned (X : XType) :
    Affine.CutVolume.SameUnsignedExposure V ω
      (decodedFairEnvironment V ω s core flags hblank X) core := by
  obtain ⟨hb,hk,_⟩ := decodedFair_reports V ω s core flags hblank X
  exact Affine.CutVolume.SameUnsignedExposure.of_reports s
    (decodedFairSigns V ω s core flags hblank X) (fun x => by rw [hb]) hk

theorem decodedFair_signed_bound
    (p : ℝ) (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (known) (W))) ≠ 0)
    (w : (C).Label → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hdual : ∀ u,
      |∑ e, w e * (ArrowGraph.grounded u ((C).graph.supportGraph.tail e) +
        ArrowGraph.grounded u ((C).graph.supportGraph.head e))| ≤
        √D * √((C).graph.supportGraph.edgeEnergy u)) :
    (∑ X : XType, ((B).fairJointAtom flags (known) (W) p X).toReal *
      ∑ z, ((C).graph.supportGraph.terminalPathMass
        ((B).supportedCompletionsEquiv flags (known) (W) X.1).val
        ((B).supportedCompletionsEquiv flags (known) (W) X.1).property id w z)^2) ≤
      (∑ e, (w e)^2) + D := by
  let G := (C).graph.supportGraph
  let sq (Q : G.AcyclicAssignments) := ∑ z, (G.terminalPathMass Q.val Q.property id w z)^2
  calc
    _ ≤ ∑ Q, ((B).fairSupportAtom flags (known) (W) p Q).toReal * sq Q := by
      apply (B).fairJoint_average_le_support flags (known) (W) p hpos
      intro X
      exact le_rfl
    _ ≤ _ := (B).fairSupport_signed_pathMass_sq_le_of_incidence_dual flags (known) (W) p hpos w D hD hdual

include hcore in
/-- Every draw from the genuine fair posterior has the exact physical
same-path square in the common report labels. This permits arbitrary
signed weights fixed by that oriented report. -/
theorem decodedFair_pathSquare_identified (w : (C).Label → ℝ) (X : XType) :
    let η := decodedFairEnvironment V ω s core flags hblank X
    let ζ := decodedFairSigns V ω s core flags hblank X
    let Q := (B).supportedCompletionsEquiv flags (known) (W) X.1
    ∃ label : (C).Label ≃ V.Arrow η core (V.orientationFromSigns η core ζ),
      (∀ e, orientedReportDeparture V (B) flags (known) (W) e = some (label e).val.val) ∧
      (∑ q : V.PathRepresentative η,
        (∑ e, if Affine.CutVolume.fullPathLabel V η core (label e).val = q then w e else 0)^2) =
        ∑ z, ((C).graph.supportGraph.terminalPathMass Q.val Q.property id w z)^2 := by
  let a := (B).compressedFairProfile flags (known) (W) X
  let η := decodedFairEnvironment V ω s core flags hblank X
  let ζ := decodedFairSigns V ω s core flags hblank X
  let P := ((B).compressedCompletionsEquiv flags (known) (W)).symm X.1
  obtain ⟨hB,hknown,hblank'⟩ := decodedFair_reports V ω s core flags hblank X
  have henv : (B).extendField ((B).complete P.val X.2.val) = η := by
    funext x
    change (B).extendField ((B).complete P.val X.2.val) x = profileEnvironment V.sites a.1 x
    by_cases hx : x ∈ V.sites <;> simp [BoxOrientation.extendField,profileEnvironment,hx]
    rfl
  have hP := (B).complete_realizes P.val X.2.val
  rw [henv] at hP
  have hm := physicalReportedPathSquare_of_reports V η ζ core flags hblank' hcore
    (B) (known) hB hknown (W) P hP w
  dsimp only at hm
  rwa [show ((B).compressedCompletionsEquiv flags (known) (W)) P = X.1 from
    Equiv.apply_symm_apply _ _] at hm

include hcore in
/-- The posterior label is exactly the common oriented jump, determined
by the same physical departure dart for every hidden completion. -/
theorem decodedFair_label_eq_common (w : (C).Label → ℝ) (X : XType) (e : (C).Label) :
    let H := decodedFair_sameUnsigned V ω s core flags hblank X
    ((decodedFair_pathSquare_identified V ω s core flags hblank hcore w X).choose e).val =
      H.jump ((V.exposureJumpLabelEquiv ω s core flags hblank hcore) e).val := by
  intro H
  have hh := (decodedFair_pathSquare_identified V ω s core flags hblank hcore w X).choose_spec.1 e
  rw [orientedReportDeparture_eq V ω s core flags hblank hcore] at hh
  apply Subtype.ext
  apply Subtype.ext
  rw [H.jump_val]
  exact (Option.some.inj hh).symm

include hcore in
/-- The signed split bound now applies to the physical path square in
the actual oriented-report conditional law. The remaining dual test is
the exact two-endpoint incidence test. -/
theorem decodedFair_physical_signed_split
    (p : ℝ) (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (known) (W))) ≠ 0)
    (w : (C).Label → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hdual : ∀ u,
      |∑ e, w e * (ArrowGraph.grounded u ((C).graph.supportGraph.tail e) +
        ArrowGraph.grounded u ((C).graph.supportGraph.head e))| ≤
        √D * √((C).graph.supportGraph.edgeEnergy u)) :
    (∑ X : XType, ((B).fairJointAtom flags (known) (W) p X).toReal *
      (let η := decodedFairEnvironment V ω s core flags hblank X
       let label := (decodedFair_pathSquare_identified V ω s core flags hblank hcore w X).choose
       ∑ q : V.PathRepresentative η,
         (∑ e, if Affine.CutVolume.fullPathLabel V η core (label e).val = q then w e else 0)^2)) ≤
      (∑ e, (w e)^2) + D := by
  refine le_trans ?_ (decodedFair_signed_bound V ω s core flags hblank p hpos w D hD hdual)
  apply Finset.sum_le_sum
  intro X _
  rw [(decodedFair_pathSquare_identified V ω s core flags hblank hcore w X).choose_spec.2]

end Decode

end LorentzMirror.Affine.Raw
