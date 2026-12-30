import LorentzMirror.Affine.PhysicalPosteriorPathMass

namespace LorentzMirror.Moments.CutVolume

open Retention
open scoped Classical

variable {d : ℕ} (V : CutVolume d) (ω : Environment d)

/-- Read fair half-incidence signs as the actual path signs of the cut
volume. The half at a terminal points out, whereas its terminal jump
points in. -/
noncomputable def pathSignsOfHalfSigns (s : HalfSigns ω V.sites V.cuts) : V.PathSigns ω where
  forward e :=
    !(s.sign (ActiveHalf.terminalHalf ω V.sites V.cuts (V.retentionTerminalEquiv
      ((V.terminalPathEquiv ω).symm e))))
  opposite_forward e := by
    let t := (V.terminalPathEquiv ω).symm e
    have ht : (V.terminalPathEquiv ω).symm (V.reverseJump ω ∅ e) = V.terminalExit ω t := by
      dsimp [terminalExit,t]
      rw [Equiv.apply_symm_apply]
    rw [ht,V.terminalExit_eq_boxPartner]
    have h := ((HalfSigns.terminalSignEquiv ω V.sites V.cuts) s).property (V.retentionTerminalEquiv t)
    change s.sign (ActiveHalf.terminalHalf ω V.sites V.cuts (boxPartner ω (V.retentionTerminalEquiv t))) =
      !(s.sign (ActiveHalf.terminalHalf ω V.sites V.cuts (V.retentionTerminalEquiv t))) at h
    rw [h]

theorem terminalHalf_pathEntry (t : V.Terminal) :
    V.pathEntry ω (V.activeHalfDart ω (ActiveHalf.terminalHalf ω V.sites V.cuts
      (V.retentionTerminalEquiv t))) = V.reverseJump ω ∅ (V.terminalJump ω ∅ t) := by
  let A := V.alternating ω (∅ : Finset (Site d))
  let x := V.activeHalfDart ω (ActiveHalf.terminalHalf ω V.sites V.cuts (V.retentionTerminalEquiv t))
  have hx : A.cross x = (V.terminalJump ω ∅ t).val := by
    apply Subtype.ext
    have hraw : (ActiveHalf.terminalHalf ω V.sites V.cuts
        (V.retentionTerminalEquiv t)).val = t.val.state := reverseState_reverseState _
    let a := ActiveHalf.terminalHalf ω V.sites V.cuts (V.retentionTerminalEquiv t)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hraw
    have hsite : (⟨a.val.1, a.property.1⟩, a.val.2) = t.val :=
      Prod.ext (Subtype.ext h₁) h₂
    change V.cross (.inl (⟨a.val.1,a.property.1⟩,a.val.2)) = .inr t
    rw [hsite,cross,dite_eq_left t.property]
  have ht : V.pathEntry ω (V.terminalJump ω ∅ t).val = V.terminalJump ω ∅ t :=
    V.pathEntry_eq_of_route ω _ _ (A.length_pos _) rfl
  have h := V.pathEntry_cross ω x
  rw [hx,ht] at h
  rw [h,V.reverseJump_reverseJump]

/-- The two sign representations agree on every active half-incidence,
so the reconstruction preserves the entire fair orientation. -/
theorem physicalHalfSigns_pathSignsOfHalfSigns (s : HalfSigns ω V.sites V.cuts) :
    V.physicalHalfSigns ω (V.pathSignsOfHalfSigns ω s) = s := by
  apply HalfSigns.ext
  funext a
  let t := (V.retentionTerminalEquiv).symm (ActiveHalf.forwardTerminal ω V.sites V.cuts a)
  have h := HalfSigns.sign_forwardTerminal ω V.sites V.cuts s a
  have h' := HalfSigns.sign_forwardTerminal ω V.sites V.cuts
    (V.physicalHalfSigns ω (V.pathSignsOfHalfSigns ω s)) a
  rw [← h, ← h']
  have ht : V.retentionTerminalEquiv t = ActiveHalf.forwardTerminal ω V.sites V.cuts a :=
    V.retentionTerminalEquiv.apply_symm_apply _
  rw [← ht]
  change (V.pathSignsOfHalfSigns ω s).forward (V.pathEntry ω
    (V.activeHalfDart ω (ActiveHalf.terminalHalf ω V.sites V.cuts (V.retentionTerminalEquiv t)))) = _
  rw [V.terminalHalf_pathEntry, (V.pathSignsOfHalfSigns ω s).opposite_forward]
  change Bool.not (Bool.not (s.sign (ActiveHalf.terminalHalf ω V.sites V.cuts
    (V.retentionTerminalEquiv ((V.terminalPathEquiv ω).symm (V.terminalPathEquiv ω t)))))) = _
  rw [Equiv.symm_apply_apply,Bool.not_not]

private theorem boxOrientation_eq_of {U W : BoxOrientation V.sites V.cuts}
    (ha : U.active = W.active) (ho : U.outward = W.outward) : U = W := by
  cases U
  cases W
  cases ha
  cases ho
  rfl

/-- Every positive-exposure physical sample has the same oriented
active box graph as the sample that defined the report. -/
theorem exposureBoxOrientation_of_fairProfile (s : V.PathSigns ω)
    (flags : V.sites → Bool) (known : V.sites → Port d → Option (Port d))
    (a : FairProfile V.sites V.cuts)
    (ha : (V.exposureBoxOrientation ω s).ObservedProfile flags known a.1)
    (hs : (V.exposureBoxOrientation ω s).SignsAgree a) :
    V.exposureBoxOrientation (profileEnvironment V.sites a.1)
        (V.pathSignsOfHalfSigns (profileEnvironment V.sites a.1) a.2) =
      V.exposureBoxOrientation ω s := by
  let B := V.exposureBoxOrientation ω s
  let η := profileEnvironment V.sites a.1
  obtain ⟨_,_,m,hm,_,hmask⟩ := ha
  have henv : B.extendField m = η := by
    funext x
    change B.extendField m x = profileEnvironment V.sites a.1 x
    by_cases hx : x ∈ V.sites
    · simpa [BoxOrientation.extendField, profileEnvironment,hx] using hm ⟨x,hx⟩
    · simp [BoxOrientation.extendField, profileEnvironment,hx]
  rw [henv] at hmask
  have hactive : a.2.boxOrientation.active = B.active := by
    funext x
    apply propext
    constructor
    · exact fun h => (hmask x h.1).2 h.2
    · intro h
      exact ⟨h.1, (hmask x h.1).1 h⟩
  have hout : a.2.boxOrientation.outward = B.outward := by
    funext x
    apply propext
    constructor
    · rintro ⟨h,hx⟩
      have ht := hs ⟨x,h⟩
      rw [hx] at ht
      exact of_decide_eq_true ht.symm
    · intro h
      have hB : B.active x := h.choose
      have hη : a.2.boxOrientation.active x := by rwa [hactive]
      exact ⟨hη, (hs ⟨x,hη⟩).trans (decide_eq_true h)⟩
  unfold exposureBoxOrientation
  rw [V.physicalHalfSigns_pathSignsOfHalfSigns]
  exact V.boxOrientation_eq_of hactive hout

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Affine.Raw

open Moments Retention
open scoped Classical BigOperators ENNReal

variable {d : ℕ} (V : CutVolume d)

noncomputable def reportedEndpointWeight {L : Type*} (G : ArrowGraph (Site d) L)
    (region : Finset (Site d)) (e : L) : ℝ :=
  (if ∃ x ∈ region, G.tail e = some x then 1 else 0) +
    (if ∃ x ∈ region, G.head e = some x then 1 else 0)

theorem reportedEndpointWeight_eq
    (ω : Environment d) (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true) (region : Finset (Site d))
    (e : (V.exposureCompression ω s core flags hblank).Label) :
    reportedEndpointWeight (V.exposureCompression ω s core flags hblank).graph region e =
      (selectedEndMultiplicity V ω s core flags hblank hcore region e : ℝ) := by
  rw [selectedEndMultiplicity_eq_incidence V ω s core flags hblank hcore region e, Nat.cast_add]
  unfold reportedEndpointWeight
  split_ifs <;> norm_num

/-- A realized sample described by a fixed orientation and outside-core
report uses the reported endpoint weights, independent of its hidden
pairings. -/
theorem reported_squared_mass_eq_physical {B : BoxOrientation V.sites V.cuts}
    {flags : V.sites → Bool} {known : V.sites → Port d → Option (Port d)}
    (W : Nonempty (B.ActiveCompletions flags known)) (ω : Environment d)
    (s : V.PathSigns ω) (core : Finset (Site d))
    (hB : B = V.exposureBoxOrientation ω s) (hknown : known = V.exposureKnown ω core)
    (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)
    (P : B.ActiveCompletions flags known) (hP : B.Realizes ω P.val)
    (region : Finset (Site d)) :
    let C := B.physicalCompression flags known W
    let Q := B.supportedCompletionsEquiv flags known W (B.compressedCompletionsEquiv flags known W P)
    ((selectedSamePathPairs V ω core region).card : ℝ) =
      ∑ z, (C.graph.supportGraph.terminalPathMass Q.val Q.property id
        (reportedEndpointWeight C.graph region) z)^2 := by
  subst B
  subst known
  have hh := selectedSamePathPairs_eq_support_sq_mass V ω s core flags hblank hcore region P hP
  have hw := funext (reportedEndpointWeight_eq V ω s core flags hblank hcore region)
  let C' := V.exposureCompression ω s core flags hblank
  let Q' := (V.exposureBoxOrientation ω s).supportedCompletionsEquiv flags
    (V.exposureKnown ω core) W ((V.exposureBoxOrientation ω s).compressedCompletionsEquiv flags
      (V.exposureKnown ω core) W P)
  change ((selectedSamePathPairs V ω core region).card : ℝ) =
    ∑ z, (C'.graph.supportGraph.terminalPathMass Q'.val Q'.property id
      (reportedEndpointWeight C'.graph region) z)^2
  exact hh.trans (congrArg (fun w => ∑ z,
    (C'.graph.supportGraph.terminalPathMass Q'.val Q'.property id w z)^2) hw.symm)

variable (ω : Environment d) (s : V.PathSigns ω) (core : Finset (Site d))
  (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation ω s
local notation "C" => V.exposureCompression ω s core flags hblank
local notation "W" => V.exposure_feasible ω s core flags hblank
local notation "known" => V.exposureKnown ω core

/-- Decode a pair of posterior indices as a physical matching field. -/
noncomputable def decodedFairEnvironment
    (X : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known)) : Environment d :=
  profileEnvironment V.sites ((B).compressedFairProfile flags (known) (W) X).1

include hcore in
/-- The physical path-pair count is exactly the squared terminal mass
in its actual compressed posterior, with both incidences counted. -/
theorem decodedFair_selectedSamePathPairs_eq_mass
    (X : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known))
    (region : Finset (Site d)) :
    let η := decodedFairEnvironment V ω s core flags hblank X
    let Q := (B).supportedCompletionsEquiv flags (known) (W) X.1
    ((selectedSamePathPairs V η core region).card : ℝ) =
      ∑ z, ((C).graph.supportGraph.terminalPathMass Q.val Q.property id
        (reportedEndpointWeight (C).graph region) z)^2 := by
  let a := (B).compressedFairProfile flags (known) (W) X
  let η := decodedFairEnvironment V ω s core flags hblank X
  let ζ := V.pathSignsOfHalfSigns η a.2
  let P := ((B).compressedCompletionsEquiv flags (known) (W)).symm X.1
  have ha : a ∈ Finset.univ.map ((B).compressedFairProfile flags (known) (W)) :=
    Finset.mem_map.mpr ⟨X,Finset.mem_univ _,rfl⟩
  obtain ⟨hobs,hs⟩ := ((B).mem_compressedFairProfile_iff flags (known) (W) a).mp ha
  have hB : (B) = V.exposureBoxOrientation η ζ :=
    (V.exposureBoxOrientation_of_fairProfile ω s flags (known) a hobs hs).symm
  have hvalue (x : V.sites) : η x.val = (a.1 x).2 := by
    change profileEnvironment V.sites a.1 x.val = _
    rw [profileEnvironment,dite_eq_left x.property]
  have hblank' (x : V.sites) (hx : flags x = false) : η x.val = Matching.straight d :=
    (hvalue x).trans ((hobs.1 x).2 hx)
  have hknown : (known) = V.exposureKnown η core := by
    funext x p
    by_cases hx : x.val ∈ core
    · simp [CutVolume.exposureKnown,hx]
    · have hp : (known) x p = some (ω x.val p) := by simp [CutVolume.exposureKnown,hx]
      simp [CutVolume.exposureKnown,hx,hvalue x,hobs.2.1 x p _ hp]
  have henv : (B).extendField ((B).complete P.val X.2.val) = η := by
    funext x
    change (B).extendField ((B).complete P.val X.2.val) x = profileEnvironment V.sites a.1 x
    by_cases hx : x ∈ V.sites <;> simp [BoxOrientation.extendField,profileEnvironment,hx]
    rfl
  have hP := (B).complete_realizes P.val X.2.val
  rw [henv] at hP
  have hm := reported_squared_mass_eq_physical V (W) η ζ core hB hknown hblank' hcore P hP region
  have hw : ((B).compressedCompletionsEquiv flags (known) (W)) P = X.1 :=
    Equiv.apply_symm_apply _ _
  dsimp only at hm
  rw [hw] at hm
  exact hm

include hcore in
/-- Pointwise normalized face charge inside the actual fixed exposure.
The sampled roots may vary with both the active and inactive completions. -/
theorem fairProfile_faceCharge_le_assignedMass
    (X : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known))
    {R : Type*} [DecidableEq R] [Fintype R] {axis : Fin d} {plane : ℤ}
    (root : R → FaceRoot V axis plane) (hinj : Function.Injective (fun r => (root r).bond))
    (field : Site d → Bool) (region : Finset (Site d)) (K : ℕ) :
    let η := decodedFairEnvironment V ω s core flags hblank X
    let Q := (B).supportedCompletionsEquiv flags (known) (W) X.1
    ((physicalCrossPairs (ω := η) (core := core) root field region K).card : ℝ) /
        (Fintype.card R : ℝ)^2 ≤
      (((2 * d + 1)^K * (2 * d) : ℕ) : ℝ)^2 *
        ((∑ z, ((C).graph.supportGraph.terminalPathMass Q.val Q.property id
          (reportedEndpointWeight (C).graph region) z)^2) / (Fintype.card R : ℝ)^2) := by
  have hb := normalized_physicalCrossPairs
    (ω := decodedFairEnvironment V ω s core flags hblank X) (core := core) root hinj field region K
  rw [decodedFair_selectedSamePathPairs_eq_mass V ω s core flags hblank hcore X region] at hb
  exact hb

include hcore in
/-- Average the physical face count over the actual fair posterior. The
one-in, one-out midpoint dual bound controls that conditional average even
when the face roots are selected using the matching field. -/
theorem fairProfile_faceCharge_le_midpointDual
    {R : Type*} [DecidableEq R] [Fintype R] {axis : Fin d} {plane : ℤ}
    (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (known) (W))) ≠ 0)
    (root : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known) →
      R → FaceRoot V axis plane)
    (hinj : ∀ X, Function.Injective (fun r => (root X r).bond))
    (field : Site d → Bool) (region : Finset (Site d)) (K : ℕ) (D : ℝ)
    (hD : 0 ≤ D)
    (hdual : ∀ u : (C).graph.OccupiedSite ⊕ (C).Label → ℝ,
       (∑ e, reportedEndpointWeight (C).graph region e * u (.inr e))^2 ≤
        D * (C).graph.supportGraph.subdivided.edgeEnergy u) :
    let coeff := (((2 * d + 1)^K * (2 * d) : ℕ) : ℝ)^2 / (Fintype.card R : ℝ)^2
    let charge (X : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known)) :=
      ((physicalCrossPairs (ω := decodedFairEnvironment V ω s core flags hblank X)
        (core := core) (root X) field region K).card : ℝ) / (Fintype.card R : ℝ)^2
    (∑ X, ((B).fairJointAtom flags (known) (W) p X).toReal * charge X) ≤ coeff * (4 * D) := by
  let coeff := (((2 * d + 1)^K * (2 * d) : ℕ) : ℝ)^2 / (Fintype.card R : ℝ)^2
  let charge (X : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known)) :=
    ((physicalCrossPairs (ω := decodedFairEnvironment V ω s core flags hblank X)
      (core := core) (root X) field region K).card : ℝ) / (Fintype.card R : ℝ)^2
  let G := (C).graph.supportGraph
  let w := reportedEndpointWeight (C).graph region
  let sqMass (Q : G.AcyclicAssignments) :=
    ∑ z, (G.terminalPathMass Q.val Q.property (id : (C).Label → (C).Label) w z)^2
  have hw (e : (C).Label) : 0 ≤ w e := by
    unfold w reportedEndpointWeight
    split_ifs <;> norm_num
  have hcoeff : 0 ≤ coeff := div_nonneg (sq_nonneg _) (sq_nonneg _)
  change (∑ X, ((B).fairJointAtom flags (known) (W) p X).toReal * charge X) ≤ coeff * (4 * D)
  calc
    _ ≤ ∑ Q, ((B).fairSupportAtom flags (known) (W) p Q).toReal * (coeff * sqMass Q) := by
      apply (B).fairJoint_average_le_support flags (known) (W) p hpos
      intro X
      have h := fairProfile_faceCharge_le_assignedMass V ω s core flags hblank hcore
        X (root X) (hinj X) field region K
      change charge X ≤ _ at h
      change charge X ≤ coeff * sqMass _
      simpa only [coeff,sqMass,w,mul_div_assoc,div_mul_eq_mul_div,mul_comm] using h
    _ = coeff * ∑ Q, ((B).fairSupportAtom flags (known) (W) p Q).toReal * sqMass Q := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q _
      exact mul_left_comm _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hcoeff
      exact (B).fairSupport_pathMass_sq_le_subdivided_dual flags (known) (W) p hpos
        (Function.Embedding.refl _) w D hw hdual hD

end LorentzMirror.Affine.Raw
