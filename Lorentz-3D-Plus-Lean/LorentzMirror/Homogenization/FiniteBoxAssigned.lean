import LorentzMirror.Homogenization.FiniteBoxReturn
import LorentzMirror.Homogenization.AssignedNextStability
import LorentzMirror.Escape.Retention.FairPhysicalExposure

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

/-- Reading steps zero through the cutoff gives the initial name
followed by the chronological successor prefix. -/
theorem map_traceLabel_range_succ {E : Type*} (next : E → Option E) (a : E) (n : ℕ) :
    (List.range (n+1)).map (traceLabel next a) = some a :: tracePrefix next a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,ih]
    simp [tracePrefix,List.concat_eq_append]

/-- Decoding the active part of the sampled fair profile realizes
its own matching field, with the inactive completion retained. -/
theorem compressedFairProfile_realizes_decoded {box : Finset (Site d)}
    {cuts : Set (PhysicalBond d)} (B : BoxOrientation box cuts)
    (flags : (↥box) → Bool) (known : (↥box) → Port d → Option (Port d))
    (W : Nonempty (B.ActiveCompletions flags known))
    (X : (B.physicalCompression flags known W).graph.AcyclicAssignments ×
      B.InactiveCompletions flags known) :
    let P := (B.compressedCompletionsEquiv flags known W).symm X.1
    let w := (B.compressedFairProfile flags known W X).1
    B.Realizes (profileEnvironment box w) P.val := by
  intro P w
  have he : profileEnvironment box w = B.extendField (B.complete P.val X.2.val) := by
    funext x
    by_cases hx : x ∈ box
    · simp only [profileEnvironment,BoxOrientation.extendField,dite_eq_left hx]
      rfl
    · simp [profileEnvironment,BoxOrientation.extendField,hx]
  rw [he]
  exact B.complete_realizes P.val X.2.val

/-- The next chronological label in a realized finite assignment is
the named first return followed by the unhidden physical turn. -/
theorem physicalAssignedNext_eq_boxNamed (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (core : Finset (Site d)) (flags : V.sites → Bool)
    (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true) :
    let B := V.exposureBoxOrientation ω s
    let C := V.exposureCompression ω s core flags hblank
    let J := V.exposureJumpLabelEquiv ω s core flags hblank hcore
    let O := V.orientationFromSigns ω core s
    let known := V.exposureKnown ω core
    ∀ (P : B.ActiveCompletions flags known), B.Realizes ω P.val → ∀ a : C.Label,
      let Q := B.compressedCompletionsEquiv flags known
        (V.exposure_feasible ω s core flags hblank) P
      (Q.val.next C.graph a).map (fun b => physicalArrowName V ω core O (J b)) =
        namedFirstReturnAssignedNext ω (finiteBoxCut V) (core : Set (Site d))
          (physicalArrowName V ω core O (J a)) := by
  intro B C J O known P hP a Q
  have h := exposure_successor_eq_namedTurn V ω s core flags hblank hcore P hP a
  change (Q.val.next C.graph a).map (fun b => physicalArrowName V ω core O (J b)) = _ at h
  rw [h]
  unfold namedFirstReturnAssignedNext
  have hret := namedReturn_finiteBoxCut V ω core (J a).val
  change namedReturn ω (finiteBoxCut V) (core : Set (Site d)) (physicalArrowName V ω core O (J a)) =
      some (_,physicalArrowEnd V ω core O (J a)) at hret
  rw [hret]
  cases physicalArrowEnd V ω core O (J a) <;> rfl

/-- Every label of a bounded chronological trace, including the padding
after termination, is read from the named physical return map. -/
theorem physicalAssignedPrefix_eq_boxNamed (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (core : Finset (Site d)) (flags : V.sites → Bool)
    (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true) (depth : ℕ) :
    let B := V.exposureBoxOrientation ω s
    let C := V.exposureCompression ω s core flags hblank
    let J := V.exposureJumpLabelEquiv ω s core flags hblank hcore
    let O := V.orientationFromSigns ω core s
    let known := V.exposureKnown ω core
    ∀ (P : B.ActiveCompletions flags known), B.Realizes ω P.val → ∀ a : C.Label,
      let Q := B.compressedCompletionsEquiv flags known
        (V.exposure_feasible ω s core flags hblank) P
      (tracePrefix (Q.val.next C.graph) a depth).map
        (Option.map (fun b => physicalArrowName V ω core O (J b))) =
      tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut V) (core : Set (Site d)))
        (physicalArrowName V ω core O (J a)) depth := by
  intro B C J O known P hP a Q
  let name (b : C.Label) := physicalArrowName V ω core O (J b)
  let next := namedFirstReturnAssignedNext ω (finiteBoxCut V) (core : Set (Site d))
  have hlabel (k : ℕ) : (traceLabel (Q.val.next C.graph) a k).map name =
      traceLabel next (name a) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      cases h : traceLabel (Q.val.next C.graph) a k with
      | none =>
        rw [h] at ih
        simp [traceLabel,h,← ih]
      | some b =>
        rw [h] at ih
        simp only [traceLabel,h,← ih,Option.map_some,Option.bind_some]
        exact physicalAssignedNext_eq_boxNamed V ω s core flags hblank hcore P hP b
  change (tracePrefix (Q.val.next C.graph) a depth).map (Option.map name) =
    tracePrefix next (name a) depth
  induction depth with
  | zero => rfl
  | succ n ih =>
    simp only [tracePrefix,List.map_concat,ih,hlabel]

/-- The compressed coordinate of a fair profile decodes to the
bounded named path of the matching field of that very profile. -/
theorem physicalCompressedFairProfile_prefix_eq (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (core : Finset (Site d)) (flags : V.sites → Bool)
    (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true) (depth : ℕ) :
    let B := V.exposureBoxOrientation ω s
    let C := V.exposureCompression ω s core flags hblank
    let J := V.exposureJumpLabelEquiv ω s core flags hblank hcore
    let O := V.orientationFromSigns ω core s
    let known := V.exposureKnown ω core
    let W := V.exposure_feasible ω s core flags hblank
    ∀ (X : C.graph.AcyclicAssignments × B.InactiveCompletions flags known),
      profileEnvironment V.sites (B.compressedFairProfile flags known W X).1 = ω →
      ∀ a : C.Label, (tracePrefix (X.1.val.next C.graph) a depth).map
        (Option.map (fun b => physicalArrowName V ω core O (J b))) =
      tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut V) (core : Set (Site d)))
        (physicalArrowName V ω core O (J a)) depth := by
  intro B C J O known W X he a
  let E := B.compressedCompletionsEquiv flags known W
  let P := E.symm X.1
  have hrealizes := compressedFairProfile_realizes_decoded B flags known W X
  change B.Realizes (profileEnvironment V.sites (B.compressedFairProfile flags known W X).1)
    P.val at hrealizes
  rw [he] at hrealizes
  have h := physicalAssignedPrefix_eq_boxNamed V ω s core flags hblank hcore depth P hrealizes a
  change (tracePrefix ((E P).val.next C.graph) a depth).map
    (Option.map (fun b => physicalArrowName V ω core O (J b))) = _ at h
  have hEP : E P = X.1 := E.apply_symm_apply X.1
  rw [hEP] at h
  exact h

end LorentzMirror.Homogenization
