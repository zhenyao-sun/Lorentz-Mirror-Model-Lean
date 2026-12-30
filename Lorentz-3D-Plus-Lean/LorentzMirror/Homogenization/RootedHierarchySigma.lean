import LorentzMirror.Homogenization.RootedPrefixSigma

open MeasureTheory Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The full compatible grid hierarchy is read from all base digits of
the physically rooted sample. -/
noncomputable def rootedDigitSigma : MeasurableSpace (RootedSignedSample b d) :=
  MeasurableSpace.comap (fun s : RootedSignedSample b d => s.1.1) inferInstance

/-- At a finite stage read the first (n+1) levels in every direction. -/
noncomputable def rootedDigitCoordinates (n : ℕ) : MeasurableSpace (RootedSignedSample b d) :=
  MeasurableSpace.comap (fun s : RootedSignedSample b d => readDigitPrefix (n+1) s.1.1) ⊤

theorem rootedDigitSigma_le : rootedDigitSigma (b := b) (d := d) ≤
    (inferInstance : MeasurableSpace (RootedSignedSample b d)) :=
  (measurable_fst.comp measurable_fst).comap_le

theorem monotone_rootedDigitCoordinates :
    Monotone (rootedDigitCoordinates (b := b) (d := d)) := by
  intro n m h
  let restrict (z : GridDigitPrefix b d (m+1)) (j : Fin d × Fin (n+1)) :=
    z (j.1, Fin.castLE (Nat.succ_le_succ h) j.2)
  have he : (fun s : RootedSignedSample b d => readDigitPrefix (n+1) s.1.1) =
      restrict ∘ (fun s : RootedSignedSample b d => readDigitPrefix (m+1) s.1.1) := rfl
  unfold rootedDigitCoordinates
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

theorem measurable_readDigitPrefix_finite (n : ℕ) :
    Measurable[inferInstance, (⊤ : MeasurableSpace (GridDigitPrefix b d n))]
      (readDigitPrefix (b := b) (d := d) n) := by
  have h : @Measurable (Fin d × ℕ → Fin b) (GridDigitPrefix b d n)
      inferInstance MeasurableSpace.pi (readDigitPrefix n) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i.1,i.2.val)
  have he : (⊤ : MeasurableSpace (GridDigitPrefix b d n)) = MeasurableSpace.pi := by
    ext C
    exact ⟨fun _ => C.to_countable.measurableSet,fun _ => trivial⟩
  rw [he]
  exact h

theorem iSup_rootedDigitCoordinates :
    (⨆ n, rootedDigitCoordinates (b := b) (d := d) n) = rootedDigitSigma := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    unfold rootedDigitCoordinates rootedDigitSigma
    rw [show (fun s : RootedSignedSample b d => readDigitPrefix (n+1) s.1.1) =
      readDigitPrefix (n+1) ∘ (fun s : RootedSignedSample b d => s.1.1) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_readDigitPrefix_finite (n+1)).comap_le
  · simp only [rootedDigitSigma, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def]
    refine iSup_le fun j => ?_
    let get (z : GridDigitPrefix b d (j.2+1)) := z (j.1,⟨j.2,Nat.lt_succ_self _⟩)
    apply le_trans _ (le_iSup (rootedDigitCoordinates (b := b) (d := d)) j.2)
    unfold rootedDigitCoordinates
    change MeasurableSpace.comap (get ∘ (fun s : RootedSignedSample b d =>
      readDigitPrefix (j.2+1) s.1.1)) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

/-- The exact conditioning field of grid hierarchy and physical reports. -/
noncomputable def rootedHierarchicalGraphSigma : MeasurableSpace (RootedSignedSample b d) :=
  rootedDigitSigma ⊔ rootedGraphSigma (B := B) lineCap trailCap incompleteCap expansion rank

noncomputable def rootedHierarchicalGraphCoordinates (n : ℕ) :
    MeasurableSpace (RootedSignedSample b d) :=
  rootedDigitCoordinates n ⊔
    rootedGraphCoordinates (B := B) lineCap trailCap incompleteCap expansion rank n

theorem monotone_rootedHierarchicalGraphCoordinates :
    Monotone (rootedHierarchicalGraphCoordinates (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank) :=
  fun _ _ h => sup_le_sup (monotone_rootedDigitCoordinates h)
    (monotone_rootedGraphCoordinates _ _ _ _ _ h)

theorem iSup_rootedHierarchicalGraphCoordinates :
    (⨆ n, rootedHierarchicalGraphCoordinates (B := B) (b := b) lineCap trailCap incompleteCap expansion rank n) =
      rootedHierarchicalGraphSigma (B := B) lineCap trailCap incompleteCap expansion rank := by
  rw [rootedHierarchicalGraphSigma, ← iSup_rootedDigitCoordinates,
    ← iSup_rootedGraphCoordinates (B := B) lineCap trailCap incompleteCap expansion rank]
  exact iSup_sup_eq

theorem iSup_rootedHierarchicalJointCoordinates (a : State d) :
    (⨆ n, rootedHierarchicalGraphCoordinates (B := B) (b := b) lineCap trailCap incompleteCap expansion rank n ⊔
      rootedPathCoordinates (B := B) lineCap trailCap incompleteCap expansion a n) =
    rootedHierarchicalGraphSigma (B := B) lineCap trailCap incompleteCap expansion rank ⊔
      rootedPathSigma (B := B) lineCap trailCap incompleteCap expansion a := by
  rw [← iSup_rootedHierarchicalGraphCoordinates (B := B) lineCap trailCap incompleteCap expansion rank,
    ← iSup_rootedPathCoordinates (B := B) lineCap trailCap incompleteCap expansion a]
  exact iSup_sup_eq

/-- A finite hierarchical graph event is read by a finite digit
prefix and the same named physical observations used by the score. -/
theorem rootedHierarchicalGraphCoordinates_event (hr : Function.Injective rank)
    (n : ℕ) {C : Set (RootedSignedSample b d)}
    (hC : MeasurableSet[rootedHierarchicalGraphCoordinates (B := B)
      lineCap trailCap incompleteCap expansion rank n] C) :
    ∃ E : Set (GridDigitPrefix b d (n+1) × List (RootedGraphReadout d)),
      C = (fun s : RootedSignedSample b d => (readDigitPrefix (n+1) s.1.1,
        rootedGraphCylinder (B := B) lineCap trailCap incompleteCap expansion rank
          (rootedPrefixPorts rank n) s)) ⁻¹' E := by
  let graph := rootedGraphCylinder (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    (rootedPrefixPorts rank n)
  let digits (s : RootedSignedSample b d) := readDigitPrefix (n+1) s.1.1
  let obs (s : RootedSignedSample b d) := (digits s, graph s)
  have hG : rootedGraphCoordinates (B := B) (b := b) lineCap trailCap incompleteCap expansion rank n ≤
      MeasurableSpace.comap graph ⊤ := by
    intro C hC
    obtain ⟨E,he⟩ := rootedGraphCoordinates_event (B := B)
      lineCap trailCap incompleteCap expansion rank hr n hC
    exact ⟨E,trivial,he.symm⟩
  have hO : rootedHierarchicalGraphCoordinates (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank n ≤ MeasurableSpace.comap obs ⊤ := by
    apply sup_le
    · change MeasurableSpace.comap (Prod.fst ∘ obs) ⊤ ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono le_top
    · refine hG.trans ?_
      change MeasurableSpace.comap (Prod.snd ∘ obs) ⊤ ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono le_top
  obtain ⟨E,_,he⟩ := MeasurableSpace.measurableSet_comap.mp (hO C hC)
  exact ⟨E,he.symm⟩

local instance hierarchyStageObservationSpace (n : ℕ) :
    MeasurableSpace (GridDigitPrefix b d (n+1) ×
      (List (RootedGraphReadout d) × List (Option (PhysicalDart d)))) := ⊤

noncomputable def rootedHierarchicalPrefixObservation (a : State d) (n : ℕ)
    (s : RootedSignedSample b d) :
    GridDigitPrefix b d (n+1) × (List (RootedGraphReadout d) × List (Option (PhysicalDart d))) :=
  (readDigitPrefix (n+1) s.1.1,
    rootedPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s)

theorem rootedHierarchicalJointCoordinates_le_comap (hr : Function.Injective rank)
    (a : State d) (n : ℕ) :
    rootedHierarchicalGraphCoordinates (B := B) (b := b) lineCap trailCap incompleteCap expansion rank n ⊔
      rootedPathCoordinates (B := B) lineCap trailCap incompleteCap expansion a n ≤
    MeasurableSpace.comap
      (rootedHierarchicalPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n) ⊤ := by
  let obs := rootedHierarchicalPrefixObservation (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank a n
  unfold rootedHierarchicalGraphCoordinates
  rw [sup_assoc]
  apply sup_le
  · change MeasurableSpace.comap (Prod.fst ∘ obs) ⊤ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  · refine (rootedJointCoordinates_le_comap_observation (B := B)
      lineCap trailCap incompleteCap expansion rank hr a n).trans ?_
    change MeasurableSpace.comap (Prod.snd ∘ obs) ⊤ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top

theorem complexPrefixTestSpace_rootedHierarchy_bounded (hr : Function.Injective rank)
    (a : State d) (m : MeasurableSpace (RootedSignedSample b d))
    (ν : @Measure (RootedSignedSample b d) m) [IsFiniteMeasure ν] (t : Lp ℂ 2 ν)
    (ht : t ∈ @complexPrefixTestSpace _ m ν _
      (fun n => rootedHierarchicalGraphCoordinates (B := B)
        lineCap trailCap incompleteCap expansion rank n ⊔
        rootedPathCoordinates (B := B) lineCap trailCap incompleteCap expansion a n)) :
    ∃ (n : ℕ) (R : ℝ)
      (g : GridDigitPrefix b d (n+1) → List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ),
      0 ≤ R ∧ (∀ e c path, ‖g e c path‖ ≤ R) ∧ ⇑t =ᵐ[ν] fun s =>
        let z := rootedHierarchicalPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
        g z.1 z.2.1 z.2.2 := by
  let stages n := rootedHierarchicalGraphCoordinates (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank n ⊔
      rootedPathCoordinates (B := B) lineCap trailCap incompleteCap expansion a n
  have hmon : Monotone stages := fun _ _ h => sup_le_sup
    (monotone_rootedHierarchicalGraphCoordinates _ _ _ _ _ h)
    (monotone_rootedPathCoordinates _ _ _ _ _ h)
  obtain ⟨n,u,R,hu,hR,hbound,hue⟩ := complexPrefixTestSpace_bounded_rep ν stages hmon t ht
  let P := rootedHierarchicalPrefixObservation (B := B) (b := b) lineCap trailCap incompleteCap expansion rank a n
  have hPu : Measurable[MeasurableSpace.comap P ⊤] u :=
    hu.mono (rootedHierarchicalJointCoordinates_le_comap (B := B)
      lineCap trailCap incompleteCap expansion rank hr a n) le_rfl
  obtain ⟨v,_,hv⟩ := hPu.exists_eq_measurable_comp
  let g (e : GridDigitPrefix b d (n+1)) (c : List (RootedGraphReadout d))
      (p : List (Option (PhysicalDart d))) := if ‖v (e,(c,p))‖ ≤ R then v (e,(c,p)) else 0
  refine ⟨n,R,g,hR,fun e c p => ?_,hue.mono fun s hs => ?_⟩
  · unfold g
    split
    · assumption
    · simpa using hR
  · have he : u s = v (P s) := congrFun hv s
    apply hs.trans
    change u s = if ‖v (P s)‖ ≤ R then v (P s) else 0
    rw [← he, if_pos (hbound s)]

end LorentzMirror.Homogenization
