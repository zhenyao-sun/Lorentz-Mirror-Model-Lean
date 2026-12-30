import LorentzMirror.Homogenization.RareRoot.SelectedRouteRetainedReplay
import LorentzMirror.Homogenization.RareRoot.HarmonicPhaseRebase

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B]

/-- At any retained site the grounded walk value is independent of
the incoming port used to read the named chart. -/
theorem groundedPhysicalHarmonicWalk_activeTail_inl
    (V : CutVolume d) (ω : Environment d) (C : Finset (Site d)) (s : V.PathSigns ω)
    (f : State d → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) (e : V.Jump ω C)
    (a : State d) (ha : finiteDartName V e.val.val = .inl a) (ref : Port d) :
    let A := physicalPortWalkChart V ω C (V.orientationFromSigns ω C s)
    groundedPhysicalHarmonicWalk V ω C s f (V.activeTail ω C e) =
      groundedChartValue A f (.inl (a.1,ref)) := by
  intro A
  cases he : e.val.val with
  | inr t => simp [he,finiteDartName] at ha
  | inl q =>
    have heq : q.state.1 = a.1 := congrArg Prod.fst (by
      apply Sum.inl.inj
      simpa only [he,finiteDartName,Sum.map_inl] using ha)
    have htail : V.tail ω C e = .inl q.1 := by
      simp [CutVolume.tail,CutVolume.endpoint,he]
    let v : V.Interior ω C := ⟨q.1,⟨e,htail⟩⟩
    have hv : V.activeTail ω C e = .inl v := by
      unfold CutVolume.activeTail
      split
      · rename_i w hw
        exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (hw.symm.trans htail)))
      · rename_i t ht
        exact (Sum.inr_ne_inl (ht.symm.trans htail)).elim
    let O := V.orientationFromSigns ω C s
    let G := V.directed ω C O
    obtain ⟨t, ht⟩ := V.physicalOrientation_reachesSink ω C s v
    have hA : (A.outgoing v.val.val).Nonempty := by
      rcases ht.cases_head with h | ⟨y,⟨ee,hee,_⟩,_⟩
      · cases h
      · obtain ⟨p,hp⟩ := (physicalArrowName_tail_site V ω C O ee v).mp hee
        exact ⟨p,(mem_physicalOutgoingPorts_iff V ω C O _ _).mpr ⟨ee,hp⟩⟩
    rw [hv,← heq]
    exact chartWalkMean_congr_incoming A v.val.val _ ref f (by norm_num) hf hA

theorem originalRouteJoins_norm_le (home x y : Site d) (w : OriginalRouteWord d)
    (hj : originalRouteJoins home x w y) (u : Site d → ℂ) :
    ‖u x - u y‖ ≤ (w.map (fun a => ‖u (a.entry home) - u (a.exit home)‖)).sum := by
  induction w generalizing x with
  | nil =>
    change x = y at hj
    simp [hj]
  | cons a w ih =>
    obtain ⟨h,hh⟩ := hj
    rw [← h]
    have hsplit : u (a.entry home) - u y =
        (u (a.entry home) - u (a.exit home)) + (u (a.exit home) - u y) := by abel
    rw [hsplit,List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add_right (ih _ hh) _)

/-- Even if new cuts break the original comparison intervals, the
change across one original route step is paid by the real grounded
jump costs supplied by that step's exact physical certificate. -/
theorem originalRouteLetter_grounded_norm_le (L M K h : ℝ)
    {z : AnchorGeometrySample b d} {q : Site d} {R : ℕ} {a : OriginalRouteLetter d}
    (ha : originalRouteLetterValid (B := B) L M K h z q R a)
    (V : CutVolume d) (C : Finset (Site d))
    (cert : AxialIntervalInVolume V (fun y => (z.2 y).2) C (originalRouteLetterInterval L M K h ha))
    (hC : ∀ y ∈ C, (z.2 y).1 = true)
    (hs : ∀ y, (z.2 y).1 = false → (z.2 y).2 = Matching.straight d)
    (s : V.PathSigns (fun y => (z.2 y).2)) (f : State d → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (ref : Port d) :
    let ω := fun y => (z.2 y).2
    let A := physicalPortWalkChart V ω C (V.orientationFromSigns ω C s)
    let u (x : Site d) := groundedChartValue A f (.inl (x,ref))
    ‖u (a.entry (gridCellCorner B q)) - u (a.exit (gridCellCorner B q))‖ ≤
      ∑ e ∈ cert.labels, unorderedJumpNorm V ω C (groundedPhysicalHarmonicWalk V ω C s f) e := by
  intro ω A u
  let home := gridCellCorner B q
  have he₁ : finiteDartName V cert.left.val.val = .inl (a.firstPort home) :=
    cert.left_name.trans (congrArg Sum.inl (originalRouteLetterInterval_left L M K h ha))
  have he₂ : finiteDartName V cert.right.val.val = .inl (a.lastPort home) :=
    cert.right_name.trans (congrArg Sum.inl
      (Prod.ext (originalRouteLetterInterval_site L M K h ha _) rfl))
  have hh := cert.grounded_norm_le hC hs s f
  dsimp only at hh
  rw [groundedPhysicalHarmonicWalk_activeTail_inl V ω C s f hf _ _ he₁ ref,
    groundedPhysicalHarmonicWalk_activeTail_inl V ω C s f hf _ _ he₂ ref] at hh
  change ‖u (a.firstPort home).1 - u (a.lastPort home).1‖ ≤ _ at hh
  cases hd : a.2.2.2
  · simpa [OriginalRouteLetter.entry,OriginalRouteLetter.exit,OriginalRouteLetter.firstPort,
      OriginalRouteLetter.lastPort,hd,home,norm_sub_rev] using hh
  · simpa [OriginalRouteLetter.entry,OriginalRouteLetter.exit,OriginalRouteLetter.firstPort,
      OriginalRouteLetter.lastPort,hd,home] using hh

/-- The physical route comparison sums the certified costs in the
order of the selected original word. An interrupted original interval
is allowed to contribute its two terminal jumps. -/
theorem originalRoute_grounded_norm_le (L M K h : ℝ)
    {z : AnchorGeometrySample b d} {q x y : Site d} {R : ℕ} {w : OriginalRouteWord d}
    (hw : originalRouteEligible (B := B) L M K h z q R x y w)
    (V : CutVolume d) (C : Finset (Site d))
    (cert : ∀ a : {a // a ∈ w},
      AxialIntervalInVolume V (fun z' => (z.2 z').2) C
        (originalRouteLetterInterval L M K h (hw.2.2 a.val a.property)))
    (hC : ∀ y ∈ C, (z.2 y).1 = true)
    (hs : ∀ y, (z.2 y).1 = false → (z.2 y).2 = Matching.straight d)
    (s : V.PathSigns (fun y => (z.2 y).2)) (f : State d → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (ref : Port d) :
    let ω := fun y => (z.2 y).2
    let A := physicalPortWalkChart V ω C (V.orientationFromSigns ω C s)
    let u (x : Site d) := groundedChartValue A f (.inl (x,ref))
    ‖u x - u y‖ ≤ (w.attach.map fun a =>
      ∑ e ∈ (cert a).labels, unorderedJumpNorm V ω C (groundedPhysicalHarmonicWalk V ω C s f) e).sum := by
  intro ω A u
  let home := gridCellCorner B q
  have ht := originalRouteJoins_norm_le home x y w hw.1 u
  rw [← List.attach_map_val] at ht
  exact ht.trans (List.sum_le_sum fun a _ =>
    originalRouteLetter_grounded_norm_le L M K h (hw.2.2 a.val a.property)
      V C (cert a) hC hs s f hf ref)

end LorentzMirror.Homogenization
