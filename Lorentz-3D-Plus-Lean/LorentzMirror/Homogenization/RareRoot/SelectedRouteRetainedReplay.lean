import LorentzMirror.Homogenization.RareRoot.SelectedRouteCutReplay

open Filter
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d B b : ℕ} [NeZero B]

/-- A cut can only add active ports. Every original infinite retained
core point remains in the finite retained core once its physical site
is in the box, with no restriction on the new cut configuration. -/
theorem zeroCutMarkedGridCore_mem_finite_of_mem_box (hb : 0 < b)
    (L M K h : ℝ) (mark : Site d → Bool) (ω : Environment d)
    (digits : Fin d → ℕ → Fin b) (cut : PhysicalBond d → Bool) (j : ℕ) (x : Site d)
    (hx : x ∈ zeroCutMarkedGridCore (B := B) L M K h mark ω digits)
    (hbox : x ∈ digitRootBox B digits j) :
    x ∈ finiteMarkedGridCore (B := B) L M K h mark ω digits cut j := by
  let V : CutVolume d := ⟨digitRootBox B digits j,cut⟩
  let baseFinite := finiteMarkedGridBase (B := B) L M K h mark ω digits cut j
  let corners := rootedRetainedGridCorners (B := B) digits j baseFinite
  let corner := gridCellCorner B (gridCellIndex B x)
  have hactive : ∀ a, Nonreturning ω a →
      Active ω (keptBonds V.sites V.cuts) a :=
    fun a ha => active_of_nonreturning ω (keptBonds_finite _ _) ha
  have hbase (q : Site d) :
      zeroCutMarkedGridBase (B := B) L M K h mark ω q →
      baseFinite (q + tileOrigin digits 0 j) := by
    dsimp only [baseFinite]
    unfold zeroCutMarkedGridBase finiteMarkedGridBase rootedCorner
    rw [add_sub_cancel_right]
    apply markedCellGood_mono L M K h mark _
    · rw [Finset.inter_self]
      exact Finset.inter_subset_right
    · exact hactive
  change x ∈ V.retainedCore ω mark corners _
  rw [mem_retainedCore_of_uniqueCell V ω mark corners _ corner x
    (rootedRetainedGridCorners_unique digits j baseFinite x),
    rootedRetainedGridCorners_iff hb digits j baseFinite x hbox]
  obtain ⟨hm,hgood,hl⟩ := hx
  refine ⟨hm,fun k _ => goodAt_mono (L := fun _ => Site d) (alignedTileChildren digits) hbase
    k (alignedAncestor digits (gridCellIndex B x) k) (hgood k),?_⟩
  obtain ⟨line,i,hi,ha⟩ := hl
  exact ⟨line,i,hi,fun t σ => hactive _ (ha t σ)⟩

/-- The original letter is replayable on the real finite retained
chart, for all cuts, once its physical interval fits in that box. -/
theorem originalRouteLetter_cutCertificate_retained (hb : 0 < b) (L M K h : ℝ)
    {z : AnchorGeometrySample b d} {q : Site d} {R : ℕ} {a : OriginalRouteLetter d}
    (ha : originalRouteLetterValid (B := B) L M K h z q R a)
    (cut : PhysicalBond d → Bool) (j : ℕ)
    (hfit : ∀ m ≤ a.2.2.1,
      a.site (gridCellCorner B q) m ∈ digitRootBox B (anchorGeometryDigits z) j) :
    Nonempty (AxialIntervalInVolume
      ⟨digitRootBox B (anchorGeometryDigits z) j,cut⟩ (fun y => (z.2 y).2)
      (finiteMarkedGridCore (B := B) L M K h (fun y => (z.2 y).1)
        (fun y => (z.2 y).2) (anchorGeometryDigits z) cut j)
      (originalRouteLetterInterval L M K h ha)) := by
  apply originalRouteLetter_cutCertificate L M K h ha _ _ hfit
  · apply zeroCutMarkedGridCore_mem_finite_of_mem_box hb L M K h _ _ _ _ _ _ ha.2.1
    unfold OriginalRouteLetter.entry
    exact hfit _ (by split <;> omega)
  · apply zeroCutMarkedGridCore_mem_finite_of_mem_box hb L M K h _ _ _ _ _ _ ha.2.2.1
    unfold OriginalRouteLetter.exit
    exact hfit _ (by split <;> omega)

/-- Every letter of one selected word fits the exhausting rooted
boxes eventually, and all of its certificates then exist at once
for any cut configuration. -/
theorem selectOriginalAnchorRoute_eventually_cutCertificate (hb : 0 < b) (L M K h : ℝ)
    (z : AnchorGeometrySample b d) (q : Site d) (i : Fin d) (w : OriginalRouteWord d)
    (hs : selectOriginalAnchorRoute (B := B) L M K h z q i = some w)
    (hex : ∀ x, ∀ᶠ j in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) j) :
    ∃ (R : ℕ) (valid : ∀ a ∈ w, originalRouteLetterValid (B := B) L M K h z q R a),
      ∀ᶠ j in atTop, ∀ (cut : PhysicalBond d → Bool) (a) (ha : a ∈ w),
        Nonempty (AxialIntervalInVolume
          ⟨digitRootBox B (anchorGeometryDigits z) j,cut⟩ (fun y => (z.2 y).2)
          (finiteMarkedGridCore (B := B) L M K h (fun y => (z.2 y).1)
            (fun y => (z.2 y).2) (anchorGeometryDigits z) cut j)
          (originalRouteLetterInterval L M K h (valid a ha))) := by
  obtain ⟨m₁,m₂,x,y,_,_,hw⟩ :=
    ((selectOriginalAnchorRoute_some_iff L M K h z q i w).mp hs).1
  refine ⟨2*b^(max m₁ m₂), hw.2.2, ?_⟩
  have hfit : ∀ᶠ j in atTop, ∀ a ∈ w, ∀ m ≤ a.2.2.1,
      a.site (gridCellCorner B q) m ∈ digitRootBox B (anchorGeometryDigits z) j := by
    apply ((eventually_all_finite w.toFinset.finite_toSet).mpr ?_).mono
    · intro _ hj a ha
      exact hj a (List.mem_toFinset.mpr ha)
    · intro a _
      have he : ∀ᶠ j in atTop, ∀ m ∈ (Finset.range (a.2.2.1+1) : Finset ℕ),
          a.site (gridCellCorner B q) m ∈ digitRootBox B (anchorGeometryDigits z) j :=
        (eventually_all_finite (Finset.range (a.2.2.1+1)).finite_toSet).mpr (fun m _ => hex _)
      exact he.mono (fun _ hj m hm => hj m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  exact hfit.mono fun j hj cut a ha =>
    originalRouteLetter_cutCertificate_retained hb L M K h (hw.2.2 a ha) cut j (hj a ha)

end LorentzMirror.Homogenization
