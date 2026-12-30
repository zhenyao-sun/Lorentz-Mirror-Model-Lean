import LorentzMirror.Homogenization.SpatialCappedAnchorWord
import LorentzMirror.Homogenization.ActualAnchorTranslation

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

private theorem cellCorner_translate (q s : Site d) :
    gridCellCorner B (q+s) = cellOffset B q + gridCellCorner B s := by
  ext j
  simp [gridCellCorner,cellOffset,Pi.add_apply,mul_add]

private theorem letterSite_translate (q s : Site d) (a : OriginalRouteLetter d) (m : ℕ) :
    a.site (gridCellCorner B (q+s)) m = cellOffset B q + a.site (gridCellCorner B s) m := by
  simp [OriginalRouteLetter.site,cellCorner_translate,add_assoc]

private theorem originalRouteJoins_cellTranslate (q s x y : Site d) (w : OriginalRouteWord d) :
    originalRouteJoins (gridCellCorner B (q+s)) (cellOffset B q + x) w (cellOffset B q + y) ↔
      originalRouteJoins (gridCellCorner B s) x w y := by
  induction w generalizing x with
  | nil => simp [originalRouteJoins]
  | cons a w ih =>
    simp only [originalRouteJoins,OriginalRouteLetter.entry,OriginalRouteLetter.exit,
      letterSite_translate,add_right_inj,ih]

private theorem routeEligible_cellTranslate (L M K h : ℝ) (q s x y : Site d)
    (z : AnchorGeometrySample b d) (R : ℕ) (w : OriginalRouteWord d)
    (hcore : ∀ x, x ∈ zeroCutMarkedGridCore (B := B) L M K h
        (fun t => ((translateZeroGeometry (B := B) q z).2 t).1)
        (fun t => ((translateZeroGeometry (B := B) q z).2 t).2)
        (anchorGeometryDigits (translateZeroGeometry (B := B) q z)) ↔
      cellOffset B q + x ∈ zeroCutMarkedGridCore (B := B) L M K h
        (fun t => (z.2 t).1) (fun t => (z.2 t).2) (anchorGeometryDigits z)) :
    originalRouteEligible (B := B) L M K h (translateZeroGeometry (B := B) q z) s R x y w ↔
      originalRouteEligible (B := B) L M K h z (q+s) R (cellOffset B q + x) (cellOffset B q + y) w := by
  simp only [originalRouteEligible]
  rw [originalRouteJoins_cellTranslate]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · have he : w.map (OriginalRouteLetter.entry (gridCellCorner B (q+s))) ++ [cellOffset B q + y] =
        (w.map (OriginalRouteLetter.entry (gridCellCorner B s)) ++ [y]).map (cellOffset B q + ·) := by
      simp only [List.map_append,List.map_map,List.map_singleton]
      congr 1
      apply List.map_congr_left
      intro a _
      simp [OriginalRouteLetter.entry,letterSite_translate]
    rw [he]
    exact (List.nodup_map_iff (fun _ _ hh => add_left_cancel hh)).symm
  · apply forall_congr'
    intro a
    apply forall_congr'
    intro _
    have hindex (t : Site d) : gridCellIndex B (cellOffset B q + t) = q + gridCellIndex B t :=
      walkCellIndex_translate q t
    simp only [originalRouteLetterValid]
    simp only [OriginalRouteLetter.entry,OriginalRouteLetter.exit,OriginalRouteLetter.firstPort,
      OriginalRouteLetter.lastPort,letterSite_translate,hcore,hindex]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    have hw : ∀ t, cellWithin R (gridCellIndex B t) s ↔
        cellWithin R (q + gridCellIndex B t) (q+s) := by
      intro t
      simp [cellWithin,Pi.add_apply,add_sub_add_left_eq_sub]
    simp only [hw]
    have hω : (fun t => ((translateZeroGeometry (B := B) q z).2 t).2) =
        translate (cellOffset B q) (fun t => (z.2 t).2) := rfl
    rw [hω]
    simp only [nonreturning_translate_iff,shiftState]
    rfl

/-- Re-rooting at a whole cell keeps the same relative word and the
same height cap. Its eligibility is transported with the original
frozen geometry, rather than with the positive cut realization. -/
theorem ae_cappedOriginalAnchorWord_translate (L M K h p : ℝ) (hb : 1 < b) :
    ∀ᵐ z ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p),
      ∀ (q s : Site d) (i : Fin d) (J : ℕ),
        cappedOriginalAnchorWord (B := B) L M K h s i J (translateZeroGeometry (B := B) q z) =
          cappedOriginalAnchorWord (B := B) L M K h (q+s) i J z := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  have hbox : ∀ᵐ z : AnchorGeometrySample b d ∂μ,
      ∀ x, ∀ᶠ k in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) k := by
    let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
    exact measurePreserving_fst.quasiMeasurePreserving.ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  have hshift (q : Site d) := (translateZeroGeometry_preserves (B := B) (b := b) p q).quasiMeasurePreserving.ae hbox
  filter_upwards [hbox,ae_all_iff.mpr hshift,ae_zeroSampleCore_translate (B := B) L M K h p hb]
    with z hz hz' htz
  intro q s i J
  let z' := translateZeroGeometry (B := B) q z
  let X := cellOffset B q
  have hcore (x : Site d) :=
    (by
      have hh := htz q x
      change x ∈ zeroSampleCore (B := B) L M K h z' ↔ X+x ∈ zeroSampleCore (B := B) L M K h z at hh
      rwa [zeroSampleCore_eq_of_exhaustion (B := B) L M K h z hz,
        zeroSampleCore_eq_of_exhaustion (B := B) L M K h z' (hz' q)] at hh :
      x ∈ zeroCutMarkedGridCore (B := B) L M K h (fun t => (z'.2 t).1) (fun t => (z'.2 t).2)
        (anchorGeometryDigits z') ↔
        X+x ∈ zeroCutMarkedGridCore (B := B) L M K h (fun t => (z.2 t).1) (fun t => (z.2 t).2)
          (anchorGeometryDigits z))
  have hanchor (r : Site d) :
      (originalAnchorHeightRead (B := B) L M K h r z').map (fun a => (a.1,X+a.2)) =
        originalAnchorHeightRead (B := B) L M K h (q+r) z :=
    zeroCutAnchor_cellTranslate (B := B) L M K h q r z
  have hsome (r : Site d) (j : ℕ) (x : Site d) :
      originalAnchorHeightRead (B := B) L M K h r z' = some (j,x) ↔
        originalAnchorHeightRead (B := B) L M K h (q+r) z = some (j,X+x) := by
    rw [← hanchor]
    cases he : originalAnchorHeightRead (B := B) L M K h r z' with
    | none => simp
    | some v => rcases v with ⟨k,y⟩; simp [add_right_inj]
  have hlink : q + (s + Port.displacement (i,true)) = q+s + Port.displacement (i,true) := by abel
  have hs₂ (j : ℕ) (x : Site d) := (hsome (s + Port.displacement (i,true)) j x)
  simp only [hlink] at hs₂
  have hheight (j : ℕ) : z' ∈ neighborAnchorHeightSlice (B := B) L M K h s i j ↔
      z ∈ neighborAnchorHeightSlice (B := B) L M K h (q+s) i j := by
    constructor
    · rintro ⟨l,m,x,y,hx,hy,hj⟩
      exact ⟨l,m,X+x,X+y,(hsome s l x).mp hx,(hs₂ m y).mp hy,hj⟩
    · rintro ⟨l,m,x,y,hx,hy,hj⟩
      have hx' : X + (x-X) = x := by abel
      have hy' : X + (y-X) = y := by abel
      exact ⟨l,m,x-X,y-X,(hsome s l _).mpr (hx'.symm ▸ hx),
        (hs₂ m _).mpr (hy'.symm ▸ hy),hj⟩
  have hword (w : OriginalRouteWord d) :
      originalAnchorRouteWordEligible (B := B) L M K h z' s i w ↔
        originalAnchorRouteWordEligible (B := B) L M K h z (q+s) i w := by
    constructor
    · rintro ⟨l,m,x,y,hx,hy,hw⟩
      exact ⟨l,m,X+x,X+y,(hsome s l x).mp hx,(hs₂ m y).mp hy,
        (routeEligible_cellTranslate (B := B) L M K h q s x y z _ w hcore).mp hw⟩
    · rintro ⟨l,m,x,y,hx,hy,hw⟩
      have hx' : X + (x-X) = x := by abel
      have hy' : X + (y-X) = y := by abel
      exact ⟨l,m,x-X,y-X,(hsome s l _).mpr (hx'.symm ▸ hx),(hs₂ m _).mpr (hy'.symm ▸ hy),
        (routeEligible_cellTranslate (B := B) L M K h q s (x-X) (y-X) z _ w hcore).mpr
          (by rwa [hx',hy'])⟩
  have hs' : selectOriginalAnchorRoute (B := B) L M K h z' s i =
      selectOriginalAnchorRoute (B := B) L M K h z (q+s) i := by
    apply Option.eq_of_eq_some
    intro w
    rw [selectOriginalAnchorRoute_some_iff,selectOriginalAnchorRoute_some_iff,hword]
    simp only [hword]
  change cappedOriginalAnchorWord (B := B) L M K h s i J z' = _
  simp only [cappedOriginalAnchorWord,hheight,hs']

end LorentzMirror.Homogenization
