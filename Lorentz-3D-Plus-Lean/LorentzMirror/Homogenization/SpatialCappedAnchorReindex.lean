import LorentzMirror.Homogenization.SpatialCappedRouteCylinders
import LorentzMirror.Homogenization.SpatialCappedWordTranslation

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Every capped positive anchor increment is read from a fixed
finite family of slots rooted at the current spatial cell. The
partition consumes the actually re-rooted signed observation. -/
theorem ae_exposedCappedAnchorIntegral_reindex
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (f : State d → ℂ) (ε : ℝ)
    (i : Fin d) (J : ℕ) :
    let W := (finite_cappedOriginalAnchorWords (B := B) (b := b) L M K h 0 i J).toFinset
    ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ q : Site d,
      exposedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z =
        ∑ w ∈ W, (w.map fun a =>
          let c := (cappedAnchorLetterPartition (B := B) L M K h 0 i J w a).positive
            (B := B) L M K h (shiftPositiveObserved (B := B) q (observePositiveSigns rank z))
          let G (u : State d) := rootedGroundedWalkGradient (B := B) L M K h rank f
            (.inl (shiftState (cellOffset B q) u)) z / (ε : ℂ)
          cappedAnchorFirstCoefficient a c * G (a.firstPort (gridCellCorner B 0)) +
            cappedAnchorLastCoefficient a c * G (a.lastPort (gridCellCorner B 0))).sum := by
  intro W
  have hword := (rootedGeometry_preserves (b := b) (d := d) p rate).quasiMeasurePreserving.ae
    (ae_cappedOriginalAnchorWord_translate (B := B) L M K h p hb)
  have hflag := (observePositiveSigns_preserves (b := b) (d := d) p rate rank).quasiMeasurePreserving.ae
    (ae_positiveObservedOutgoing_translate (B := B) (b := b) L M K h p rate hpos rank hr hb)
  filter_upwards [hword,hflag] with z hz hf
  intro q
  let zs := shiftPositiveObserved (B := B) q (observePositiveSigns rank z)
  have hcap : cappedOriginalAnchorWord (B := B) L M K h 0 i J (forgetRootedCuts zs) =
      cappedOriginalAnchorWord (B := B) L M K h q i J (forgetRootedCuts z) := by
    change cappedOriginalAnchorWord (B := B) L M K h 0 i J
      (translateZeroGeometry (B := B) q (forgetRootedCuts z)) = _
    simpa using hz q 0 i J
  have hc : gridCellCorner B q = cellOffset B q + gridCellCorner B (0 : Site d) := by
    ext j
    simp [gridCellCorner, cellOffset]
  have hsite (v : OriginalRouteLetter d) (n : ℕ) :
      v.site (gridCellCorner B q) n = cellOffset B q + v.site (gridCellCorner B 0) n := by
    rw [hc]
    simp only [OriginalRouteLetter.site,add_assoc]
  have hfirst (v : OriginalRouteLetter d) :
      v.firstPort (gridCellCorner B q) = shiftState (cellOffset B q) (v.firstPort (gridCellCorner B 0)) := by
    simp only [OriginalRouteLetter.firstPort,shiftState,hsite]
  have hlast (v : OriginalRouteLetter d) :
      v.lastPort (gridCellCorner B q) = shiftState (cellOffset B q) (v.lastPort (gridCellCorner B 0)) := by
    simp only [OriginalRouteLetter.lastPort,shiftState,hsite]
  have hread (w : OriginalRouteWord d) (a : OriginalRouteLetter d) :
      (cappedAnchorLetterPartition (B := B) L M K h 0 i J w a).positive (B := B) L M K h zs =
        (cappedAnchorLetterPartition (B := B) L M K h q i J w a).positive (B := B) L M K h
          (observePositiveSigns rank z) := by
    change (decide (_ = some w), positiveObservedOutgoing (B := B) L M K h
      (a.firstPort (gridCellCorner B 0)) zs) = (decide (_ = some w), _)
    rw [hcap,show positiveObservedOutgoing (B := B) L M K h (a.firstPort (gridCellCorner B 0)) zs =
      positiveObservedOutgoing (B := B) L M K h (shiftState (cellOffset B q)
        (a.firstPort (gridCellCorner B 0))) (observePositiveSigns rank z) from hf q _, ← hfirst]
    rfl
  let F (w : OriginalRouteWord d) := (w.map fun a =>
    let c := (cappedAnchorLetterPartition (B := B) L M K h 0 i J w a).positive (B := B) L M K h zs
    let G (u : State d) := rootedGroundedWalkGradient (B := B) L M K h rank f
      (.inl (shiftState (cellOffset B q) u)) z / (ε : ℂ)
    cappedAnchorFirstCoefficient a c * G (a.firstPort (gridCellCorner B 0)) +
      cappedAnchorLastCoefficient a c * G (a.lastPort (gridCellCorner B 0))).sum
  change _ = ∑ w ∈ W, F w
  have hvanish (w : OriginalRouteWord d)
      (hw : cappedOriginalAnchorWord (B := B) L M K h 0 i J (forgetRootedCuts zs) ≠ some w) : F w = 0 := by
    unfold F
    have hs (a : OriginalRouteLetter d) :
        ((cappedAnchorLetterPartition (B := B) L M K h 0 i J w a).positive (B := B) L M K h zs).1 = false :=
      decide_eq_false hw
    simp only [cappedAnchorFirstCoefficient,cappedAnchorLastCoefficient,hs,Bool.false_eq_true,
      false_and,ite_false,zero_mul,zero_add,List.map_const',List.sum_replicate,nsmul_zero]
  cases he : cappedOriginalAnchorWord (B := B) L M K h q i J (forgetRootedCuts z) with
  | none =>
    simp only [exposedCappedAnchorIntegral,he]
    symm
    exact Finset.sum_eq_zero fun w _ => hvanish w (by simp [hcap,he])
  | some w =>
    have hw : w ∈ W := by
      unfold W
      rw [Set.Finite.mem_toFinset]
      exact ⟨forgetRootedCuts zs,hcap.trans he⟩
    rw [Finset.sum_eq_single_of_mem w hw fun v _ hv => hvanish v (by simp [hcap,he,Ne.symm hv])]
    unfold F
    simp only [exposedCappedAnchorIntegral,he,hread,← hfirst,← hlast]

end LorentzMirror.Homogenization
