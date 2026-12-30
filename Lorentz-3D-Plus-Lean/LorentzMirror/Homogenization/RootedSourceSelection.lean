import LorentzMirror.Homogenization.CanonicalFiniteGeometry

open Filter MeasureTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- A genuine physical source in the finite rooted test, selected by
the cut flag and by the inward orientation of its interior half. -/
def rootedFiniteSourceAt (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
    (a : State d) : Prop :=
  a.1 ∈ V.sites ∧ V.cut (physicalBond a) = true ∧ ¬ (V.exposureBoxOrientation ω s).outward a

theorem rootedFiniteSourceAt_iff_graph (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (K : Finset (Site d)) (mark : Site d → Bool) (a : State d)
    (ha : a.1 ∈ V.sites) :
    rootedFiniteSourceAt V ω s a ↔
      (finiteRootedGraphAt V ω s K mark a).1 = true ∧
        (finiteRootedGraphAt V ω s K mark a).2.2.2.1 = false := by
  unfold rootedFiniteSourceAt finiteRootedGraphAt
  rw [dite_eq_left ha]
  simp only [ha,true_and,decide_eq_false_iff_not]

/-- The genuine-cut source gate stabilizes with the signed graph and
uses the complementary inward-half test in the infinite score. -/
theorem rootedFiniteSourceAt_eventually_eq (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ a : State d, ∀ᶠ n in atTop,
      let z : RootedSignedSample b d := ((digits,η,cut),bits)
      let V := CutVolume.mk (digitRootBox B (sampleDigits z.1) n) cut
      rootedFiniteSourceAt V (sampleMatching z.1) (sharedPhysicalPathSigns V
        (sampleMatching z.1) rank hr bits) a ↔
        cut (physicalBond a) = true ∧ ¬ hasOutgoingPathWitness rank a z := by
  filter_upwards [finiteRootedGraphAt_eventually_eq (B := B) lineCap trailCap incompleteCap expansion
    rank hr digits η bits rate hpos hex] with cut hstab a
  filter_upwards [hex a.1,hstab a] with n hn h
  let z : RootedSignedSample b d := ((digits,η,cut),bits)
  let V := CutVolume.mk (digitRootBox B (sampleDigits z.1) n) cut
  let ω := sampleMatching z.1
  let s := sharedPhysicalPathSigns V ω rank hr bits
  let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
    (sampleMark z.1) ω (sampleDigits z.1) cut n
  change rootedFiniteSourceAt V ω s a ↔
    cut (physicalBond a) = true ∧ ¬ hasOutgoingPathWitness rank a z
  rw [rootedFiniteSourceAt_iff_graph V ω s K (sampleMark z.1) a hn,h]
  simp only [rootedGraphAt,decide_eq_false_iff_not]
  constructor
  · rintro ⟨hc,ho⟩
    change cut (physicalBond a) = true at hc
    have ha : Active ω (infiniteKept cut) a := Or.inl ⟨0,by
      rw [stateAt_zero,physicalBond_mem_infiniteKept,hc]
      decide⟩
    exact ⟨hc,fun hW => ho ⟨ha,hW⟩⟩
  · rintro ⟨hc,ho⟩
    exact ⟨hc,fun hh => ho hh.2⟩

/-- On a genuine cut the named finite source condition is exactly
the signed observation of the physical inward half. -/
theorem reportPhysicalSource_genuineCut_iff (V : CutVolume d)
    (w : FairProfile V.sites V.cuts) (a : State d) :
    let ω := profileEnvironment V.sites w.1
    let s := V.pathSignsOfHalfSigns ω w.2
    (V.cut (physicalBond a) = true ∧
      a.1 ∈ V.sites ∧ (V.exposureBoxOrientation ω s).active a ∧
        ¬ (V.exposureBoxOrientation ω s).outward a ∧
        physicalBond a ∉ keptBonds V.sites V.cuts) ↔ rootedFiniteSourceAt V ω s a := by
  intro ω s
  constructor
  · rintro ⟨hc,hs,_,ho,_⟩
    exact ⟨hs,hc,ho⟩
  · rintro ⟨hs,hc,ho⟩
    let p : V.PortAt := (⟨a.1,hs⟩,a.2)
    have ht : V.IsTerminated p := Or.inr hc
    have ha : (V.exposureBoxOrientation ω s).active a := by
      apply (V.exposureBoxOrientation_active ω s p).mpr
      have ht' := V.terminal_active ω ⟨p,ht⟩
      exact (V.active_cross ω (.inl p)).mp (by
        have he : V.cross (.inl p) = .inr ⟨p,ht⟩ := by
          simp [CutVolume.cross,ht]
        rwa [he])
    have hcut : physicalBond a ∉ keptBonds V.sites V.cuts := by
      intro h
      exact (physicalBond_mem_keptBonds.mp h).1 (by simpa [CutVolume.cuts,cutSet] using hc)
    exact ⟨hc,hs,ha,ho,hcut⟩

end LorentzMirror.Homogenization
