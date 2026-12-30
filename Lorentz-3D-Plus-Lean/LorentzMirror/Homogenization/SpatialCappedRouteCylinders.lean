import LorentzMirror.Homogenization.SpatialCappedAnchorReadout
import LorentzMirror.Homogenization.SpatialCycleCylinders

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Frozen-geometry bit selecting one exact height-capped route word,
independent of signs and positive cuts. -/
def cappedAnchorWordCylinder (L M K h : ℝ) (q : Site d) (i : Fin d) (J : ℕ)
    (word : OriginalRouteWord d) : Set (RootedZeroSignedSample b d) :=
  {z | cappedOriginalAnchorWord (B := B) L M K h q i J z.1 = some word}

theorem cappedAnchorWordCylinder_mem_observedSignCylinders (L M K h : ℝ) (q : Site d)
    (i : Fin d) (J : ℕ) (word : OriginalRouteWord d) :
    cappedAnchorWordCylinder (B := B) (b := b) L M K h q i J word ∈ observedSignCylinders := by
  let S : Finset (State d) := ∅
  let R : Set (AnchorGeometrySample b d × (S → Bool)) :=
    Prod.fst ⁻¹' {z : AnchorGeometrySample b d |
      cappedOriginalAnchorWord (B := B) L M K h q i J z = some word}
  exact ⟨S,R,measurable_fst (measurableSet_cappedOriginalAnchorWord_some (B := B) L M K h q i J word),rfl⟩

/-- Countably many route word masks suffice jointly for every finite
height, every neighbor and every possible finite original word. -/
def cappedAnchorWordCylinders (L M K h : ℝ) : Set (Set (RootedZeroSignedSample b d)) :=
  Set.range (fun a : Site d × Fin d × ℕ × OriginalRouteWord d =>
    cappedAnchorWordCylinder (B := B) L M K h a.1 a.2.1 a.2.2.1 a.2.2.2)

theorem cappedAnchorWordCylinders_countable (L M K h : ℝ) :
    (cappedAnchorWordCylinders (B := B) (b := b) (d := d) L M K h).Countable :=
  Set.countable_range _

theorem cappedAnchorWordCylinders_subset (L M K h : ℝ) :
    cappedAnchorWordCylinders (B := B) (b := b) (d := d) L M K h ⊆ observedSignCylinders := by
  rintro _ ⟨x,rfl⟩
  exact cappedAnchorWordCylinder_mem_observedSignCylinders (B := B) L M K h
    x.1 x.2.1 x.2.2.1 x.2.2.2

/-- A single sufficiently fine partition includes both the actual
capped word bit and the true departure flag for any of its letters.
It yields the exact test coefficient on both observed laws. -/
theorem exists_cappedAnchorLetterCoefficients
    (L M K h : ℝ) (q : Site d) (i : Fin d) (J : ℕ)
    (word : OriginalRouteWord d) (a : OriginalRouteLetter d)
    (E : ℕ → Set (RootedZeroSignedSample b d)) (S : ℕ → Finset (State d))
    (D : ∀ n, DeparturePartition b d (S n) (Fin n → Bool))
    (hinclude : cappedAnchorWordCylinders (B := B) L M K h ⊆ Set.range E)
    (hflag : ∀ a : State d, ∃ j : ℕ, E j = {z : RootedZeroSignedSample b d | z.2 a = true})
    (hzero : ∀ n (z : RootedZeroSignedSample b d) (j : Fin n),
      (D n).zero (B := B) L M K h z j = decide (zeroDepartureView (B := B) L M K h z ∈ E j))
    (hplus : ∀ n (z : RootedSignedSample b d) (j : Fin n),
      (D n).positive (B := B) L M K h z j =
        decide ((forgetRootedCuts z, fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E j)) :
    let D₀ := cappedAnchorLetterPartition (B := B) L M K h q i J word a
    ∃ (m : ℕ) (read : (Fin m → Bool) → Bool × Bool),
      (∀ z, read ((D m).positive (B := B) L M K h z) = D₀.positive (B := B) L M K h z) ∧
      (∀ z, read ((D m).zero (B := B) L M K h z) = D₀.zero (B := B) L M K h z) := by
  intro D₀
  obtain ⟨j,hj⟩ := hinclude (Set.mem_range_self (q,i,J,word))
  obtain ⟨l,hl⟩ := hflag (a.firstPort (gridCellCorner B q))
  let m := max j l + 1
  let j' : Fin m := ⟨j,Nat.lt_succ_of_le (le_max_left _ _)⟩
  let l' : Fin m := ⟨l,Nat.lt_succ_of_le (le_max_right _ _)⟩
  refine ⟨m,fun u => (u j',u l'),?_,?_⟩
  · intro z
    change ((D m).positive (B := B) L M K h z j', (D m).positive (B := B) L M K h z l') = _
    rw [hplus m z j',hplus m z l']
    change (decide ((forgetRootedCuts z, fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E j),
      decide ((forgetRootedCuts z, fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E l)) = _
    rw [show E j = cappedAnchorWordCylinder (B := B) L M K h q i J word from hj,hl]
    simp [cappedAnchorWordCylinder,D₀,cappedAnchorLetterPartition,DeparturePartition.positive]
    exact decide_eq_decide.mpr Iff.rfl
  · intro z
    change ((D m).zero (B := B) L M K h z j', (D m).zero (B := B) L M K h z l') = _
    rw [hzero m z j',hzero m z l']
    change (decide (zeroDepartureView (B := B) L M K h z ∈ E j),
      decide (zeroDepartureView (B := B) L M K h z ∈ E l)) = _
    rw [show E j = cappedAnchorWordCylinder (B := B) L M K h q i J word from hj,hl]
    simp [cappedAnchorWordCylinder,zeroDepartureView,D₀,cappedAnchorLetterPartition,DeparturePartition.zero]
    constructor
    · exact decide_eq_decide.mpr Iff.rfl
    · exact Bool.decide_eq_true

end LorentzMirror.Homogenization
