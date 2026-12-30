import LorentzMirror.Homogenization.ZeroCutRayTail
import LorentzMirror.Homogenization.RootedGridMeasurable
import LorentzMirror.Homogenization.RootedJumpShift
import LorentzMirror.Homogenization.RootedCoreShift

open Filter MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

abbrev RootedZeroCutSample (b d : ℕ) := (Fin d × ℕ → Fin b) × (Site d → Bool × Matching d)

variable {d B b : ℕ} [NeZero B] [NeZero b]

private def zeroSampleDigits (z : RootedZeroCutSample b d) (j : Fin d) (n : ℕ) : Fin b :=
  z.1 (j,n)

private def zeroSampleMatching (z : RootedZeroCutSample b d) : Environment d :=
  fun x => (z.2 x).2

private def zeroSampleMark (z : RootedZeroCutSample b d) (x : Site d) : Bool :=
  (z.2 x).1

/-- The exact finite long-jump event in the aligned chart at zero cut. -/
def rootedZeroCutLongJump (lineCap trailCap incompleteCap expansion : ℝ)
    (a : State d) (R n : ℕ) : Set (RootedZeroCutSample b d) :=
  {z | ∃ ha : a.1 ∈ digitRootBox B (zeroSampleDigits z) n,
    let V := CutVolume.mk (digitRootBox B (zeroSampleDigits z) n) (fun _ => false)
    V.LongJumpThrough (zeroSampleMatching z)
      (finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion (zeroSampleMark z)
        (zeroSampleMatching z) (zeroSampleDigits z) (fun _ => false) n)
      (.inl (⟨a.1,ha⟩,a.2)) (R : ℝ)}

/-- The original finite graph's jump event at the translated
crossing specified by the uniform ambient root. -/
def ambientZeroCutLongJump (lineCap trailCap incompleteCap expansion : ℝ)
    (a : State d) (R n : ℕ) (c : AmbientCell d (b^n)) (field : Site d → Bool × Matching d) :
    Prop :=
  let V := CutVolume.mk (cube d (B * b^n)) (fun _ => false)
  ∃ ha : ambientCellCorner B c + a.1 ∈ V.sites,
    V.LongJumpThrough (fun y => (field y).2)
      (uncenteredMarkedGridCore (B := B) (b := b) lineCap trailCap incompleteCap expansion
        (fun y => (field y).1) (fun y => (field y).2) (fun _ => false) n)
      (.inl (⟨ambientCellCorner B c + a.1,ha⟩,a.2)) (R : ℝ)

/-- Under the actual spatial recentering, the rooted tail event
is the tail event through the corresponding original-box dart. -/
theorem rootedZeroCutLongJump_recenter_iff (lineCap trailCap incompleteCap expansion : ℝ)
    (a : State d) (R n : ℕ) (digits : Fin d × ℕ → Fin b)
    (field : Site d → Bool × Matching d) :
    let c := digitAmbientRoot (fun j k => digits (j,k)) n
    let x := ambientCellCorner B c
    (digits,fun y => field (x+y)) ∈ rootedZeroCutLongJump (B := B)
      lineCap trailCap incompleteCap expansion a R n ↔
      ambientZeroCutLongJump (B := B) lineCap trailCap incompleteCap expansion a R n c field := by
  intro c x
  let V := CutVolume.mk (cube d (B * b^n)) (fun _ => false)
  let U := rebaseVolume V x
  let ω : Environment d := fun y => (field y).2
  let K := uncenteredMarkedGridCore (B := B) (b := b)
    lineCap trailCap incompleteCap expansion (fun y => (field y).1) ω (fun _ => false) n
  have hcore := finiteMarkedGridCore_eq_rebase_uncentered (B := B)
    lineCap trailCap incompleteCap expansion (fun y => (field y).1) ω (fun _ => false)
      (fun j k => digits (j,k)) n
  change (∃ ha : a.1 ∈ U.sites,
    U.LongJumpThrough (translate x ω)
      (finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        (fun y => (field (x+y)).1) (translate x ω) (fun j k => digits (j,k)) (fun _ => false) n)
      (.inl (⟨a.1,ha⟩,a.2)) (R : ℝ)) ↔
    ∃ ha : x+a.1 ∈ V.sites, V.LongJumpThrough ω K (.inl (⟨x+a.1,ha⟩,a.2)) (R : ℝ)
  change finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
      (fun y => (field (x+y)).1) (translate x ω) (fun j k => digits (j,k)) (fun _ => false) n =
    rebaseBox K x at hcore
  rw [hcore]
  have hm : a.1 ∈ U.sites ↔ x+a.1 ∈ V.sites := mem_rebaseBox _ _ _
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨hm.mp ha,(longJumpThrough_rebase_iff V x ω K _ R).mp h⟩
  · rintro ⟨ha,h⟩
    exact ⟨hm.mpr ha,(longJumpThrough_rebase_iff V x ω K _ R).mpr h⟩

/-- The event that the specified nonreturning zero-cut ray misses every
retained core vertex after its initial departure. -/
def rootedZeroCutMiss (lineCap trailCap incompleteCap expansion : ℝ)
    (a : State d) : Set (RootedZeroCutSample b d) :=
  {z | Nonreturning (zeroSampleMatching z) a ∧ ∀ k, 0 < k →
    (stateAt (zeroSampleMatching z) a k).1 ∉ zeroCutMarkedGridCore (B := B)
      lineCap trailCap incompleteCap expansion (zeroSampleMark z) (zeroSampleMatching z) (zeroSampleDigits z)}

omit [NeZero b] in
/-- Any eventual finite bound on the actual rooted long-jump
probability also bounds the zero-cut ray-miss probability. -/
theorem measure_rootedZeroCutMiss_le (hb : 1 < b) (p : ℝ)
    (lineCap trailCap incompleteCap expansion : ℝ) (a : State d) (R : ℕ) (bound : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutLongJump (B := B) lineCap trailCap incompleteCap expansion a R n) ≤ bound) :
    ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a) ≤ bound := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let A := rootedZeroCutMiss (b := b) (B := B) lineCap trailCap incompleteCap expansion a
  let E := rootedZeroCutLongJump (b := b) (B := B) lineCap trailCap incompleteCap expansion a R
  let F (m : ℕ) := ⋂ n : ℕ, ⋂ _ : m ≤ n, E n
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hd := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d) (ν := markedEnvironmentLaw d p)).ae
    (digitRootBox_exhausts_ae (B := B) (d := d) hb (Nat.pos_of_ne_zero (NeZero.ne B)))
  have hsub : ∀ᵐ z ∂μ, z ∈ A → z ∈ ⋃ m : ℕ, F m := by
    filter_upwards [hd] with z hz ha
    have h := zeroCut_coreAvoidance_eventually_longJump (B := B) (by omega : 0 < b)
      lineCap trailCap incompleteCap expansion (zeroSampleMark z) (zeroSampleMatching z)
      (zeroSampleDigits z) (fun _ _ => false) hz (fun _ => Eventually.of_forall fun _ => rfl)
      a ha.1 R ha.2
    obtain ⟨m,hm⟩ := eventually_atTop.mp h
    exact Set.mem_iUnion.mpr ⟨m,Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr (hm n)⟩
  have hmono : Monotone F := by
    intro m k hmk z hz
    exact Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hkn =>
      Set.mem_iInter.mp (Set.mem_iInter.mp hz n) (hmk.trans hkn)
  obtain ⟨k,hk⟩ := eventually_atTop.mp hbound
  refine (measure_mono_ae hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun m => (measure_mono ?_).trans (hk (max m k) (le_max_right _ _))
  exact fun _ hz => Set.mem_iInter.mp (Set.mem_iInter.mp hz (max m k)) (le_max_left _ _)

end LorentzMirror.Homogenization
