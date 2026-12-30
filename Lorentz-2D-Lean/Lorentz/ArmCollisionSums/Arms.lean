module

public import Lorentz.ExposureLaw
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ArmCollisionSums

open MeasureTheory Lorentz.Exposure
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {sites : Finset Vertex}

/-- The nominated pairing is ignored. A first blank return is a connection
of two ports inside the cut, before any interior exit. -/
def blankReturn (ω : Config) (x : Vertex) (v : ℕ) : Prop :=
  ReturnWithin ω x (square x (2 ^ v) : Set Vertex) (fun _ => True)

theorem blankReturn_mono (ω : Config) (x : Vertex) : Monotone (blankReturn ω x) := by
  intro u v huv h
  exact h.mono (square_mono x (Nat.pow_le_pow_right (by decide) huv)) (fun _ h => h)

theorem blankReturn_update (ω : Config) (x : Vertex) (v : ℕ) (p : Pairing) :
    blankReturn (Function.update ω x p) x v ↔ blankReturn ω x v := by
  exact ReturnWithin.congr fun y _ hy => Function.update_of_ne hy p ω

/-- A sampled nominee has four blank arms to the indicated cut. This event
depends on the sampled nomination and the physical filling. -/
def armEvent (exterior : Config) (i : ι) (v : ℕ) : Set (ExposureOutcome ι sites) :=
  {z | ∃ x, z.2.1 i = some x ∧ ¬blankReturn (fill sites exterior z.1) x v}

/-- The concrete event for the one-tile route bound. The recorded nominee
has its first return in the larger square and none in the smaller square. -/
def firstArmLoss (exterior : Config) (i : ι) (v : ℕ) : Set (ExposureOutcome ι sites) :=
  {z | ∃ x, z.2.1 i = some x ∧ ¬blankReturn (fill sites exterior z.1) x v ∧
    blankReturn (fill sites exterior z.1) x (v + 1)}

omit [Fintype ι] in
theorem armEvent_antitone (exterior : Config) (i : ι) :
    Antitone (armEvent (sites := sites) exterior i) := by
  intro u v huv z hz
  obtain ⟨x, hx, hno⟩ := hz
  exact ⟨x, hx, fun h => hno (blankReturn_mono _ _ huv h)⟩

omit [Fintype ι] in
theorem firstArmLoss_eq_sdiff (exterior : Config) (i : ι) (v : ℕ) :
    firstArmLoss (sites := sites) exterior i v =
      armEvent exterior i v \ armEvent exterior i (v + 1) := by
  ext z
  constructor
  · rintro ⟨x, hx, hlo, hhi⟩
    refine ⟨⟨x, hx, hlo⟩, ?_⟩
    rintro ⟨y, hy, hn⟩
    have he := Option.some.inj (hy.symm.trans hx)
    subst y
    exact hn hhi
  · rintro ⟨⟨x, hx, hlo⟩, hn⟩
    exact ⟨x, hx, hlo, by by_contra hh; exact hn ⟨x, hx, hh⟩⟩

omit [Fintype ι] in
theorem measurableSet_armEvent (exterior : Config) (i : ι) (v : ℕ) :
    MeasurableSet (armEvent (sites := sites) exterior i v) := by
  let S : Set ((sites → Pairing) × Option Vertex) :=
    {w | ∃ x, w.2 = some x ∧ ¬blankReturn (fill sites exterior w.1) x v}
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hp : Measurable (fun z : ExposureOutcome ι sites => (z.1, z.2.1 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  exact hS.preimage hp

omit [Fintype ι] in
theorem measurableSet_firstArmLoss (exterior : Config) (i : ι) (v : ℕ) :
    MeasurableSet (firstArmLoss (sites := sites) exterior i v) := by
  rw [firstArmLoss_eq_sdiff]
  exact (measurableSet_armEvent exterior i v).diff (measurableSet_armEvent exterior i (v + 1))

omit [Fintype ι] in
/-- Summing the exact first-loss events telescopes the arm probabilities.
The local bound is the only inverse-count estimate needed here. -/
theorem armEvent_probability_ge_of_firstLoss (μ : Measure (ExposureOutcome ι sites))
    [IsFiniteMeasure μ] (exterior : Config) (i : ι) (q : ℝ) (hq : 0 < q ∧ q < 1)
    {s t : ℕ} (hst : s ≤ t) {c L : ℝ}
    (hinit : c ≤ μ.real (armEvent exterior i s))
    (hloss : ∀ v ∈ Finset.Ico s t, μ.real (firstArmLoss exterior i v) ≤ L / κ q hq v) :
    c - L * (∑ v ∈ Finset.Ico s t, (κ q hq v)⁻¹) ≤ μ.real (armEvent exterior i t) := by
  let P (v : ℕ) := μ.real (armEvent exterior i v)
  have hdiff (v : ℕ) : μ.real (firstArmLoss exterior i v) = P v - P (v + 1) := by
    rw [firstArmLoss_eq_sdiff]
    exact measureReal_sdiff (armEvent_antitone exterior i (Nat.le_succ v))
      (measurableSet_armEvent exterior i (v + 1))
  have htele (n : ℕ) : (∑ v ∈ Finset.range n, (P v - P (v + 1))) = P 0 - P n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have he : (∑ v ∈ Finset.Ico s t, μ.real (firstArmLoss exterior i v)) = P s - P t := by
    simp only [hdiff]
    rw [Finset.sum_Ico_eq_sub _ hst, htele t, htele s]
    ring
  have hbound : P s - P t ≤ L * (∑ v ∈ Finset.Ico s t, (κ q hq v)⁻¹) := by
    rw [← he, Finset.mul_sum]
    exact Finset.sum_le_sum fun v hv => by simpa [div_eq_mul_inv] using hloss v hv
  change c ≤ P s at hinit
  change _ ≤ P t
  linarith

/-- The named finite exposure construction supplies a probability measure
for the arm and collision estimates. -/
instance finiteExposureLaw_isProbabilityMeasure (sites : Finset Vertex)
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1) :
    IsProbabilityMeasure (finiteExposureLaw sites exterior tile q hq c hcap) := by
  constructor
  rw [finiteExposureLaw, Measure.bind_apply MeasurableSet.univ
    (measurable_of_finite _).aemeasurable]
  simp

instance squareExposureLaw_isProbabilityMeasure (sites : Finset Vertex)
    (exterior : Config) (tile : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (b : ℕ) (η C : ℝ)
    (hη : 0 ≤ η) (hcap : ∀ i, (cap i : ℝ) ≤ C * κ q hq b)
    (hsmall : (4 * C^2) * η ≤ 1 / 2) :
    IsProbabilityMeasure (squareExposureLaw sites exterior tile cap q hq b η C hη hcap hsmall) := by
  unfold squareExposureLaw
  exact finiteExposureLaw_isProbabilityMeasure sites exterior _ q hq _ _

omit [Fintype ι] in
/-- If the reciprocal budget costs at most half the initial probability,
the nominee retains four arms to the final cut with at least that half. -/
theorem armEvent_probability_ge_half (μ : Measure (ExposureOutcome ι sites))
    [IsFiniteMeasure μ] (exterior : Config) (i : ι) (q : ℝ) (hq : 0 < q ∧ q < 1)
    {s t : ℕ} (hst : s ≤ t) {c L : ℝ}
    (hinit : c ≤ μ.real (armEvent exterior i s))
    (hloss : ∀ v ∈ Finset.Ico s t, μ.real (firstArmLoss exterior i v) ≤ L / κ q hq v)
    (hbudget : L * (∑ v ∈ Finset.Ico s t, (κ q hq v)⁻¹) ≤ c / 2) :
    c / 2 ≤ μ.real (armEvent exterior i t) := by
  have h := armEvent_probability_ge_of_firstLoss μ exterior i q hq hst hinit hloss
  linarith

end Lorentz.ArmCollisionSums
