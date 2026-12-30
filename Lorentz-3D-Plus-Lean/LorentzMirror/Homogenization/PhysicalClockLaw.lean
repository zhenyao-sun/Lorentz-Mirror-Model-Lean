import LorentzMirror.Homogenization.TerminalObservables
import LorentzMirror.Homogenization.TerminalSurvival
import Mathlib.Probability.ConditionalProbability

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- The physical pattern with a root cut, the first past cut at time
minus m+1, and the first future cut at time n+1. -/
def twoClockEvent (ω : Environment d) (a : State d) (m n : ℕ) :
    Set (PhysicalBond d → Bool) :=
  {c | c (physicalBond a) = true ∧
    (∀ j : ℕ, j < m → c (physicalBond (stateAtInt ω a (-((j : ℤ) + 1)))) = false) ∧
    (∀ j : ℕ, j < n → c (physicalBond (stateAtInt ω a ((j : ℤ) + 1))) = false) ∧
    c (physicalBond (stateAtInt ω a (-((m : ℤ) + 1)))) = true ∧
    c (physicalBond (stateAtInt ω a ((n : ℤ) + 1))) = true}

/-- Disjoint index sets in the true two-sided orbit give independent
finite cut cylinders whenever the frozen orbit is nonreturning. -/
theorem cut_pattern_weight_orbit (ω : Environment d) (a : State d)
    (ha : Nonreturning ω a) (rate : I) (U C : Finset ℤ) (hd : Disjoint U C) :
    latticeCutLaw d rate {c |
      (∀ j ∈ U, c (physicalBond (stateAtInt ω a j)) = false) ∧
      (∀ j ∈ C, c (physicalBond (stateAtInt ω a j)) = true)} =
      (ENNReal.ofReal (1 - (rate : ℝ))) ^ U.card * (ENNReal.ofReal (rate : ℝ)) ^ C.card := by
  classical
  let b (j : ℤ) := physicalBond (stateAtInt ω a j)
  have hb : Function.Injective b := physicalBond_stateAtInt_injective ω a ha
  have hdisj : Disjoint (U.image b) (C.image b) := by
    rw [Finset.disjoint_left]
    intro a hU hC
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hC
    exact Finset.disjoint_left.mp hd hj (hb he ▸ hk)
  have he : {c : PhysicalBond d → Bool |
      (∀ j ∈ U, c (b j) = false) ∧ (∀ j ∈ C, c (b j) = true)} =
      {c | (∀ j ∈ U.image b, c j = false) ∧ (∀ j ∈ C.image b, c j = true)} := by
    ext c
    simp [Finset.forall_mem_image]
  change latticeCutLaw d rate {c |
    (∀ j ∈ U, c (b j) = false) ∧ (∀ j ∈ C, c (b j) = true)} = _
  rw [he, cut_pattern_weight rate _ _ hdisj, Finset.card_image_of_injective _ hb,
    Finset.card_image_of_injective _ hb]

/-- Before conditioning, the two first-cut clocks carry three cut flags,
one at the root and one at each destination. This is uniform over the
frozen nonreturning trajectory, with no mixing assumption. -/
theorem twoClockEvent_weight (ω : Environment d) (a : State d)
    (ha : Nonreturning ω a) (rate : I) (m n : ℕ) :
    latticeCutLaw d rate (twoClockEvent ω a m n) =
      (ENNReal.ofReal (1 - (rate : ℝ))) ^ (m + n) * (ENNReal.ofReal (rate : ℝ)) ^ 3 := by
  let negTime (j : ℕ) : ℤ := -((j : ℤ) + 1)
  let posTime (j : ℕ) : ℤ := (j : ℤ) + 1
  let L := (Finset.range m).image negTime
  let R := (Finset.range n).image posTime
  let C : Finset ℤ := {0, negTime m, posTime n}
  have hL : ∀ i ∈ L, negTime m < i ∧ i < 0 := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hj' := Finset.mem_range.mp hj
    dsimp [negTime]
    omega
  have hR : ∀ i ∈ R, 0 < i ∧ i < posTime n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hj' := Finset.mem_range.mp hj
    dsimp [posTime]
    omega
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (lt_asymm (hL i hi).2 (hR i hj).1)
  have hd : Disjoint (L ∪ R) C := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have hi' := Finset.mem_union.mp hi
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hi' with h | h
    · have hx := hL i h
      rcases hj with rfl | rfl | rfl <;> simp [negTime, posTime] at hx <;> omega
    · have hx := hR i h
      rcases hj with rfl | rfl | rfl <;> simp [negTime, posTime] at hx <;> omega
  have hc : C.card = 3 := by
    have hne₁ : (0 : ℤ) ≠ negTime m := by dsimp [negTime]; omega
    have hne₂ : (0 : ℤ) ≠ posTime n := by dsimp [posTime]; omega
    have hne₃ : negTime m ≠ posTime n := by dsimp [negTime, posTime]; omega
    simp [C, Finset.card_insert_of_notMem, hne₁, hne₂, hne₃]
  have hcard : (L ∪ R).card = m + n := by
    have hn : Function.Injective negTime := fun _ _ he => by dsimp [negTime] at he; omega
    have hp : Function.Injective posTime := fun _ _ he => by dsimp [posTime] at he; omega
    rw [Finset.card_union_of_disjoint hLR]
    simp [L, R, Finset.card_image_of_injective _ hn, Finset.card_image_of_injective _ hp]
  have hE : twoClockEvent ω a m n = {c |
      (∀ j ∈ L ∪ R, c (physicalBond (stateAtInt ω a j)) = false) ∧
        (∀ j ∈ C, c (physicalBond (stateAtInt ω a j)) = true)} := by
    ext c
    simp only [twoClockEvent, Set.mem_ofPred_eq, Finset.forall_mem_union, L, R,
      Finset.forall_mem_image, Finset.mem_range, C, Finset.forall_mem_insert, Finset.mem_singleton,
      forall_eq, stateAtInt_zero, negTime, posTime]
    tauto
  rw [hE, cut_pattern_weight_orbit ω a ha rate (L ∪ R) C hd, hcard, hc]


theorem measurable_cutAt (a : State d) (j : ℤ) :
    Measurable (fun z : CutSampleSpace d => z.2 (physicalBond (stateAtInt z.1 a j))) := by
  apply measurable_to_countable'
  intro b
  have he : (fun z : CutSampleSpace d => z.2 (physicalBond (stateAtInt z.1 a j))) ⁻¹' {b} =
      ⋃ s : State d, {z : CutSampleSpace d | stateAtInt z.1 a j = s} ∩
        {z : CutSampleSpace d | z.2 (physicalBond s) = b} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hs, h⟩ => hs ▸ h⟩
  rw [he]
  refine MeasurableSet.iUnion fun s => ?_
  have hm : Measurable (fun z : CutSampleSpace d => z.2 (physicalBond s)) :=
    (measurable_pi_apply _).comp measurable_snd
  exact (((measurable_stateAtInt a j).comp measurable_fst) (measurableSet_singleton s)).inter
    (hm (measurableSet_singleton b))


theorem measurableSet_twoClockEvent (a : State d) (m n : ℕ) :
    MeasurableSet {z : CutSampleSpace d | z.2 ∈ twoClockEvent z.1 a m n} := by
  have hroot : MeasurableSet {z : CutSampleSpace d | z.2 (physicalBond a) = true} := by
    have h : Measurable (fun z : CutSampleSpace d => z.2 (physicalBond a)) := by
      simpa only [stateAtInt_zero] using measurable_cutAt a 0
    exact h (measurableSet_singleton true)
  have hpast : MeasurableSet {z : CutSampleSpace d | ∀ j : ℕ, j < m →
      z.2 (physicalBond (stateAtInt z.1 a (-((j : ℤ) + 1)))) = false} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurable_cutAt a _) (measurableSet_singleton false)
  have hfuture : MeasurableSet {z : CutSampleSpace d | ∀ j : ℕ, j < n →
      z.2 (physicalBond (stateAtInt z.1 a ((j : ℤ) + 1))) = false} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurable_cutAt a _) (measurableSet_singleton false)
  exact hroot.inter (hpast.inter (hfuture.inter
    (((measurable_cutAt a (-((m : ℤ) + 1))) (measurableSet_singleton true)).inter
      ((measurable_cutAt a ((n : ℤ) + 1)) (measurableSet_singleton true)))))

/-- Factorization with every measurable test event of the escaping frozen
field. The root and both clock endpoints are actual unordered cut bonds. -/
theorem twoClockEvent_frozen_joint (p : ℝ) (rate : I) (a : State d) (m n : ℕ)
    {S : Set (Environment d)} (hS : MeasurableSet S)
    (hEscape : ∀ ω ∈ S, Nonreturning ω a) :
    cutSampleLaw d p rate {z | z.1 ∈ S ∧ z.2 ∈ twoClockEvent z.1 a m n} =
      (environmentLaw d p) S * ((ENNReal.ofReal (1 - (rate : ℝ))) ^ (m + n) *
        (ENNReal.ofReal (rate : ℝ)) ^ 3) := by
  let w := (ENNReal.ofReal (1 - (rate : ℝ))) ^ (m + n) * (ENNReal.ofReal (rate : ℝ)) ^ 3
  have hm : MeasurableSet {z : CutSampleSpace d | z.1 ∈ S ∧
      z.2 ∈ twoClockEvent z.1 a m n} :=
    (measurable_fst hS).inter (measurableSet_twoClockEvent a m n)
  unfold cutSampleLaw
  rw [Measure.prod_apply hm]
  calc
    _ = ∫⁻ ω, S.indicator (fun _ => w) ω ∂environmentLaw d p := by
      apply lintegral_congr
      intro ω
      by_cases hω : ω ∈ S
      · have he : Prod.mk ω ⁻¹' {z | z.1 ∈ S ∧ z.2 ∈ twoClockEvent z.1 a m n} =
            twoClockEvent ω a m n := by ext c; simp [hω]
        rw [he, indicator_of_mem hω, twoClockEvent_weight ω a (hEscape ω hω)]
      · have he : Prod.mk ω ⁻¹' {z | z.1 ∈ S ∧ z.2 ∈ twoClockEvent z.1 a m n} = ∅ := by
          ext c
          simp [hω]
        rw [he, measure_empty, indicator_of_notMem hω]
    _ = _ := by rw [lintegral_indicator_const hS, mul_comm]

end LorentzMirror.Homogenization
