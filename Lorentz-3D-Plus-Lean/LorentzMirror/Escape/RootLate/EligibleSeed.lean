import LorentzMirror.Escape.RootLate.SeedClearance
import LorentzMirror.Escape.RootLate.SeedSuccess

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

noncomputable def seedScale (p : ℝ) : ℕ := ⌈1/p⌉₊

theorem seedScale_bounds {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3)) :
    0 < seedScale p ∧ p * (seedScale p : ℝ) ≤ 2 ∧ 1/3 ≤ p * (↑(seedScale p / 2) : ℝ) := by
  have hinv : 0 < 1/p := div_pos zero_lt_one hp.1
  have h₁ : 1/p ≤ (seedScale p : ℝ) := Nat.le_ceil _
  have h₂ : (seedScale p : ℝ) < 1/p + 1 := Nat.ceil_lt_add_one hinv.le
  have hdiv : seedScale p ≤ 2*(seedScale p/2)+1 := by omega
  have hdiv' : (seedScale p : ℝ) ≤ 2*(↑(seedScale p/2):ℝ)+1 := by exact_mod_cast hdiv
  have hm := mul_le_mul_of_nonneg_left h₁ hp.1.le
  have hu := mul_le_mul_of_nonneg_left h₂.le hp.1.le
  have hv := mul_le_mul_of_nonneg_left hdiv' hp.1.le
  rw [mul_one_div_cancel hp.1.ne'] at hm
  rw [mul_add,mul_one_div_cancel hp.1.ne',mul_one] at hu
  have hpos : 0 < seedScale p := by
    have hz : (0:ℝ) < (seedScale p : ℝ) := hinv.trans_le h₁
    exact_mod_cast hz
  exact ⟨hpos,by linarith [hp.2],by linarith [hp.2]⟩

theorem trialNext_ne_of_dimension {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    trialNext j ≠ j := by
  have h : j.val + 1 ≤ d := Nat.succ_le_of_lt j.isLt
  rcases h.lt_or_eq with hlt | he
  · intro hEq
    have hv := congrArg Fin.val hEq
    rw [trialNext_val _ hlt] at hv
    omega
  · intro hEq
    have hv := congrArg Fin.val hEq
    rw [trialNext_last _ he] at hv
    omega

variable {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d) (forward : Fin d → Bool)
  (oldLines : Finset (Fin d × Site d)) (oldMarks : Finset (Site d))

noncomputable def actualSeedLengths (p : ℝ) (j : Fin d) : Finset ℕ :=
  permittedLengths (seedScale p) (x (axis j)) (forward j)
    (forbiddenCoordinates oldLines oldMarks x (axis j))

/-- An eligible finite record provides the exact concrete circumstances
needed by the seed success and successful displacement bounds. -/
theorem actualSeed_choice_bounds {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hbudget : 2 * (oldLines.card + oldMarks.card + 1) ≤ seedScale p) (j : Fin d) :
    seedScale p / 2 ≤ (actualSeedLengths axis x forward oldLines oldMarks p j).card ∧
      ∀ k ∈ actualSeedLengths axis x forward oldLines oldMarks p j,
        0 < k ∧ k ≤ 2*seedScale p ∧ x (axis j) + signedOffset (forward j) k ∉
          forbiddenCoordinates oldLines oldMarks x (axis j) := by
  constructor
  · have h := permittedLengths_card (seedScale p) (x (axis j)) (forward j)
      (forbiddenCoordinates oldLines oldMarks x (axis j))
    have h' := forbiddenCoordinates_card_le oldLines oldMarks x (axis j)
    unfold actualSeedLengths
    omega
  · intro k hk
    have hk₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    exact ⟨(seedScale_bounds hp).1.trans_le hk₁.1,hk₁.2,(Finset.mem_filter.mp hk).2⟩

theorem actualSeed_success {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hd : 2 ≤ d) (incoming : Port d)
    (hincoming : incoming.1 = axis ⟨d-1, by omega⟩)
    (S : Finset (Site d)) (A : Site d → Set (MarkedSite d))
    (hA : ∀ z, MeasurableSet (A z))
    (hpos : 0 < (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A)).toReal)
    (hx : x ∉ S)
    (hcover : ∀ z ∈ S, ∃ a ∈ oldLines, onLine a.1 a.2 z)
    (hparallel : ∀ a ∈ oldLines, a.1 = axis ⟨0,by omega⟩ → ¬onLine a.1 a.2 x)
    (hmarks : ∀ z ∈ oldMarks, ¬onLine (axis ⟨0,by omega⟩) x z)
    (hblank : ∀ z ∈ S, z ∉ oldMarks → A z ⊆ blank d)
    (hbudget : 2 * (oldLines.card + oldMarks.card + 1) ≤ seedScale p) :
    let first : Fin d := ⟨0,by omega⟩
    let shift := (trialPort axis forward first).displacement
    let allowed := actualSeedLengths axis x forward oldLines oldMarks p
    let hp' (v : ∀ j, ↥(allowed j)) (j : Fin d) :=
      ((actualSeed_choice_bounds axis x forward oldLines oldMarks hp hbudget j).2 _ (v j).property).1
    let W := fun v : ∀ j, ↥(allowed j) =>
      (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A ∩
          trialEvent axis x forward incoming first (fun j => (v j).val) (hp' v))).toReal /
        (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A ∩ {η | (η x).1 = true})).toReal
    (2*(d:ℝ)-1)⁻¹ ^ (d+1) * (1/3)^d * Real.exp (-(8*d:ℝ)) ≤ ∑ v, W v ∧
    ∀ y, (∑ v, if seedEndpoint x axis forward (fun j => (v j).val) + shift = y then W v else 0) /
      (∑ v,W v) ≤ seedAtomConstant d * p^d := by
  let first : Fin d := ⟨0,by omega⟩
  let allowed := actualSeedLengths axis x forward oldLines oldMarks p
  have hc := actualSeed_choice_bounds axis x forward oldLines oldMarks hp hbudget
  have hℓ (j : Fin d) (k : ℕ) (hk : k ∈ allowed j) : 0 < k ∧ k ≤ 2*seedScale p :=
    ⟨((hc j).2 k hk).1,((hc j).2 k hk).2.1⟩
  have ht : ∀ j, trialPort axis forward (trialNext j) ≠ (trialPort axis forward j).opposite := by
    intro j he
    exact trialNext_ne_of_dimension hd j (axis.injective (congrArg Prod.fst he))
  have hf : trialPort axis forward first ≠ incoming.opposite := by
    intro he
    have hn := axis.injective ((congrArg Prod.fst he).trans hincoming)
    have hh := congrArg Fin.val hn
    dsimp [first] at hh
    omega
  exact seed_success_bounds axis x _ forward incoming first ⟨hp.1,hp.2.trans (by norm_num)⟩
    S A hA hpos allowed (seedScale p) (seedScale p/2) (seedScale_bounds hp).2.1
    (seedScale_bounds hp).2.2 (fun j => (hc j).1) hℓ
    (fun v => trialMarks_fresh_of_line_record (by omega : 0 < d) axis x forward _ _ oldLines oldMarks
      S hx hcover hparallel (fun j => ((hc j).2 _ (v j).property).2.2))
    (fun v z hz hb => by
      obtain ⟨j,k,_,_,rfl⟩ := (mem_flightBlanks_iff axis x forward _ _ z).mp hb
      exact hblank _ hz (trialPositive_avoids_oldMarks (by omega : 0 < d) axis x forward _ _
        oldLines oldMarks hmarks (fun j => ((hc j).2 _ (v j).property).2.2) j k))
    hf ht

end LorentzMirror.Escape.RootLate
