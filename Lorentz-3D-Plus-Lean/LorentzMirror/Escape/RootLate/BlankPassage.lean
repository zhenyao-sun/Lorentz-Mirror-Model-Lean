import LorentzMirror.Escape.RootLate.LastWindow
import LorentzMirror.Escape.Coefficient.PhysicalRuns

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

def inCoordinateBox {d : ℕ} (low high : ℤ) (x : Site d) : Prop :=
  ∀ i, low ≤ x i ∧ x i ≤ high

private theorem blank_step_velocity {d : ℕ} {η : MarkedEnvironment d}
    (hη : ValidMarks η) (s : State d)
    (hblank : (η (step (matchingField η) s).1).1 = false) :
    (step (matchingField η) s).2 = s.2 := by
  have hm := hη _ hblank
  change (η (s.1+s.2.displacement)).2 = Matching.straight d at hm
  change (η (s.1+s.2.displacement)).2 s.2.opposite = s.2
  rw [hm]
  exact Port.opposite_opposite _

theorem blankPassage_position {d : ℕ} {η : MarkedEnvironment d} (hη : ValidMarks η)
    (s : State d) {n : ℕ}
    (hb : ∀ k, 0 < k → k ≤ n → (η (stateAt (matchingField η) s k).1).1 = false)
    (k : ℕ) (hk : k ≤ n+1) (i : Fin d) :
    (stateAt (matchingField η) s k).1 i = s.1 i + (k:ℤ)*s.2.displacement i := by
  let ω := matchingField η
  have hv (a : ℕ) (ha : a ≤ n) : (stateAt ω s a).2 = s.2 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [stateAt_succ,blank_step_velocity hη _ (by rw [← stateAt_succ]; exact hb _ (by omega) ha)]
      exact ih (by omega)
  induction k with
  | zero => simp
  | succ k ih =>
    change (stateAt ω s (k+1)).1 i = _
    rw [stateAt_succ]
    change (stateAt ω s k).1 i + (stateAt ω s k).2.displacement i = _
    rw [hv k (by omega), ih (by omega),Nat.cast_succ]
    ring

/-- Between exterior links, a piece with no marked interior visit
traverses an entire row of the box. This is a physical-time statement
derived from the original frozen trajectory. -/
theorem blankPassage_fullRow {d : ℕ} {η : MarkedEnvironment d} (hη : ValidMarks η)
    (s : State d) (low high : ℤ) {n : ℕ} (hn : 0 < n)
    (hstart : ¬ inCoordinateBox low high s.1)
    (hin : ∀ k, 0 < k → k ≤ n → inCoordinateBox low high (stateAt (matchingField η) s k).1)
    (hfinish : ¬ inCoordinateBox low high (stateAt (matchingField η) s (n+1)).1)
    (hb : ∀ k, 0 < k → k ≤ n → (η (stateAt (matchingField η) s k).1).1 = false) :
    (n : ℤ) = high - low + 1 := by
  let j := s.2.1
  let a := s.1 j
  let b := s.2.displacement j
  have hpos k (hk : k ≤ n+1) i := blankPassage_position hη s hb k hk i
  have hfixed (i : Fin d) (hi : i ≠ j) (k : ℕ) (hk : k ≤ n+1) :
      (stateAt (matchingField η) s k).1 i = s.1 i := by
    rw [hpos k hk]
    simp [Port.displacement,show i ≠ s.2.1 from hi]
  have hstay (i : Fin d) (hi : i ≠ j) : low ≤ s.1 i ∧ s.1 i ≤ high := by
    simpa only [hfixed i hi 1 (by omega)] using hin 1 (by omega) (by omega) i
  have h₀ : ¬(low ≤ a ∧ a ≤ high) := by
    intro ha
    apply hstart
    intro i
    by_cases he : i = j
    · simpa [he,a] using ha
    · exact hstay i he
  have hf : ¬(low ≤ a + ((n+1:ℕ):ℤ)*b ∧ a + ((n+1:ℕ):ℤ)*b ≤ high) := by
    intro ha
    apply hfinish
    intro i
    by_cases he : i = j
    · subst i
      rw [hpos _ le_rfl]
      exact ha
    · rw [hfixed i he (n+1) le_rfl]
      exact hstay i he
  have h₁ := hin 1 (by omega) (by omega) j
  rw [hpos 1 (by omega)] at h₁
  have h₂ := hin n hn le_rfl j
  rw [hpos n (by omega)] at h₂
  change low ≤ a + (1:ℤ)*b ∧ a + (1:ℤ)*b ≤ high at h₁
  change low ≤ a + (n:ℤ)*b ∧ a + (n:ℤ)*b ≤ high at h₂
  have hb' : b = 1 ∨ b = -1 := by
    simp only [b,j,Port.displacement,if_pos rfl]
    cases s.2.2 <;> simp
  rcases hb' with he | he <;> rw [he] at h₁ h₂ hf <;> omega

/-- Any disjoint collection of full-row passages consumes one row-length
of the interior-decision budget per passage. -/
theorem fullRows_count_le {ι : Type*} [Fintype ι] (length : ι → ℕ) (B T : ℕ)
    (hrow : ∀ q, B ≤ length q) (hbudget : ∑ q, length q ≤ T) :
    Fintype.card ι * B ≤ T := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun q _ => hrow q
  simpa using h.trans hbudget

end LorentzMirror.Escape.RootLate
