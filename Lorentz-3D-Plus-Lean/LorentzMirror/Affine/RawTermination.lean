import LorentzMirror.Affine.RawCoupling
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- Each pending subtree is allocated one full scan per unit of its
branching budget, less the slots its active ray has already passed. -/
def scanFuel (cutoff : ℕ) (tasks : List (RayTask d)) : ℕ :=
  (tasks.map fun t => cutoff * searchBudget d t.depth - t.distance).sum

@[simp] theorem scanFuel_nil (cutoff : ℕ) : scanFuel cutoff ([] : List (RayTask d)) = 0 := rfl

@[simp] theorem scanFuel_cons (cutoff : ℕ) (t : RayTask d) (ts : List (RayTask d)) :
    scanFuel cutoff (t :: ts) =
      (cutoff * searchBudget d t.depth - t.distance) + scanFuel cutoff ts := rfl

@[simp] theorem scanFuel_append (cutoff : ℕ) (a b : List (RayTask d)) :
    scanFuel cutoff (a ++ b) = scanFuel cutoff a + scanFuel cutoff b := by
  simp [scanFuel]

theorem scanFuel_le (cutoff : ℕ) (ts : List (RayTask d)) :
    scanFuel cutoff ts ≤ cutoff * pendingBudget ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [scanFuel_cons, pendingBudget_cons, Nat.mul_add]
    exact Nat.add_le_add (Nat.sub_le _ _) ih

def WithinCutoff (cutoff : ℕ) (tasks : List (RayTask d)) : Prop :=
  ∀ t ∈ tasks, t.distance < cutoff

theorem recordFlag_withinCutoff (cutoff : ℕ) (hc : 1 < cutoff) (s : SearchState d) (b : Bool)
    (h : WithinCutoff cutoff s.pending) : WithinCutoff cutoff (recordFlag cutoff s b).pending := by
  cases hp : s.pending with
  | nil => simp [recordFlag, hp, WithinCutoff]
  | cons t ts =>
    cases b
    · by_cases hb : t.distance + 1 ≥ cutoff
      · simp [recordFlag, hp, hb, WithinCutoff]
      · intro q hq
        simp only [recordFlag, hp, Bool.false_eq_true, ite_false, ite_eq_right hb] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.lt_of_not_ge hb
        · exact h q (hp ▸ List.mem_cons_of_mem t hq)
    · by_cases hb : conflicts t s
      · simp [recordFlag, hp, hb, WithinCutoff]
      · intro q hq
        simp only [recordFlag, hp, ite_true, ite_eq_right hb] at hq
        rcases List.mem_append.mp hq with hq | hq
        · exact h q (hp ▸ List.mem_cons_of_mem t hq)
        · simpa [child_distance t q hq] using hc

theorem recordFlag_fuel_decreases (cutoff : ℕ) (s : SearchState d) (b : Bool)
    (h : WithinCutoff cutoff s.pending) (hl : s.pending ≠ []) :
    scanFuel cutoff (recordFlag cutoff s b).pending < scanFuel cutoff s.pending := by
  cases hp : s.pending with
  | nil => contradiction
  | cons t ts =>
    have hd := h t (hp ▸ List.mem_cons_self)
    have hpBudget := searchBudget_pos d t.depth
    have hprod : cutoff ≤ cutoff * searchBudget d t.depth :=
      Nat.le_mul_of_pos_right cutoff hpBudget
    rw [scanFuel_cons]
    cases b
    · by_cases hb : t.distance + 1 ≥ cutoff
      · simp only [recordFlag, hp, Bool.false_eq_true, ite_false, ite_eq_left hb, scanFuel_nil]
        omega
      · simp only [recordFlag, hp, Bool.false_eq_true, ite_false, ite_eq_right hb, scanFuel_cons,
          RayTask.advance]
        omega
    · by_cases hb : conflicts t s
      · simp only [recordFlag, hp, ite_true, ite_eq_left hb, scanFuel_nil]
        omega
      · simp only [recordFlag, hp, ite_true, ite_eq_right hb, scanFuel_append]
        have hk := Nat.mul_le_mul_left cutoff (t.children_budget)
        rw [Nat.mul_add, Nat.mul_one] at hk
        have hf := scanFuel_le cutoff t.children
        omega

theorem replay_active_length_lt_fuel (cutoff : ℕ) (hc : 1 < cutoff) (s : SearchState d)
    (h : List Bool) (hs : WithinCutoff cutoff s.pending)
    (ha : (replay cutoff s h).pending ≠ []) : h.length < scanFuel cutoff s.pending := by
  induction h generalizing s with
  | nil =>
    cases hp : s.pending with
    | nil => exact (ha hp).elim
    | cons t ts =>
      have hd := hs t (hp ▸ List.mem_cons_self)
      have hprod : cutoff ≤ cutoff * searchBudget d t.depth :=
        Nat.le_mul_of_pos_right cutoff (searchBudget_pos d t.depth)
      rw [scanFuel_cons]
      simp only [List.length_nil]
      omega
  | cons b h ih =>
    have hstep := ih (recordFlag cutoff s b) (recordFlag_withinCutoff cutoff hc s b hs) ha
    have hf := recordFlag_fuel_decreases cutoff s b hs (active_take cutoff s (b :: h) 0 ha)
    simp only [List.length_cons]
    omega

/-- The pre-matching exploration stops in at most one cutoff per unit of
the deterministic four-root branching budget, for every flag field. -/
theorem two_window_terminates (cutoff : ℕ) (lower₁ lower₂ : Site d) (normal : Fin d)
    (depth : ℕ) (hc : 1 < cutoff) (h : List Bool)
    (hlen : cutoff * (4 * searchBudget d depth) ≤ h.length) :
    (replay cutoff (initial lower₁ lower₂ normal depth) h).pending = [] := by
  let s := initial lower₁ lower₂ normal depth
  have hw : WithinCutoff cutoff s.pending := by
    have hp : 0 < cutoff := by omega
    simp [WithinCutoff, s, initial, hp]
  by_contra ha
  have hf := replay_active_length_lt_fuel cutoff hc s h hw ha
  have hb := scanFuel_le cutoff s.pending
  have he : pendingBudget s.pending = 4 * searchBudget d depth := by
    simp only [s, initial, pendingBudget_cons, pendingBudget_nil, add_zero]
    omega
  rw [he] at hb
  exact (not_lt_of_ge (hb.trans hlen)) hf

/-- The two stopped outputs coincide away from the joint raw failure event.
The conclusion includes the flag stage's completion, and leaves the
matching sample untouched. -/
theorem two_window_coupled_output (cutoff : ℕ) (lower₁ lower₂ : Site d)
    (normal : Fin d) (depth : ℕ) (hc : 1 < cutoff) (F : Site d ⊕ ℕ → Bool) :
    let s := initial lower₁ lower₂ normal depth
    let T := cutoff * (4 * searchBudget d depth)
    let ask := query cutoff s
    let real := replay cutoff s (Adaptive.physicalHistory ask (fun x => F (.inl x)) T)
    let ideal := replay cutoff s (Adaptive.history ask F T)
    F ∉ idealFails cutoff s ∪ seedFails cutoff s (seedAnchors lower₁ lower₂ normal) ∪
      activeDisagrees cutoff s →
    real = ideal ∧ ideal.pending = [] ∧ ideal.failed = false := by
  dsimp only
  let s := initial lower₁ lower₂ normal depth
  let T := cutoff * (4 * searchBudget d depth)
  let ask := query cutoff s
  intro hg
  have ha : F ∉ activeDisagrees cutoff s := fun hh => hg (Or.inr hh)
  have hi : F ∉ idealFails cutoff s := fun hh => hg (Or.inl (Or.inl hh))
  exact ⟨replay_physical_eq_ideal cutoff s F ha T,
    two_window_terminates cutoff lower₁ lower₂ normal depth hc _
      (by rw [Adaptive.length_history]),
    Bool.eq_false_iff.mpr (fun h => hi ⟨T, h⟩)⟩

end LorentzMirror.Affine.Raw
