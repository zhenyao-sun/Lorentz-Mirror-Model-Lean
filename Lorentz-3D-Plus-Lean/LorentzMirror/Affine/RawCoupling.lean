import LorentzMirror.Affine.RawRepeatCount

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

theorem seedSafeHistory_of_answers (cutoff : ℕ) (s : SearchState d)
    (seeds : List (Site d)) (F : Site d ⊕ ℕ → Bool) (n : ℕ)
    (h : ∀ j < n, Adaptive.answer (query cutoff s) F j = true →
      SeedSafe seeds (replay cutoff s (Adaptive.history (query cutoff s) F j))) :
    SeedSafeHistory cutoff seeds s (Adaptive.history (query cutoff s) F n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Adaptive.history, seedSafeHistory_append]
    exact ⟨ih (fun j hj => h j (by omega)), h n (by omega), trivial⟩

def idealFails (cutoff : ℕ) (s : SearchState d) : Set (Site d ⊕ ℕ → Bool) :=
  {F | ∃ n, (replay cutoff s (Adaptive.history (query cutoff s) F n)).failed = true}

def seedFails (cutoff : ℕ) (s : SearchState d) (seeds : List (Site d)) :
    Set (Site d ⊕ ℕ → Bool) :=
  {F | ∃ n, Adaptive.answer (query cutoff s) F n = true ∧
    ¬SeedSafe seeds (replay cutoff s (Adaptive.history (query cutoff s) F n))}

def activeDisagrees (cutoff : ℕ) (s : SearchState d) : Set (Site d ⊕ ℕ → Bool) :=
  {F | ∃ n, let ask := query cutoff s
            (replay cutoff s (Adaptive.history ask F n)).pending ≠ [] ∧
              (∀ j < n, Adaptive.answer ask F j =
                F (.inl (ask (Adaptive.history ask F j)))) ∧
              Adaptive.answer ask F n ≠ F (.inl (ask (Adaptive.history ask F n)))}

theorem activeDisagrees_diff_subset (cutoff : ℕ) (lower₁ lower₂ : Site d) (normal tangent : Fin d)
    (ht : tangent ≠ normal) (hd : lower₁ tangent ≠ lower₂ tangent)
    (depth : ℕ) (hc : 1 < cutoff) :
    let s := initial lower₁ lower₂ normal depth
    let ask := query cutoff s
    let M := 4 * searchBudget d depth
    activeDisagrees cutoff s \ seedFails cutoff s (seedAnchors lower₁ lower₂ normal) ⊆
      {F | ∃ n, Adaptive.repeated ask (Adaptive.history ask F n) ∧
        Adaptive.previousRepeats ask (Adaptive.history ask F n) < M * (d * (4 + M)) + 1 ∧
        Adaptive.answer ask F n = true} := by
  let s := initial lower₁ lower₂ normal depth
  let ask := query cutoff s
  let seeds := seedAnchors lower₁ lower₂ normal
  let M := 4 * searchBudget d depth
  dsimp only
  rintro F ⟨hm, hseed⟩
  change ∃ n, (replay cutoff s (Adaptive.history ask F n)).pending ≠ [] ∧
    (∀ j < n, Adaptive.answer ask F j = F (.inl (ask (Adaptive.history ask F j)))) ∧
    Adaptive.answer ask F n ≠ F (.inl (ask (Adaptive.history ask F n))) at hm
  obtain ⟨n, hl, hagree, hdiff⟩ := hm
  let h := Adaptive.history ask F n
  have hs : SeedSafeHistory cutoff seeds s h :=
    seedSafeHistory_of_answers cutoff s seeds F n
      (fun j _ htrue => Classical.byContradiction fun hu => hseed ⟨j, htrue, hu⟩)
  have hre : Adaptive.repeated ask h := by
    by_contra hnot
    apply hdiff
    unfold Adaptive.answer Adaptive.source
    change F (if Adaptive.repeated ask h then .inr h.length else .inl (ask h)) = _
    rw [ite_eq_right hnot]
  have hblank := active_repeat_physical_blank cutoff lower₁ lower₂ normal tangent hd ht depth F n
    hl hs hagree hre
  have hcount := two_window_repeat_budget cutoff lower₁ lower₂ normal tangent ht hd depth hc h hl hs
  have ha : Adaptive.answer ask F n = true := by
    change Adaptive.answer ask F n ≠ F (.inl (ask h)) at hdiff
    change F (.inl (ask h)) = false at hblank
    rw [hblank] at hdiff
    simpa using hdiff
  exact ⟨n, hre, Nat.lt_succ_of_le hcount, ha⟩

/-- Joint law for all raw flag failure channels before any matching is
revealed. The event includes coordinate collisions, timeout, initial
anchor exclusions, and the first physical/ideal disagreement while the
scheduler is active. -/
theorem two_window_raw_joint_failure (cutoff : ℕ) (lower₁ lower₂ : Site d) (normal tangent : Fin d)
    (ht : tangent ≠ normal) (hd : lower₁ tangent ≠ lower₂ tangent)
    (depth : ℕ) (hc : 1 < cutoff) (p : I) :
    let s := initial lower₁ lower₂ normal depth
    let M := 4 * searchBudget d depth
    let B := M * (d * (4 + M)) + 1
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
    μ (idealFails cutoff s ∪ seedFails cutoff s (seedAnchors lower₁ lower₂ normal) ∪
      activeDisagrees cutoff s) ≤
      ((M : ℝ≥0∞)^2 * ENNReal.ofReal (p : ℝ) +
        (M : ℝ≥0∞) * (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ (cutoff - 1)) +
        (M : ℝ≥0∞) * (4 * ENNReal.ofReal (p : ℝ)) +
        (B : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) := by
  dsimp only
  let s := initial lower₁ lower₂ normal depth
  let M := 4 * searchBudget d depth
  let B := M * (d * (4 + M)) + 1
  let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
  let bad₁ := idealFails cutoff s
  let bad₂ := seedFails cutoff s (seedAnchors lower₁ lower₂ normal)
  let bad₃ := activeDisagrees cutoff s
  have he : bad₁ ∪ bad₂ ∪ bad₃ = bad₁ ∪ bad₂ ∪ (bad₃ \ bad₂) := by
    ext F
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  change μ (bad₁ ∪ bad₂ ∪ bad₃) ≤ _
  rw [he]
  have h3 : μ (bad₃ \ bad₂) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) :=
    (measure_mono (activeDisagrees_diff_subset cutoff lower₁ lower₂ normal tangent ht hd depth hc)).trans
      (Adaptive.bounded_repeat_failure (query cutoff s) B p)
  calc
    _ ≤ μ (bad₁ ∪ bad₂) + μ (bad₃ \ bad₂) := measure_union_le _ _
    _ ≤ μ bad₁ + μ bad₂ + μ (bad₃ \ bad₂) := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add
      (two_window_ideal_failure_probability cutoff lower₁ lower₂ normal depth hc p)
      (two_window_seed_failure_probability cutoff lower₁ lower₂ normal depth hc p)) h3

/-- Off the active-disagreement event the raw physical and ideal states
agree for every prefix. Once the queue is empty dummy answers cannot
alter either state. -/
theorem replay_physical_eq_ideal (cutoff : ℕ) (s : SearchState d) (F : Site d ⊕ ℕ → Bool)
    (hgood : F ∉ activeDisagrees cutoff s) (n : ℕ) :
    let ask := query cutoff s
    replay cutoff s (Adaptive.physicalHistory ask (fun x => F (.inl x)) n) =
      replay cutoff s (Adaptive.history ask F n) := by
  let ask := query cutoff s
  let real (n : ℕ) := Adaptive.physicalHistory ask (fun x => F (.inl x)) n
  let ideal (n : ℕ) := Adaptive.history ask F n
  let agree (j : ℕ) := Adaptive.answer ask F j = F (.inl (ask (ideal j)))
  have hstep (k : ℕ) (he : replay cutoff s (real k) = replay cutoff s (ideal k))
      (hn : (replay cutoff s (ideal k)).pending = []) :
      replay cutoff s (real (k + 1)) = replay cutoff s (ideal (k + 1)) ∧
      (replay cutoff s (ideal (k + 1))).pending = [] := by
    have hleft : replay cutoff s (real (k + 1)) = replay cutoff s (real k) := by
      change replay cutoff s (real k ++ [F (.inl (ask (real k)))]) = _
      rw [replay_append, replay_eq_of_pending_nil]
      rw [he, hn]
    have hright : replay cutoff s (ideal (k + 1)) = replay cutoff s (ideal k) := by
      change replay cutoff s (ideal k ++ [Adaptive.answer ask F k]) = _
      rw [replay_append, replay_eq_of_pending_nil _ _ _ hn]
    rw [hleft, hright]
    exact ⟨he, hn⟩
  have hstate (k : ℕ) : (∀ j < k, agree j) ∨
      (replay cutoff s (real k) = replay cutoff s (ideal k) ∧
        (replay cutoff s (ideal k)).pending = []) := by
    induction k with
    | zero => exact Or.inl (by simp)
    | succ k ih =>
      rcases ih with ha | ⟨he, hn⟩
      · have he : real k = ideal k := Adaptive.physical_eq_history ask F k ha
        by_cases hn : (replay cutoff s (ideal k)).pending = []
        · exact Or.inr (hstep k (congrArg (replay cutoff s) he) hn)
        · have hnext : agree k := by
            by_contra hh
            exact hgood ⟨k, hn, ha, hh⟩
          left
          intro j hj
          by_cases hej : j = k
          · simpa [hej] using hnext
          · exact ha j (by omega)
      · exact Or.inr (hstep k he hn)
  rcases hstate n with ha | ⟨he, _⟩
  · exact congrArg (replay cutoff s) (Adaptive.physical_eq_history ask F n ha)
  · exact he

end LorentzMirror.Affine.Raw
