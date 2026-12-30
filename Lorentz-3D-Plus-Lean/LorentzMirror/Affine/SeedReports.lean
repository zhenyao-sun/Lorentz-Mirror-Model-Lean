import LorentzMirror.Affine.RegisteredRays

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

def seedOffsets (cutoff : ℕ) (seeds : List (Site d)) (s : SearchState d) : Finset ℕ :=
  conflictOffsets cutoff {s with discoveries := seeds}

def seedReports (cutoff : ℕ) (s : SearchState d) (seeds : List (Site d)) (M : ℕ) :
    Set (Site d ⊕ ℕ → Bool) :=
  ⋃ k : Fin M, ⋃ h : {h // Adaptive.FirstStage (score cutoff s) k.val h},
    ⋃ n ∈ seedOffsets cutoff seeds (replay cutoff s h.val),
    Adaptive.report (query cutoff s) (h.val ++ List.replicate n false ++ [true])

/-- The initial anchors cost at most four forbidden moving coordinates
per started stage. This is a separate charge from collisions among
actual discovered marks. -/
theorem seedReports_probability (cutoff : ℕ) (s : SearchState d) (seeds : List (Site d))
    (M : ℕ) (p : I) :
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
    μ (seedReports cutoff s seeds M) ≤
      (M : ℝ≥0∞) * ((seeds.length : ℝ≥0∞) * ENNReal.ofReal (p : ℝ)) := by
  let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
  let ev (k : Fin M) :=
    ⋃ h : {h // Adaptive.FirstStage (score cutoff s) k.val h},
      ⋃ n ∈ seedOffsets cutoff seeds (replay cutoff s h.val),
      Adaptive.report (query cutoff s) (h.val ++ List.replicate n false ++ [true])
  change μ (⋃ k, ev k) ≤ _
  calc
    _ ≤ ∑ k, μ (ev k) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin M, (seeds.length : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) :=
      Finset.sum_le_sum fun k _ => Adaptive.stage_forbidden_hit_le _ _ k.val seeds.length
        (fun h => seedOffsets cutoff seeds (replay cutoff s h))
        (fun h => conflictOffsets_card cutoff {replay cutoff s h with discoveries := seeds}) p
    _ = _ := by simp [nsmul_eq_mul]

theorem active_unsafe_report (cutoff : ℕ) (lower₁ lower₂ : Site d) (normal : Fin d)
    (depth : ℕ) (hc : 1 < cutoff) (seeds : List (Site d)) (h : List Bool) :
    let s := initial lower₁ lower₂ normal depth
    ¬SeedSafe seeds (replay cutoff s h) →
    Adaptive.report (query cutoff s) (h ++ [true]) ⊆
      seedReports cutoff s seeds (4 * searchBudget d depth) := by
  classical
  let s := initial lower₁ lower₂ normal depth
  change ¬SeedSafe seeds (replay cutoff s h) → _
  intro hu F hF
  have hl : (replay cutoff s h).pending ≠ [] := by
    intro he
    apply hu
    simp [SeedSafe, he]
  obtain ⟨h₀, n, task, rest, he, hs, hp, _, hn⟩ :=
    active_firstStage cutoff lower₁ lower₂ normal depth hc h hl
  have hj : replay cutoff s h =
      {replay cutoff s h₀ with pending := task.advanceBy n :: rest} := by
    rw [he, replay_append]
    exact replay_blanks cutoff _ task rest hp n hn
  unfold SeedSafe at hu
  push Not at hu
  obtain ⟨t, r, ht, x, hx, heq⟩ := hu
  rw [hj] at ht
  have ht' : task.advanceBy n = t := (List.cons.inj ht).1
  subst t
  have hmem : n ∈ seedOffsets cutoff seeds (replay cutoff s h₀) := by
    change (replay cutoff s h₀).pending = task :: rest at hp
    unfold seedOffsets conflictOffsets
    simp only [hp, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, List.any_eq_true.mpr ⟨x, hx, by simpa using heq.symm⟩⟩
  let k : Fin (4 * searchBudget d depth) :=
    ⟨score cutoff s h₀, active_score_lt cutoff lower₁ lower₂ normal depth h₀ (by rw [hp]; simp)⟩
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨h₀, hs⟩, Set.mem_iUnion.mpr
    ⟨n, Set.mem_iUnion.mpr ⟨hmem, by simpa only [he] using hF⟩⟩⟩⟩

/-- Probability of a marked answer violating the extra initial anchor
checks anywhere along the ideal exploration. -/
theorem two_window_seed_failure_probability (cutoff : ℕ) (lower₁ lower₂ : Site d)
    (normal : Fin d) (depth : ℕ) (hc : 1 < cutoff) (p : I) :
    let s := initial lower₁ lower₂ normal depth
    let ask := query cutoff s
    let seeds := seedAnchors lower₁ lower₂ normal
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
    μ {F | ∃ n, Adaptive.answer ask F n = true ∧
        ¬SeedSafe seeds (replay cutoff s (Adaptive.history ask F n))} ≤
      ((4 * searchBudget d depth : ℕ) : ℝ≥0∞) * (4 * ENNReal.ofReal (p : ℝ)) := by
  dsimp only
  let s := initial lower₁ lower₂ normal depth
  let ask := query cutoff s
  let seeds := seedAnchors lower₁ lower₂ normal
  have hseeds : seeds.length = 4 := rfl
  calc
    _ ≤ _ := measure_mono (t := seedReports cutoff s seeds (4 * searchBudget d depth)) (by
      rintro F ⟨n, ha, hn⟩
      apply active_unsafe_report cutoff lower₁ lower₂ normal depth hc _ _ hn
      change Adaptive.history ask F (Adaptive.history ask F n ++ [true]).length =
        Adaptive.history ask F n ++ [true]
      simp only [List.length_append, List.length_singleton, Adaptive.length_history]
      rw [Adaptive.history]
      exact congrArg (fun b => Adaptive.history ask F n ++ [b]) ha)
    _ ≤ _ := by simpa only [hseeds, Nat.cast_ofNat] using
      seedReports_probability cutoff s seeds (4 * searchBudget d depth) p

end LorentzMirror.Affine.Raw
