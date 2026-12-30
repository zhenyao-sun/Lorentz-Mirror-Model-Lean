import LorentzMirror.Affine.RawFailure

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

@[simp] theorem replay_append (cutoff : ℕ) (s : SearchState d) (h j : List Bool) :
    replay cutoff s (h ++ j) = replay cutoff (replay cutoff s h) j :=
  List.foldl_append ..

@[simp] theorem replay_singleton (cutoff : ℕ) (s : SearchState d) (b : Bool) :
    replay cutoff s [b] = recordFlag cutoff s b := rfl

def score (cutoff : ℕ) (s : SearchState d) (h : List Bool) : ℕ :=
  (replay cutoff s h).discoveries.length

theorem recordFlag_discoveries_mono (cutoff : ℕ) (s : SearchState d) (bit : Bool) :
    s.discoveries.length ≤ (recordFlag cutoff s bit).discoveries.length := by
  cases hp : s.pending with
  | nil => simp [recordFlag, hp]
  | cons task rest =>
    cases bit <;> simp only [recordFlag, hp, Bool.false_eq_true, ite_false, ite_true] <;>
      split <;> simp

theorem replay_discoveries_mono (cutoff : ℕ) (s : SearchState d) (h : List Bool) :
    s.discoveries.length ≤ (replay cutoff s h).discoveries.length := by
  induction h generalizing s with
  | nil => exact le_rfl
  | cons bit rest ih =>
    exact (recordFlag_discoveries_mono cutoff s bit).trans (ih _)

theorem score_take_le (cutoff : ℕ) (s : SearchState d) (h : List Bool) (j : ℕ) :
    score cutoff s (h.take j) ≤ score cutoff s h := by
  have he := replay_append cutoff s (h.take j) (h.drop j)
  rw [List.take_append_drop] at he
  unfold score
  rw [he]
  exact replay_discoveries_mono cutoff (replay cutoff s (h.take j)) (h.drop j)

theorem child_distance (task child : RayTask d) (hm : child ∈ task.children) :
    child.distance = 1 := by
  cases h : task.depth with
  | zero => simp [RayTask.children, h] at hm
  | succ n =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by simpa only [RayTask.children, h] using hm)
    rfl

def freshTail (s : SearchState d) : Prop :=
  ∀ task ∈ s.pending.tail, task.distance ≤ 1

theorem recordFlag_freshTail (cutoff : ℕ) (s : SearchState d) (b : Bool) (h : freshTail s) :
    freshTail (recordFlag cutoff s b) := by
  cases hp : s.pending with
  | nil => simpa [recordFlag, hp] using h
  | cons task rest =>
    have hr : ∀ t ∈ rest, t.distance ≤ 1 := by simpa [freshTail, hp] using h
    cases b
    · by_cases hc : task.distance + 1 ≥ cutoff
      · simp [freshTail, recordFlag, hp, hc]
      · simpa [freshTail, recordFlag, hp, hc] using hr
    · by_cases hc : conflicts task s
      · simp [freshTail, recordFlag, hp, hc]
      · have ha : ∀ t ∈ rest ++ task.children, t.distance ≤ 1 := by
          intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact hr t ht
          · exact (child_distance task t ht).le
        intro t ht
        apply ha
        exact List.mem_of_mem_tail (by simpa [recordFlag, hp, hc] using ht)

theorem replay_freshTail (cutoff : ℕ) (s : SearchState d) (h : List Bool)
    (hs : freshTail s) : freshTail (replay cutoff s h) := by
  induction h generalizing s with
  | nil => exact hs
  | cons b rest ih => exact ih _ (recordFlag_freshTail cutoff s b hs)

theorem recordFlag_true_fresh (cutoff : ℕ) (s : SearchState d) (h : freshTail s) :
    ∀ task ∈ (recordFlag cutoff s true).pending, task.distance ≤ 1 := by
  cases hp : s.pending with
  | nil => simp [recordFlag, hp]
  | cons task rest =>
    have hr : ∀ t ∈ rest, t.distance ≤ 1 := by simpa [freshTail, hp] using h
    by_cases hc : conflicts task s
    · simp [recordFlag, hp, hc]
    · intro t ht
      rcases List.mem_append.mp (by simpa [recordFlag, hp, hc] using ht :
          t ∈ rest ++ task.children) with ht | ht
      · exact hr t ht
      · exact (child_distance task t ht).le

theorem nonempty_step (cutoff : ℕ) (s : SearchState d) (b : Bool)
    (h : (recordFlag cutoff s b).pending ≠ []) : s.pending ≠ [] := by
  intro he
  exact h (by simp [recordFlag, he])

theorem live_true_score (cutoff : ℕ) (s : SearchState d)
    (h : (recordFlag cutoff s true).pending ≠ []) :
    (recordFlag cutoff s true).discoveries.length = s.discoveries.length + 1 := by
  cases hp : s.pending with
  | nil => exact (nonempty_step cutoff s true h hp).elim
  | cons task rest =>
    have hc : conflicts task s = false := by
      cases e : conflicts task s
      · rfl
      · exact (h (by simp [recordFlag, hp, e])).elim
    simp [recordFlag, hp, hc]

theorem searchBudget_pos (d n : ℕ) : 0 < searchBudget d n := by
  cases n <;> simp [searchBudget]

theorem active_score_lt (cutoff : ℕ) (lower₁ lower₂ : Site d) (normal : Fin d) (depth : ℕ)
    (h : List Bool) (hl : (replay cutoff (initial lower₁ lower₂ normal depth) h).pending ≠ []) :
    score cutoff (initial lower₁ lower₂ normal depth) h < 4 * searchBudget d depth := by
  let s := initial lower₁ lower₂ normal depth
  have hbudget := replay_budget cutoff s h
  have he : s.discoveries.length + pendingBudget s.pending = 4 * searchBudget d depth := by
    simp only [s, initial, List.length_nil, zero_add, pendingBudget_cons, pendingBudget_nil, add_zero]
    omega
  rw [he] at hbudget
  cases hp : (replay cutoff s h).pending with
  | nil => exact (hl hp).elim
  | cons task rest =>
    rw [hp, pendingBudget_cons] at hbudget
    have := searchBudget_pos d task.depth
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) hbudget

/-- Every active report is a first stage report followed by a string of
blanks on its current ray. At a stage entrance, the distance is zero or one.
The initial cutoff must allow both kinds of distance. -/
theorem active_firstStage (cutoff : ℕ) (lower₁ lower₂ : Site d) (normal : Fin d)
    (depth : ℕ) (hc : 1 < cutoff) (h : List Bool) :
    let s := initial lower₁ lower₂ normal depth
    (replay cutoff s h).pending ≠ [] →
    ∃ h₀ n task rest, h = h₀ ++ List.replicate n false ∧
      Adaptive.FirstStage (score cutoff s) (score cutoff s h₀) h₀ ∧
      (replay cutoff s h₀).pending = task :: rest ∧ task.distance ≤ 1 ∧
      task.distance + n < cutoff := by
  let s := initial lower₁ lower₂ normal depth
  change (replay cutoff s h).pending ≠ [] → _
  have ht : freshTail s := by simp [freshTail, s, initial]
  induction h using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨[], 0, ⟨lower₁, (normal, false), 0, depth⟩, _, rfl, ?_, rfl, by simp, by simpa using (Nat.zero_lt_of_lt hc)⟩
    simp [Adaptive.FirstStage]
  | append_singleton h b ih =>
    intro hl
    rw [replay_append, replay_singleton] at hl
    cases b
    · obtain ⟨h₀, n, task, rest, he, hs, hp, hd, hn⟩ :=
        ih (nonempty_step cutoff _ false hl)
      have hj : replay cutoff s h =
          {replay cutoff s h₀ with pending := task.advanceBy n :: rest} := by
        rw [he, replay_append]
        exact replay_blanks cutoff _ task rest hp n hn
      have hbound : task.distance + (n + 1) < cutoff := by
        by_contra! hbad
        apply hl
        have hb : cutoff ≤ task.distance + n + 1 := by omega
        simp [hj, recordFlag, RayTask.advanceBy, hb]
      exact ⟨h₀, n + 1, task, rest, by rw [he, List.replicate_succ', List.append_assoc],
        hs, hp, hd, hbound⟩
    · let j := h ++ [true]
      have hj : replay cutoff s j = recordFlag cutoff (replay cutoff s h) true := by simp [j]
      have hg : score cutoff s j = score cutoff s h + 1 := by
        unfold score
        rw [hj, live_true_score cutoff _ hl]
      have hs : Adaptive.FirstStage (score cutoff s) (score cutoff s j) j := by
        refine ⟨rfl, fun k hk => ?_⟩
        have hk' : k ≤ h.length := by simp [j] at hk; omega
        have hh : j.take k = h.take k := by simp [j, List.take_append_of_le_length hk']
        rw [hh, hg]
        have hle := score_take_le cutoff s h k
        omega
      cases hp : (replay cutoff s j).pending with
      | nil => exact (hl (hj ▸ hp)).elim
      | cons task rest =>
        have hd : task.distance ≤ 1 := by
          apply recordFlag_true_fresh cutoff _ (replay_freshTail cutoff s h ht)
          rw [← hj, hp]
          exact List.mem_cons_self
        exact ⟨j, 0, task, rest, by simp [j], hs, hp, hd, by omega⟩

theorem report_prefix {S : Type*} [DecidableEq S] (ask : Adaptive.Query S)
    (h j : List Bool) : Adaptive.report ask (h ++ j) ⊆ Adaptive.report ask h := by
  intro F hf
  have hj : Adaptive.history ask F (h ++ j).length = h ++ j := hf
  have ht := Adaptive.history_take ask F (j := h.length) (n := (h ++ j).length)
    (by simp)
  rw [hj] at ht
  exact (by simpa using ht.symm : Adaptive.history ask F h.length = h)

def collisionReports (cutoff : ℕ) (s : SearchState d) (M : ℕ) :
    Set (Site d ⊕ ℕ → Bool) :=
  ⋃ k : Fin M, ⋃ h : {h // Adaptive.FirstStage (score cutoff s) k.val h},
    ⋃ n ∈ conflictOffsets cutoff (replay cutoff s h.val),
    Adaptive.report (query cutoff s) (h.val ++ List.replicate n false ++ [true])

def timeoutReports (cutoff : ℕ) (s : SearchState d) (M : ℕ) :
    Set (Site d ⊕ ℕ → Bool) :=
  ⋃ k : Fin M, ⋃ h : {h // Adaptive.FirstStage (score cutoff s) k.val h},
    Adaptive.report (query cutoff s) (h.val ++ List.replicate (cutoff - 1) false)

theorem report_failure_cases (cutoff : ℕ) (lower₁ lower₂ : Site d) (normal : Fin d)
    (depth : ℕ) (hc : 1 < cutoff) (h : List Bool) :
    let s := initial lower₁ lower₂ normal depth
    let M := 4 * searchBudget d depth
    (replay cutoff s h).failed = true →
    Adaptive.report (query cutoff s) h ⊆ collisionReports cutoff s M ∪ timeoutReports cutoff s M := by
  let s := initial lower₁ lower₂ normal depth
  let M := 4 * searchBudget d depth
  change (replay cutoff s h).failed = true →
    Adaptive.report (query cutoff s) h ⊆ collisionReports cutoff s M ∪ timeoutReports cutoff s M
  induction h using List.reverseRecOn with
  | nil => simp [replay, s, initial]
  | append_singleton h b ih =>
    intro hfailed F hF
    have hprefix := report_prefix (query cutoff s) h [b] hF
    by_cases hf : (replay cutoff s h).failed = true
    · exact ih hf hprefix
    rw [replay_append, replay_singleton] at hfailed
    have hl : (replay cutoff s h).pending ≠ [] := by
      intro hnil
      exact hf (by simpa [recordFlag, hnil] using hfailed)
    obtain ⟨h₀, n, task, rest, he, hs, hp, hd, hn⟩ :=
      active_firstStage cutoff lower₁ lower₂ normal depth hc h hl
    have hj : replay cutoff s h =
        {replay cutoff s h₀ with pending := task.advanceBy n :: rest} := by
      rw [he, replay_append]
      exact replay_blanks cutoff _ task rest hp n hn
    let k : Fin M := ⟨score cutoff s h₀, active_score_lt cutoff lower₁ lower₂ normal depth h₀
      (by rw [hp]; simp)⟩
    have hfailed₀ : (replay cutoff s h₀).failed = false := by
      rw [hj] at hf
      exact Bool.eq_false_iff.mpr hf
    cases b
    · have hb : cutoff ≤ task.distance + n + 1 := by
        by_contra! hh
        simp [hj, recordFlag, RayTask.advanceBy, Nat.not_le_of_gt hh, hfailed₀] at hfailed
      have hlen : cutoff - 1 ≤ n + 1 := by omega
      right
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨h₀, hs⟩, ?_⟩⟩
      have hFF : F ∈ Adaptive.report (query cutoff s)
          ((h₀ ++ List.replicate (cutoff - 1) false) ++
            List.replicate (n + 1 - (cutoff - 1)) false) := by
        rw [List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hlen]
        simpa only [he, List.replicate_succ', List.append_assoc] using hF
      exact report_prefix (query cutoff s) _ _ hFF
    · have hconf : conflicts (task.advanceBy n) (replay cutoff s h₀) = true := by
        by_contra! hh
        have hfalse : conflicts (task.advanceBy n) (replay cutoff s h₀) = false :=
          Bool.eq_false_iff.mpr hh
        have heq : conflicts (task.advanceBy n)
            {replay cutoff s h₀ with pending := task.advanceBy n :: rest, failed := false} = false := hfalse
        simp [hj, recordFlag, heq, hfailed₀] at hfailed
      have hmem : n ∈ conflictOffsets cutoff (replay cutoff s h₀) := by
        change (replay cutoff s h₀).pending = task :: rest at hp
        simp only [conflictOffsets, hp, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hconf⟩
      left
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨h₀, hs⟩, ?_⟩⟩
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hmem, by simpa only [he] using hF⟩⟩

/-- Every ideal run which actually fails, at any finite time, hits either a
forbidden-coordinate report or the geometric timeout on a started ray. The
bound counts at most M started rays and charges at most M old coordinates
at any one of them. -/
theorem two_window_ideal_failure_probability (cutoff : ℕ) (lower₁ lower₂ : Site d)
    (normal : Fin d) (depth : ℕ) (hc : 1 < cutoff) (p : I) :
    let s := initial lower₁ lower₂ normal depth
    let M := 4 * searchBudget d depth
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
    μ {F | ∃ n, (replay cutoff s (Adaptive.history (query cutoff s) F n)).failed = true} ≤
      (M : ℝ≥0∞)^2 * ENNReal.ofReal (p : ℝ) +
        (M : ℝ≥0∞) * (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ (cutoff - 1) := by
  dsimp only
  let s := initial lower₁ lower₂ normal depth
  let M := 4 * searchBudget d depth
  let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
  have hsub : {F | ∃ n, (replay cutoff s (Adaptive.history (query cutoff s) F n)).failed = true} ⊆
      collisionReports cutoff s M ∪ timeoutReports cutoff s M := by
    rintro F ⟨n, hn⟩
    apply report_failure_cases cutoff lower₁ lower₂ normal depth hc _ hn
    change Adaptive.history (query cutoff s) F
      (Adaptive.history (query cutoff s) F n).length = _
    rw [Adaptive.length_history]
  have htime : μ (timeoutReports cutoff s M) ≤
      (M : ℝ≥0∞) * (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ (cutoff - 1) := by
    unfold timeoutReports
    calc
      _ ≤ ∑ k : Fin M, μ (⋃ h : {h // Adaptive.FirstStage (score cutoff s) k.val h},
          Adaptive.report (query cutoff s) (h.val ++ List.replicate (cutoff - 1) false)) :=
        measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin M, (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ (cutoff - 1) :=
        Finset.sum_le_sum fun k _ => Adaptive.stage_timeout_le _ _ k.val (cutoff - 1) p
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ μ (collisionReports cutoff s M ∪ timeoutReports cutoff s M) := measure_mono hsub
    _ ≤ μ (collisionReports cutoff s M) + μ (timeoutReports cutoff s M) := measure_union_le _ _
    _ ≤ _ := add_le_add (two_window_conflict_report_probability cutoff lower₁ lower₂ normal depth p) htime

end LorentzMirror.Affine.Raw
