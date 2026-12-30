import LorentzMirror.Affine.SeedReports

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

theorem replay_eq_of_pending_nil (cutoff : ℕ) (s : SearchState d) (h : List Bool)
    (hs : s.pending = []) : replay cutoff s h = s := by
  induction h with
  | nil => rfl
  | cons b rest ih =>
    change replay cutoff (recordFlag cutoff s b) rest = s
    simpa [recordFlag, hs] using ih

theorem active_take (cutoff : ℕ) (s : SearchState d) (h : List Bool) (j : ℕ)
    (hl : (replay cutoff s h).pending ≠ []) :
    (replay cutoff s (h.take j)).pending ≠ [] := by
  intro hj
  have he := replay_append cutoff s (h.take j) (h.drop j)
  rw [List.take_append_drop, replay_eq_of_pending_nil _ _ _ hj] at he
  exact hl (he ▸ hj)

@[simp] theorem replayArchive_append (cutoff : ℕ) (s : SearchState d) (past : List (RayTask d))
    (h j : List Bool) :
    replayArchive cutoff s past (h ++ j) =
      replayArchive cutoff (replay cutoff s h) (replayArchive cutoff s past h) j := by
  induction h generalizing s past with
  | nil => rfl
  | cons b h ih => exact ih _ _

theorem archive_subset_replay (cutoff : ℕ) (s : SearchState d) (past : List (RayTask d))
    (h : List Bool) : past ⊆ replayArchive cutoff s past h := by
  induction h generalizing s past with
  | nil => exact List.Subset.refl _
  | cons b rest ih =>
    apply List.Subset.trans (l₂ := archiveStep s past) _ (ih _ _)
    cases hp : s.pending
    · simp [archiveStep, hp]
    · intro r hr
      simp [archiveStep, hp, hr]

theorem discoveries_subset_replay (cutoff : ℕ) (s : SearchState d) (h : List Bool) :
    s.discoveries ⊆ (replay cutoff s h).discoveries := by
  induction h generalizing s with
  | nil => exact List.Subset.refl _
  | cons b rest ih =>
    apply List.Subset.trans (l₂ := (recordFlag cutoff s b).discoveries) _ (ih _)
    cases hp : s.pending with
    | nil => simp [recordFlag, hp]
    | cons t l =>
      cases b
      · by_cases hc : t.distance + 1 ≥ cutoff <;> simp [recordFlag, hp, hc]
      · by_cases hc : conflicts t s
        · simp [recordFlag, hp, hc]
        · intro x hx
          simp [recordFlag, hp, hc, hx]

/-- An active report never contains an ignored answer. Its earlier query
at any index is recorded with the actual head task and physical site. -/
theorem earlier_query_archived (cutoff : ℕ) (s : SearchState d) (past : List (RayTask d))
    (h : List Bool) (j : ℕ) (hj : j < h.length)
    (hl : (replay cutoff s h).pending ≠ []) :
    ∃ q ∈ replayArchive cutoff s past h, q.site = query cutoff s (h.take j) := by
  have hp := active_take cutoff s h j hl
  cases hq : (replay cutoff s (h.take j)).pending with
  | nil => exact (hp hq).elim
  | cons q rs =>
    refine ⟨q, ?_, by simp [query, hq]⟩
    have he : h = h.take j ++ h[j] :: h.drop (j + 1) := by
      conv_lhs => rw [← List.take_append_drop j h, List.drop_eq_getElem_cons hj]
    rw [← show replayArchive cutoff s past (h.take j ++ h[j] :: h.drop (j + 1)) =
        replayArchive cutoff s past h from congrArg (replayArchive cutoff s past) he.symm,
      replayArchive_append, replayArchive, archiveStep, hq]
    exact archive_subset_replay _ _ _ _ List.mem_cons_self

/-- Every earlier true answer of an active report contributed its real
query site to the discovery list. -/
theorem earlier_true_discovered (cutoff : ℕ) (s : SearchState d)
    (h : List Bool) (j : ℕ) (hj : j < h.length)
    (hl : (replay cutoff s h).pending ≠ []) (ht : h[j] = true) :
    query cutoff s (h.take j) ∈ (replay cutoff s h).discoveries := by
  have hp := active_take cutoff s h j hl
  have he : h = h.take j ++ true :: h.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j h, List.drop_eq_getElem_cons hj, ht]
  have hreplay : replay cutoff s h =
      replay cutoff (recordFlag cutoff (replay cutoff s (h.take j)) true) (h.drop (j + 1)) := by
    exact (congrArg (replay cutoff s) he).trans (replay_append cutoff s _ _)
  have hnon : (recordFlag cutoff (replay cutoff s (h.take j)) true).pending ≠ [] := by
    intro hnil
    exact hl (by rw [hreplay, replay_eq_of_pending_nil _ _ _ hnil, hnil])
  cases hq : (replay cutoff s (h.take j)).pending with
  | nil => exact (hp hq).elim
  | cons q rest =>
    have hc : ¬ conflicts q (replay cutoff s (h.take j)) := by
      intro hconf
      exact hnon (by simp [recordFlag, hq, hconf])
    rw [hreplay]
    apply discoveries_subset_replay
    simp [query, recordFlag, hq, hc]

/-- At the first incompatible fictitious draw, if the raw report is
still active and seed safe, the actual site flag is blank. This uses
the earlier physical agreement and the invariant for the actual replay. -/
theorem active_repeat_physical_blank (cutoff : ℕ) (lower₁ lower₂ : Site d)
    (normal tangent : Fin d) (hd : lower₁ tangent ≠ lower₂ tangent) (ht : tangent ≠ normal)
    (depth : ℕ) (F : Site d ⊕ ℕ → Bool) (n : ℕ) :
    let s := initial lower₁ lower₂ normal depth
    let ask := query cutoff s
    let h := Adaptive.history ask F n
    (replay cutoff s h).pending ≠ [] →
    SeedSafeHistory cutoff (seedAnchors lower₁ lower₂ normal) s h →
    (∀ j < n, Adaptive.answer ask F j = F (.inl (ask (Adaptive.history ask F j)))) →
    Adaptive.repeated ask h → F (.inl (ask h)) = false := by
  let s := initial lower₁ lower₂ normal depth
  let ask := query cutoff s
  let h := Adaptive.history ask F n
  change (replay cutoff s h).pending ≠ [] → _ → _ → Adaptive.repeated ask h → _
  intro hl hs hagree hr
  obtain ⟨j, hj, hq⟩ := hr
  have hj' : j < n := by simpa [h] using hj
  have htake : h.take j = Adaptive.history ask F j := Adaptive.history_take ask F hj'.le
  have hx : Adaptive.answer ask F j = F (.inl (ask h)) := by
    rw [hagree j hj']
    change F (.inl (ask (Adaptive.history ask F j))) = F (.inl (ask h))
    rw [← htake, hq]
  by_contra! hbad
  have hf : F (.inl (ask h)) = true := by simpa using hbad
  have hb : h[j] = true := by
    change (Adaptive.history ask F n)[j] = true
    exact (Adaptive.history_get ask F hj').trans (hx.trans hf)
  have hm := earlier_true_discovered cutoff s h j hj hl hb
  obtain ⟨q, hqmem, hqs⟩ := earlier_query_archived cutoff s [] h j hj hl
  have hg := registered_replay cutoff _ s [] h (registered_initial ht hd depth) hs
  cases hp : (replay cutoff s h).pending with
  | nil => exact hl hp
  | cons task rest =>
    have hqtask : q.site = task.site := by
      rw [hqs, show query cutoff s (h.take j) = query cutoff s h from hq]
      simp [query, hp]
    exact (repeated_active_transverse_blank hg hp hqmem hqtask).2 (hqs.symm ▸ hm)

end LorentzMirror.Affine.Raw
