import LorentzMirror.Affine.RawObservation

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- A stage starts either at an untouched midpoint half-search or one
step out from an accepted parent mark. Full depth occurs only at a
midpoint. -/
def Birth (initialTasks : List (RayTask d)) (K : ℕ) (marks : List (Site d))
    (t : RayTask d) : Prop :=
  (t ∈ initialTasks ∧ t.depth = K) ∨
    (t.anchor ∈ marks ∧ t.distance = 1 ∧ t.depth < K)

theorem Birth.depth_le {initialTasks : List (RayTask d)} {K : ℕ} {marks : List (Site d)}
    {t : RayTask d} (h : Birth initialTasks K marks t) : t.depth ≤ K := by
  obtain ⟨_, h⟩ | ⟨_, _, h⟩ := h
  · exact h.le
  · exact h.le

theorem Birth.mono {initialTasks : List (RayTask d)} {K : ℕ} {marks more : List (Site d)}
    {t : RayTask d} (h : Birth initialTasks K marks t) (hm : marks ⊆ more) :
    Birth initialTasks K more t := by
  rcases h with h | ⟨ha, hd, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨hm ha, hd, hk⟩

theorem child_birth {initialTasks : List (RayTask d)} {K : ℕ} {marks : List (Site d)}
    {t q : RayTask d} (hd : t.depth ≤ K) (hq : q ∈ t.children) :
    Birth initialTasks K (marks ++ [t.site]) q := by
  cases h : t.depth with
  | zero => simp [RayTask.children, h] at hq
  | succ n =>
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp (by simpa only [RayTask.children, h] using hq)
    exact Or.inr ⟨List.mem_append_right _ List.mem_cons_self, rfl, by change n < K; omega⟩

/-- The queue's dormant searches have not been advanced. Only its head
can have consumed blanks. -/
def BirthQueue (initialTasks : List (RayTask d)) (K : ℕ) (s : SearchState d) : Prop :=
  (∀ t ∈ s.pending, t.depth ≤ K) ∧
    ∀ t ∈ s.pending.tail, Birth initialTasks K s.discoveries t

theorem record_true_births {initialTasks : List (RayTask d)} (K cutoff : ℕ)
    (s : SearchState d) (h : BirthQueue initialTasks K s) :
    ∀ t ∈ (recordFlag cutoff s true).pending,
      Birth initialTasks K (recordFlag cutoff s true).discoveries t := by
  cases hp : s.pending with
  | nil => simp [recordFlag, hp]
  | cons t ts =>
    by_cases hc : conflicts t s
    · simp [recordFlag, hp, hc]
    · intro q hq
      simp only [recordFlag, hp, ite_true, ite_eq_right hc] at hq ⊢
      rcases List.mem_append.mp hq with hq | hq
      · have hh := h.2 q (by simpa [hp] using hq)
        exact hh.mono (fun _ h => List.mem_append_left _ h)
      · exact child_birth (h.1 t (by rw [hp]; exact List.mem_cons_self)) hq

theorem record_birthQueue {initialTasks : List (RayTask d)} (K cutoff : ℕ)
    (s : SearchState d) (b : Bool) (h : BirthQueue initialTasks K s) :
    BirthQueue initialTasks K (recordFlag cutoff s b) := by
  cases b
  · cases hp : s.pending with
    | nil => simpa [recordFlag, hp] using h
    | cons t ts =>
      by_cases hc : t.distance + 1 ≥ cutoff
      · simp [BirthQueue, recordFlag, hp, hc]
      · have hh := h.1 t (by rw [hp]; exact List.mem_cons_self)
        have ht : ∀ q ∈ ts, q.depth ≤ K :=
          fun q hq => h.1 q (by rw [hp]; exact List.mem_cons_of_mem _ hq)
        refine ⟨?_, ?_⟩
        · simp only [recordFlag, hp, Bool.false_eq_true, ite_false, ite_eq_right hc]
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hh
          · exact ht _ hq
        · simpa [recordFlag, hp, hc] using (show ∀ q ∈ ts, Birth initialTasks K s.discoveries q
            from fun q hq => h.2 q (by simpa [hp] using hq))
  · have hh := record_true_births K cutoff s h
    exact ⟨fun q hq => (hh q hq).depth_le, fun q hq => hh q (List.mem_of_mem_tail hq)⟩

theorem replay_birthQueue {initialTasks : List (RayTask d)} (K cutoff : ℕ)
    (s : SearchState d) (h : List Bool) (hs : BirthQueue initialTasks K s) :
    BirthQueue initialTasks K (replay cutoff s h) := by
  induction h generalizing s with
  | nil => exact hs
  | cons b rest ih => exact ih _ (record_birthQueue K cutoff s b hs)

theorem initial_task_data (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) {t : RayTask d}
    (h : t ∈ (initial lo₁ lo₂ normal K).pending) :
    t.depth = K ∧ t.distance = 0 := by
  simp [initial] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Recover the actual scan start and blank prefix from any valid
initial queue. The initial offsets can be zero (midpoint) or one
(marked root); all child scans start at distance one. -/
theorem active_scan_birth_of_initial (cutoff K : ℕ) (hc : 1 < cutoff) (s : SearchState d)
    (hinitial : ∀ t ∈ s.pending, t.depth = K ∧ t.distance < cutoff) (h : List Bool) :
    (replay cutoff s h).pending ≠ [] →
    ∃ base n task rest, h = base ++ List.replicate n false ∧
      (replay cutoff s base).pending = task :: rest ∧
      Birth s.pending K (replay cutoff s base).discoveries task ∧ task.distance + n < cutoff := by
  have hinit : BirthQueue s.pending K s :=
    ⟨fun t ht => (hinitial t ht).1.le, fun t ht =>
      Or.inl ⟨List.mem_of_mem_tail ht,(hinitial t (List.mem_of_mem_tail ht)).1⟩⟩
  induction h using List.reverseRecOn with
  | nil =>
    intro hne
    cases hp : s.pending with
    | nil => exact (hne hp).elim
    | cons t rest =>
      have ht : t ∈ s.pending := by rw [hp]; exact List.mem_cons_self
      exact ⟨[],0,t,rest,rfl,hp,Or.inl ⟨List.mem_cons_self,(hinitial t ht).1⟩,(hinitial t ht).2⟩
  | append_singleton h b ih =>
    intro hl
    rw [replay_append, replay_singleton] at hl
    cases b
    · obtain ⟨base, n, t, rest, he, hp, hb, hn⟩ := ih (nonempty_step cutoff _ false hl)
      have hj : replay cutoff s h = {replay cutoff s base with pending := t.advanceBy n :: rest} := by
        rw [he, replay_append]
        exact replay_blanks cutoff _ t rest hp n hn
      have hbound : t.distance + (n + 1) < cutoff := by
        by_contra! hbad
        apply hl
        have hh : cutoff ≤ t.distance + n + 1 := by omega
        simp [hj, recordFlag, RayTask.advanceBy, hh]
      exact ⟨base, n + 1, t, rest, by rw [he, List.replicate_succ', List.append_assoc], hp, hb, hbound⟩
    · let base := h ++ [true]
      have hr : replay cutoff s base = recordFlag cutoff (replay cutoff s h) true := by simp [base]
      cases hp : (replay cutoff s base).pending with
      | nil => exact (hl (hr ▸ hp)).elim
      | cons t rest =>
        have hb : Birth s.pending K (replay cutoff s base).discoveries t := by
          rw [hr]
          exact record_true_births K cutoff _ (replay_birthQueue K cutoff s h hinit) t
            (by rw [← hr, hp]; exact List.mem_cons_self)
        have hd : t.distance < cutoff := by
          rcases hb with ⟨h, _⟩ | ⟨_, hh, _⟩
          · exact (hinitial t h).2
          · omega
        exact ⟨base, 0, t, rest, by simp [base], hp, hb, by simpa using hd⟩

/-- In the midpoint exploration, only the four original searches
use the full depth and the zero offset. -/
theorem active_scan_birth (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (hc : 1 < cutoff) (h : List Bool) :
    let s := initial lo₁ lo₂ normal K
    (replay cutoff s h).pending ≠ [] →
    ∃ base n task rest, h = base ++ List.replicate n false ∧
      (replay cutoff s base).pending = task :: rest ∧
      Birth s.pending K (replay cutoff s base).discoveries task ∧ task.distance + n < cutoff := by
  apply active_scan_birth_of_initial cutoff K hc
  intro t ht
  have ⟨hk, hd⟩ := initial_task_data lo₁ lo₂ normal K ht
  exact ⟨hk, hd ▸ (by omega)⟩

end LorentzMirror.Affine.Raw
