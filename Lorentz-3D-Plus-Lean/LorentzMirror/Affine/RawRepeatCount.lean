import LorentzMirror.Affine.RawObservation

open Set

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

theorem seedSafeHistory_append (cutoff : ℕ) (seeds : List (Site d))
    (s : SearchState d) (h j : List Bool) :
    SeedSafeHistory cutoff seeds s (h ++ j) ↔
      SeedSafeHistory cutoff seeds s h ∧ SeedSafeHistory cutoff seeds (replay cutoff s h) j := by
  induction h generalizing s with
  | nil => simp [SeedSafeHistory, replay]
  | cons bit h ih =>
    change (_ ∧ SeedSafeHistory cutoff seeds (recordFlag cutoff s bit) (h ++ j)) ↔
      (_ ∧ SeedSafeHistory cutoff seeds (recordFlag cutoff s bit) h) ∧
        SeedSafeHistory cutoff seeds (replay cutoff (recordFlag cutoff s bit) h) j
    rw [ih, and_assoc]

theorem seedSafeHistory_take (cutoff : ℕ) (seeds : List (Site d)) (s : SearchState d)
    (h : List Bool) (j : ℕ) (hs : SeedSafeHistory cutoff seeds s h) :
    SeedSafeHistory cutoff seeds s (h.take j) := by
  have he : SeedSafeHistory cutoff seeds s (h.take j ++ h.drop j) := by simpa using hs
  exact ((seedSafeHistory_append cutoff seeds s (h.take j) (h.drop j)).mp he).1

theorem firstStage_take_unique (s : List Bool → ℕ) (k : ℕ) (h : List Bool) {a b : ℕ}
    (ha : a ≤ h.length) (hb : b ≤ h.length)
    (h₁ : Adaptive.FirstStage s k (h.take a))
    (h₂ : Adaptive.FirstStage s k (h.take b)) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exfalso
    apply h₂.2 a (by simpa [List.length_take, Nat.min_eq_left hb] using hab)
    simpa [List.take_take, Nat.min_eq_left hab.le] using h₁.1
  · exact hab
  · exfalso
    apply h₁.2 b (by simpa [List.length_take, Nat.min_eq_left ha] using hba)
    simpa [List.take_take, Nat.min_eq_left hba.le] using h₂.1

structure ActiveRepeat (cutoff : ℕ) (s : SearchState d) (seeds : List (Site d))
    (M : ℕ) (h : List Bool) (j : ℕ) where
  stage : Fin M
  base : List Bool
  offset : ℕ
  task : RayTask d
  rest : List (RayTask d)
  old : RayTask d
  prefix_eq : h.take j = base ++ List.replicate offset false
  first : Adaptive.FirstStage (score cutoff s) stage.val base
  pending : (replay cutoff s base).pending = task :: rest
  inTime : task.distance + offset < cutoff
  oldEq : old.site = query cutoff s (h.take j)
  oldTransverse : old.direction.1 ≠ task.direction.1
  oldAnchor : old.anchor ∈ seeds ++ (replay cutoff s h).discoveries

theorem active_repeat_witness (cutoff : ℕ) (lower₁ lower₂ : Site d) (normal tangent : Fin d)
    (ht : tangent ≠ normal) (hd : lower₁ tangent ≠ lower₂ tangent)
    (depth : ℕ) (hc : 1 < cutoff) (h : List Bool) (j : ℕ) :
    let s := initial lower₁ lower₂ normal depth
    let seeds := seedAnchors lower₁ lower₂ normal
    (replay cutoff s h).pending ≠ [] →
    SeedSafeHistory cutoff seeds s h →
    Adaptive.repeated (query cutoff s) (h.take j) →
    Nonempty (ActiveRepeat cutoff s seeds (4 * searchBudget d depth) h j) := by
  let s := initial lower₁ lower₂ normal depth
  let seeds := seedAnchors lower₁ lower₂ normal
  change (replay cutoff s h).pending ≠ [] → _ → Adaptive.repeated (query cutoff s) (h.take j) → _
  intro hl hs hre
  let hj := h.take j
  have haj := active_take cutoff s h j hl
  obtain ⟨l, hl, he⟩ := hre
  obtain ⟨q, hq, hqsite⟩ := earlier_query_archived cutoff s [] hj l hl haj
  obtain ⟨h₀, n, task, rest, heq, hfirst, hp, _, hn⟩ :=
    active_firstStage cutoff lower₁ lower₂ normal depth hc hj haj
  change (replay cutoff s h₀).pending = task :: rest at hp
  have hstate : replay cutoff s hj = {replay cutoff s h₀ with pending := task.advanceBy n :: rest} := by
    rw [heq, replay_append]
    exact replay_blanks cutoff _ task rest hp n hn
  have hpend : (replay cutoff s hj).pending = task.advanceBy n :: rest := by rw [hstate]
  have hq' : q.site = query cutoff s hj := hqsite.trans he
  have hqsite' : q.site = (task.advanceBy n).site := by simpa [query, hpend] using hq'
  have hreg := registered_replay cutoff seeds s [] hj (registered_initial ht hd depth)
    (seedSafeHistory_take cutoff seeds s h j hs)
  have hf := repeated_active_transverse_blank hreg hpend hq hqsite'
  have hanchor : q.anchor ∈ seeds ++ (replay cutoff s h).discoveries := by
    apply List.mem_append.mpr
    apply (hreg.anchors q (List.mem_append_right _ hq)).imp_right
    have hex := replay_append cutoff s hj (h.drop j)
    rw [List.take_append_drop j h] at hex
    rw [hex]
    exact fun ha => discoveries_subset_replay cutoff (replay cutoff s hj) (h.drop j) ha
  exact ⟨⟨⟨score cutoff s h₀, active_score_lt cutoff lower₁ lower₂ normal depth h₀
    (by rw [hp]; simp)⟩, h₀, n, task, rest, q, heq, hfirst, hp, hn, hq', hf.1, hanchor⟩⟩

theorem ActiveRepeat.site_eq {cutoff M : ℕ} {s : SearchState d} {seeds : List (Site d)}
    {h : List Bool} {j : ℕ} (w : ActiveRepeat cutoff s seeds M h j) :
    query cutoff s (h.take j) = (w.task.advanceBy w.offset).site := by
  simp [query, w.prefix_eq, replay_blanks cutoff _ w.task w.rest w.pending w.offset w.inTime]

theorem ActiveRepeat.base_len {cutoff M : ℕ} {s : SearchState d} {seeds : List (Site d)}
    {h : List Bool} {j : ℕ} (w : ActiveRepeat cutoff s seeds M h j) :
    (h.take j).length = w.base.length + w.offset := by
  rw [w.prefix_eq, List.length_append, List.length_replicate]

theorem ActiveRepeat.base_take {cutoff M : ℕ} {s : SearchState d} {seeds : List (Site d)}
    {h : List Bool} {j : ℕ} (w : ActiveRepeat cutoff s seeds M h j) :
    h.take w.base.length = w.base := by
  have hn : w.base.length ≤ j := by
    have hh : (h.take j).length ≤ j := by simp [List.length_take]
    rw [w.base_len] at hh
    omega
  have he := congrArg (List.take w.base.length) w.prefix_eq
  simpa [List.take_take, Nat.min_eq_left hn] using he

/-- A repeated live query can be charged to its search stage and a
transverse axis-anchor label. Equal labels in one stage imply equal
physical sites, hence the same query. -/
theorem ActiveRepeat.index_eq {cutoff M : ℕ} {s : SearchState d} {seeds : List (Site d)}
    {h : List Bool} {a b : ℕ} (ha : a < h.length) (hb : b < h.length)
    (u : ActiveRepeat cutoff s seeds M h a) (v : ActiveRepeat cutoff s seeds M h b)
    (hk : u.stage = v.stage) (hi : u.old.direction.1 = v.old.direction.1)
    (hx : u.old.anchor = v.old.anchor) : a = b := by
  have hlen₁ : u.base.length ≤ a := by have he := u.base_len; simp [List.length_take, Nat.min_eq_left ha.le] at he; omega
  have hlen₂ : v.base.length ≤ b := by have he := v.base_len; simp [List.length_take, Nat.min_eq_left hb.le] at he; omega
  have hfirst₁ := u.first
  have hfirst₂ := v.first
  rw [← u.base_take] at hfirst₁
  rw [← v.base_take, ← hk] at hfirst₂
  have hl := firstStage_take_unique (score cutoff s) u.stage.val h (hlen₁.trans ha.le)
    (hlen₂.trans hb.le) hfirst₁ hfirst₂
  have he : u.base = v.base := by rw [← u.base_take, ← v.base_take, hl]
  have hp := u.pending
  rw [he, v.pending] at hp
  have ht : v.task = u.task := (List.cons.inj hp).1
  have hsu : (u.task.advanceBy u.offset).site ∈ axisLine u.task.direction.1 u.task.anchor :=
    raySite_mem_axisLine _ _ _
  have hsv : (v.task.advanceBy v.offset).site ∈ axisLine u.task.direction.1 u.task.anchor := by
    rw [ht]
    exact raySite_mem_axisLine _ _ _
  have hlu : (u.task.advanceBy u.offset).site ∈ axisLine u.old.direction.1 u.old.anchor := by
    rw [← u.site_eq, ← u.oldEq]
    exact raySite_mem_axisLine _ _ _
  have hlv : (v.task.advanceBy v.offset).site ∈ axisLine u.old.direction.1 u.old.anchor := by
    rw [← v.site_eq, ← v.oldEq, hi, hx]
    exact raySite_mem_axisLine _ _ _
  have hs := transverse_intersection_subsingleton (Ne.symm u.oldTransverse) u.task.anchor u.old.anchor
    ⟨hsu, hlu⟩ ⟨hsv, hlv⟩
  rw [ht] at hs
  have ho := Nat.add_left_cancel (raySite_injective u.task.anchor u.task.direction hs)
  have hla := u.base_len
  have hlb := v.base_len
  simp [List.length_take, Nat.min_eq_left ha.le] at hla
  simp [List.length_take, Nat.min_eq_left hb.le] at hlb
  omega

/-- The bound counts actual repeat indices along the whole active report.
It is independent of the ray cutoff. -/
theorem two_window_repeat_budget (cutoff : ℕ) (lower₁ lower₂ : Site d) (normal tangent : Fin d)
    (ht : tangent ≠ normal) (hd : lower₁ tangent ≠ lower₂ tangent)
    (depth : ℕ) (hc : 1 < cutoff) (h : List Bool) :
    let s := initial lower₁ lower₂ normal depth
    let M := 4 * searchBudget d depth
    let seeds := seedAnchors lower₁ lower₂ normal
    (replay cutoff s h).pending ≠ [] →
    SeedSafeHistory cutoff seeds s h →
    Adaptive.previousRepeats (query cutoff s) h ≤ M * (d * (4 + M)) := by
  classical
  let s := initial lower₁ lower₂ normal depth
  let M := 4 * searchBudget d depth
  let seeds := seedAnchors lower₁ lower₂ normal
  change (replay cutoff s h).pending ≠ [] → _ → Adaptive.previousRepeats (query cutoff s) h ≤ _
  intro hl hs
  let repeats := (Finset.range h.length).filter fun j => Adaptive.repeated (query cutoff s) (h.take j)
  change repeats.card ≤ _
  let target := (Finset.univ : Finset (Fin M)) ×ˢ
    ((Finset.univ : Finset (Fin d)) ×ˢ (seeds ++ (replay cutoff s h).discoveries).toFinset)
  have hex (j : ℕ) (hj : j ∈ repeats) : Nonempty (ActiveRepeat cutoff s seeds M h j) :=
    active_repeat_witness cutoff lower₁ lower₂ normal tangent ht hd depth hc h j hl hs (Finset.mem_filter.mp hj).2
  let witness (j : ℕ) (hj : j ∈ repeats) := Classical.choice (hex j hj)
  let pick (j : ℕ) : Fin M × Fin d × Site d := if hj : j ∈ repeats then
      let w := witness j hj
      (w.stage, w.old.direction.1, w.old.anchor)
    else (⟨0, Nat.mul_pos (by decide) (searchBudget_pos d depth)⟩, tangent, 0)
  have hcard : repeats.card ≤ target.card := by
    apply Finset.card_le_card_of_injOn pick
    · intro j hj
      change j ∈ repeats at hj
      change pick j ∈ target
      simp only [pick, dite_eq_left hj, target, Finset.mem_product, Finset.mem_univ, true_and, List.mem_toFinset]
      exact (witness j hj).oldAnchor
    · intro a ha b hb he
      change a ∈ repeats at ha
      change b ∈ repeats at hb
      simp only [pick, dite_eq_left ha, dite_eq_left hb, Prod.mk.injEq] at he
      exact ActiveRepeat.index_eq (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) (witness a ha) (witness b hb) he.1 he.2.1 he.2.2
  refine hcard.trans ?_
  simp only [target, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  apply Nat.mul_le_mul_left M
  apply Nat.mul_le_mul_left d
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_append, show seeds.length = 4 from rfl]
  exact Nat.add_le_add_left (two_window_discovery_bound cutoff lower₁ lower₂ normal depth h) 4

end LorentzMirror.Affine.Raw
