module

public import Lorentz.UniqueRay.Fiber
public import Lorentz.UniqueRay.Retention

@[expose] public section

namespace Lorentz.UniqueRay

/-- A chronological stack only tests equality of keys among visits in its
input. The two key maps may change labels while preserving those tests. -/
private theorem eraseFrom_congr_within {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (key₁ : α → β) (key₂ : α → γ) (domain : List α) (stack arrivals : List α)
    (hstack : ∀ a ∈ stack, a ∈ domain) (harrivals : ∀ a ∈ arrivals, a ∈ domain)
    (hkey : ∀ a ∈ domain, ∀ b ∈ domain, key₁ a = key₁ b ↔ key₂ a = key₂ b) :
    Surgery.eraseFrom key₁ stack arrivals = Surgery.eraseFrom key₂ stack arrivals := by
  induction arrivals generalizing stack with
  | nil => rfl
  | cons a rest ih =>
    have ha := harrivals a (by simp)
    have hdrop : stack.dropWhile (fun b ↦ decide (key₁ b ≠ key₁ a)) =
        stack.dropWhile (fun b ↦ decide (key₂ b ≠ key₂ a)) := by
      induction stack with
      | nil => rfl
      | cons b tail ih =>
        have heq := hkey b (hstack b (by simp)) a ha
        have hb : decide (key₁ b ≠ key₁ a) = decide (key₂ b ≠ key₂ a) := by
          by_cases h : key₁ b = key₁ a
          · simp [h, heq.mp h]
          · simp [h, heq.not.mp h]
        simp only [List.dropWhile_cons, hb]
        split
        · exact ih (fun c hc ↦ hstack c (List.mem_cons_of_mem _ hc))
        · rfl
    have hmem : key₁ a ∈ stack.map key₁ ↔ key₂ a ∈ stack.map key₂ := by
      simp only [List.mem_map]
      exact exists_congr fun b ↦ and_congr_right fun hb ↦ hkey b (hstack b hb) a ha
    have hstep : Surgery.eraseStep key₁ stack a = Surgery.eraseStep key₂ stack a := by
      unfold Surgery.eraseStep
      by_cases hm : key₁ a ∈ stack.map key₁
      · rw [ite_eq_left hm, ite_eq_left (hmem.mp hm), hdrop]
      · rw [ite_eq_right hm, ite_eq_right (hmem.not.mp hm)]
    simp only [Surgery.eraseFrom_cons, ← hstep]
    apply ih
    · intro b hb
      rcases List.mem_cons.mp ((Surgery.eraseStep_sublist key₁ stack a).subset hb) with rfl | hb'
      · exact ha
      · exact hstack b hb'
    · exact fun b hb ↦ harrivals b (List.mem_cons_of_mem _ hb)

/-- Flags at sites seen only once during this half do not affect its
erasure. Unique visit indices guarantee that their substitute keys
cannot coincide with any other visit's index. -/
theorem sparseErase_congr_on_repeated (flags flags' : Finset Vertex) (visits : List Visit)
    (hindices : ∀ a ∈ visits, ∀ b ∈ visits, a.1 = b.1 → a = b)
    (hflag : ∀ a ∈ visits, ∀ b ∈ visits, a ≠ b → a.2 = b.2 →
      (a.2 ∈ flags ↔ a.2 ∈ flags')) :
    sparseErase flags visits = sparseErase flags' visits := by
  unfold sparseErase Surgery.erase
  congr 1
  refine eraseFrom_congr_within _ _ visits [] visits (by simp) (fun _ h ↦ h) ?_
  intro a ha b hb
  by_cases hab : a = b
  · simp [hab]
  · have hne : a.1 ≠ b.1 := fun h ↦ hab (hindices a ha b hb h)
    rw [flagKey_eq_iff_of_index_ne hne, flagKey_eq_iff_of_index_ne hne]
    exact and_congr_left (hflag a ha b hb hab)

/-- A surviving marked visit certifies that every earlier visit retained
at the mark and seen again in the future was unflagged. -/
theorem unflagged_of_surviving_cut (flags : Finset Vertex) (past future : List Visit)
    (mark : Visit) (hmark : mark ∉ future)
    (hsurvives : mark ∈ sparseErase flags (past ++ future)) :
    ∀ older, Surgery.eraseFrom (flagKey flags) [] past = mark :: older →
      ∀ a ∈ older, ∀ b ∈ future, a.2 = b.2 → a.2 ∉ flags := by
  intro older holder a ha b hb hab hflag
  have hnodup := Surgery.eraseFrom_nodup (flagKey flags) [] past (by simp)
  rw [holder] at hnodup
  have hsurv : mark ∈ Surgery.eraseFrom (flagKey flags) ([] ++ mark :: older) future := by
    simpa only [sparseErase, Surgery.erase, List.mem_reverse, Surgery.eraseFrom_append,
      holder, List.nil_append] using hsurvives
  exact sparseEraseFrom_avoids_strict_prefix flags [] older future mark
    (by simpa using hnodup) hmark hsurv hb ha (hab ▸ hflag) hab.symm

/-- A vertex that meets the opposite half cannot have repeated visits
within the past. This lets its flag vary without changing past erasure. -/
theorem sparseErase_past_ignore_opposite_flags {ω : Config} {e : Dart}
    (he : ¬ Periodic ω e) (cut : ℤ) (past : List ℤ)
    (hpast : ∀ i ∈ past, i < cut) (flags flags' : Finset Vertex)
    (hflags : ∀ x : Vertex, (∀ k ≥ cut, (orbit ω e k).tail ≠ x) →
      (x ∈ flags ↔ x ∈ flags')) :
    sparseErase flags (past.map fun i ↦ (i, (orbit ω e i).tail)) =
      sparseErase flags' (past.map fun i ↦ (i, (orbit ω e i).tail)) := by
  apply sparseErase_congr_on_repeated
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    have h : i = j := hab
    subst j
    rfl
  · intro a ha b hb hne hab
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    apply hflags
    intro k hk hx
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    rcases orbit_visit_only_two he hij rfl hab.symm hx with h | h
    · exact (ne_of_lt ((hpast i hi).trans_le hk)) h.symm
    · exact (ne_of_lt ((hpast j hj).trans_le hk)) h.symm


private theorem dropWhile_head_key_of_mem {α β : Type*} [DecidableEq β]
    (key : α → β) (stack : List α) (x : β) (hx : x ∈ stack.map key) :
    (stack.dropWhile (fun a ↦ decide (key a ≠ x))).head?.map key = some x := by
  induction stack with
  | nil => simp at hx
  | cons a tail ih =>
    by_cases ha : key a = x
    · simp [ha]
    · have ht := (List.mem_cons.mp hx).resolve_left (Ne.symm ha)
      simpa [ha] using ih ht

private theorem eraseStep_head_key {α β : Type*} [DecidableEq β]
    (key : α → β) (stack : List α) (arrival : α) :
    (Surgery.eraseStep key stack arrival).head?.map key = some (key arrival) := by
  by_cases h : key arrival ∈ stack.map key
  · rw [Surgery.eraseStep, ite_eq_left h]
    exact dropWhile_head_key_of_mem key stack (key arrival) h
  · rw [Surgery.eraseStep_of_fresh key stack arrival h]
    rfl

/-- After any nonempty exploration the vertex at the top is the most
recent arrival vertex, even when the arrival performed a pop. -/
theorem sparseEraseFrom_head_vertex (flags : Finset Vertex) (stack earlier : List Visit)
    (arrival : Visit)
    (hindex : ∀ a ∈ earlier.reverse ++ stack, a.1 = arrival.1 → a = arrival) :
    (Surgery.eraseFrom (flagKey flags) stack (earlier ++ [arrival])).head?.map Prod.snd =
      some arrival.2 := by
  rw [Surgery.eraseFrom_append, Surgery.eraseFrom_cons, Surgery.eraseFrom_nil]
  generalize h : Surgery.eraseStep (flagKey flags)
    (Surgery.eraseFrom (flagKey flags) stack earlier) arrival = result
  have htop := eraseStep_head_key (flagKey flags)
    (Surgery.eraseFrom (flagKey flags) stack earlier) arrival
  rw [h] at htop
  cases result with
  | nil => simp at htop
  | cons a tail =>
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at htop
    have hm : a ∈ arrival :: Surgery.eraseFrom (flagKey flags) stack earlier := by
      apply (Surgery.eraseStep_sublist (flagKey flags)
        (Surgery.eraseFrom (flagKey flags) stack earlier) arrival).subset
      rw [h]
      simp
    change some a.2 = some arrival.2
    by_cases ht : a.1 = arrival.1
    · rcases List.mem_cons.mp hm with rfl | ha
      · rfl
      · rw [hindex a ((Surgery.eraseFrom_sublist (flagKey flags) stack earlier).subset ha) ht]
    · have hh := (flagKey_eq_iff_of_index_ne ht).mp htop
      rw [hh.2]


/-- If a particular arrival survives the rest of the exploration, it was
pushed at its arrival and its older stack is still its exact suffix in
the final erasure. -/
private theorem surviving_visit_stack_suffix (flags : Finset Vertex)
    (earlier later : List Visit) (b : Visit) (hunseen : b ∉ earlier)
    (hunique : b ∉ later)
    (hs : b ∈ Surgery.eraseFrom (flagKey flags) [] (earlier ++ b :: later)) :
    ∃ recent, b ∉ recent ∧
      Surgery.eraseFrom (flagKey flags) [] (earlier ++ b :: later) =
        recent ++ b :: Surgery.eraseFrom (flagKey flags) [] earlier := by
  let older := Surgery.eraseFrom (flagKey flags) [] earlier
  have hno : b ∉ older := Surgery.not_mem_eraseFrom _ (by simp) hunseen
  have hfresh : flagKey flags b ∉ older.map (flagKey flags) := by
    intro hm
    have hstep : b ∉ Surgery.eraseStep (flagKey flags) older b := by
      rw [Surgery.eraseStep, ite_eq_left hm]
      exact fun hb ↦ hno ((List.dropWhile_sublist _).subset hb)
    exact Surgery.not_mem_eraseFrom _ hstep hunique
      (by simpa only [Surgery.eraseFrom_append, Surgery.eraseFrom_cons, older] using hs)
  have hstep : Surgery.eraseFrom (flagKey flags) [] (earlier ++ b :: later) =
      Surgery.eraseFrom (flagKey flags) (b :: older) later := by
    rw [Surgery.eraseFrom_append, Surgery.eraseFrom_cons]
    exact congrArg (fun st ↦ Surgery.eraseFrom (flagKey flags) st later)
      (Surgery.eraseStep_of_fresh _ _ _ hfresh)
  have hnodup : ((b :: older).map (flagKey flags)).Nodup := by
    exact List.nodup_cons.mpr ⟨hfresh, Surgery.eraseFrom_nodup _ _ _ (by simp)⟩
  rw [hstep] at hs
  have hav : ∀ a ∈ later, flagKey flags a ∉ older.map (flagKey flags) := by
    have hh := Surgery.avoids_strict_prefix_of_survives (flagKey flags) [] older later b
    simpa only [List.nil_append, List.singleton_append] using hh hnodup hunique hs
  have hsplit : Surgery.eraseFrom (flagKey flags) (b :: older) later =
      Surgery.eraseFrom (flagKey flags) [b] later ++ older :=
    Surgery.eraseFrom_append_of_avoids (flagKey flags) [b] older later hav
  rw [hsplit] at hs
  have hb : b ∈ Surgery.eraseFrom (flagKey flags) [b] later :=
    (List.mem_append.mp hs).resolve_right hno
  obtain ⟨recent, remains, hcore, hnot⟩ := List.eq_append_cons_of_mem hb
  have hremain : remains = [] := by
    have hsub := Surgery.eraseFrom_sublist (flagKey flags) [b] later
    rw [hcore] at hsub
    have aux : ∀ l : List Visit, b ∉ l → List.Sublist (b :: remains) (l ++ [b]) → remains = [] := by
      intro l hl hsub'
      induction l with
      | nil => simpa using hsub'.length_le
      | cons a l ih =>
        have hne : b ≠ a := fun h ↦ hl (by simp [h])
        exact ih (fun h ↦ hl (List.mem_cons_of_mem _ h))
          (by
            cases hsub' with
            | cons _ hh => exact hh
            | cons_cons _ hh => exact (hne rfl).elim)
    apply aux later.reverse (by simpa using hunique)
    exact (List.sublist_append_right _ _).trans hsub
  exact ⟨recent, hnot, by rw [hstep, hsplit, hcore, hremain, List.append_assoc]; rfl⟩


/-- The retained prefix before a surviving anchor is exactly the scan
of its original strict prefix. -/
theorem sparseErase_split_of_surviving (flags : Finset Vertex)
    (earlier later : List Visit) (a : Visit)
    (hearlier : a ∉ earlier) (hlater : a ∉ later)
    (hs : a ∈ sparseErase flags (earlier ++ a :: later)) :
    ∃ rest, sparseErase flags (earlier ++ a :: later) =
      sparseErase flags earlier ++ a :: rest := by
  have hs' : a ∈ Surgery.eraseFrom (flagKey flags) [] (earlier ++ a :: later) := by
    simpa only [sparseErase, Surgery.erase, List.mem_reverse] using hs
  obtain ⟨recent, _, h⟩ :=
    surviving_visit_stack_suffix flags earlier later a hearlier hlater hs'
  exact ⟨recent.reverse, by
    simp only [sparseErase, Surgery.erase, h, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.singleton_append]⟩


/-- If two retained arrivals are consecutive in the final stack and there
are intervening original arrivals, the last intervening arrival closes
at the flagged vertex of the older retained arrival. -/
theorem sparseErase_final_gap_closes (flags : Finset Vertex)
    (earlier later newer oldest : List Visit) (a b close : Visit)
    (hclose : a.1 ≠ close.1) (hunseen : b ∉ earlier ++ [close])
    (hunique : b ∉ later) (hnewer : b ∉ newer)
    (hstack : Surgery.eraseFrom (flagKey flags) [] ((earlier ++ [close]) ++ b :: later) =
      newer ++ b :: a :: oldest) : a.2 ∈ flags ∧ a.2 = close.2 := by
  have hsurvive : b ∈ Surgery.eraseFrom (flagKey flags) [] ((earlier ++ [close]) ++ b :: later) := by
    rw [hstack]
    exact List.mem_append_cons_self
  obtain ⟨recent, hrecent, hsuffix⟩ :=
    surviving_visit_stack_suffix flags (earlier ++ [close]) later b hunseen hunique hsurvive
  have hprev : Surgery.eraseFrom (flagKey flags) [] (earlier ++ [close]) = a :: oldest := by
    classical
    let p (v : Visit) : Bool := decide (v ≠ b)
    have hnew : ∀ v ∈ newer, p v = true := fun v hv ↦ decide_eq_true (fun h ↦ hnewer (h ▸ hv))
    have hrec : ∀ v ∈ recent, p v = true := fun v hv ↦ decide_eq_true (fun h ↦ hrecent (h ▸ hv))
    have hd := congrArg (fun l : List Visit ↦ l.dropWhile p) (hsuffix.symm.trans hstack)
    rw [List.dropWhile_append_of_pos hrec, List.dropWhile_append_of_pos hnew] at hd
    simp [p] at hd
    exact hd
  have htop := eraseStep_head_key (flagKey flags) (Surgery.eraseFrom (flagKey flags) [] earlier) close
  rw [Surgery.eraseFrom_append, Surgery.eraseFrom_cons, Surgery.eraseFrom_nil] at hprev
  rw [hprev] at htop
  exact (flagKey_eq_iff_of_index_ne hclose).mp (Option.some.inj htop)

/-- A retained arrival is protected against earlier contacts from its
future, including the interior of the gap that follows it. -/
theorem sparseErase_final_gap_avoids_earlier_flags (flags : Finset Vertex)
    (earlier later older : List Visit) (a : Visit)
    (hstack : Surgery.eraseFrom (flagKey flags) [] earlier = a :: older)
    (hnot : a ∉ later) (hs : a ∈ sparseErase flags (earlier ++ later)) :
    ∀ v ∈ later, ∀ w ∈ older, v.2 ∈ flags → v.2 ≠ w.2 := by
  have hnodup := Surgery.eraseFrom_nodup (flagKey flags) [] earlier (by simp)
  rw [hstack] at hnodup
  intro v hv w hw hflag
  apply sparseEraseFrom_avoids_strict_prefix flags [] older later a
    (by simpa only [List.nil_append, List.singleton_append] using hnodup) hnot
    (by
      simpa only [sparseErase, Surgery.erase, List.mem_reverse, Surgery.eraseFrom_append,
        hstack, List.nil_append] using hs)
    hv hw hflag


theorem sparseErase_surviving_visit_avoids_older (flags : Finset Vertex)
    (earlier later older newer : List Visit) (a : Visit)
    (hearlier : a ∉ earlier) (hlater : a ∉ later) (hnewer : a ∉ newer)
    (hstack : Surgery.eraseFrom (flagKey flags) [] (earlier ++ a :: later) =
      newer ++ a :: older) :
    ∀ v ∈ later, ∀ w ∈ older, v.2 ∈ flags → v.2 ≠ w.2 := by
  classical
  have hs : a ∈ Surgery.eraseFrom (flagKey flags) [] (earlier ++ a :: later) := by
    rw [hstack]
    exact List.mem_append_cons_self
  obtain ⟨recent, hrecent, hret⟩ :=
    surviving_visit_stack_suffix flags earlier later a hearlier hlater hs
  let p (v : Visit) : Bool := decide (v ≠ a)
  have hnew : ∀ v ∈ newer, p v = true := fun v hv ↦ decide_eq_true (fun h ↦ hnewer (h ▸ hv))
  have hrec : ∀ v ∈ recent, p v = true := fun v hv ↦ decide_eq_true (fun h ↦ hrecent (h ▸ hv))
  have hprev := congrArg (fun l : List Visit ↦ l.dropWhile p) (hret.symm.trans hstack)
  rw [List.dropWhile_append_of_pos hrec, List.dropWhile_append_of_pos hnew] at hprev
  simp [p] at hprev
  have hstay : a ∈ sparseErase flags ((earlier ++ [a]) ++ later) := by
    simpa only [sparseErase, Surgery.erase, List.mem_reverse, List.append_assoc,
      List.singleton_append] using hs
  have hsum : Surgery.eraseFrom (flagKey flags) [] (earlier ++ [a]) = a :: older := by
    have hn : a ∉ Surgery.eraseFrom (flagKey flags) [] earlier :=
      Surgery.not_mem_eraseFrom _ (by simp) hearlier
    have hfresh : flagKey flags a ∉ (Surgery.eraseFrom (flagKey flags) [] earlier).map (flagKey flags) := by
      intro hm
      have hstep : a ∉ Surgery.eraseStep (flagKey flags)
          (Surgery.eraseFrom (flagKey flags) [] earlier) a := by
        rw [Surgery.eraseStep, ite_eq_left hm]
        exact fun ha ↦ hn ((List.dropWhile_sublist _).subset ha)
      exact Surgery.not_mem_eraseFrom _ hstep hlater
        (by simpa only [Surgery.eraseFrom_append, Surgery.eraseFrom_cons] using hs)
    rw [Surgery.eraseFrom_append, Surgery.eraseFrom_cons, Surgery.eraseFrom_nil,
      Surgery.eraseStep_of_fresh _ _ _ hfresh, hprev]
  exact sparseErase_final_gap_avoids_earlier_flags flags (earlier ++ [a]) later older a hsum hlater hstay


/-- A visit at an unflagged site may still be removed by a pop at an
earlier flagged site. At the start of a window no older site exists. -/
theorem sparseErase_keep_first_of_fresh_key (flags : Finset Vertex)
    (a : Visit) (later : List Visit)
    (hfresh : ∀ v ∈ later, flagKey flags v ≠ flagKey flags a) :
    a ∈ sparseErase flags (a :: later) := by
  rw [sparseErase, Surgery.erase, List.mem_reverse, Surgery.eraseFrom_cons]
  have he : Surgery.eraseStep (flagKey flags) [] a = [a] :=
    Surgery.eraseStep_of_fresh _ _ _ (by simp)
  rw [he]
  have hh := Surgery.eraseFrom_append_of_avoids (flagKey flags) [] [a] later
    (fun v hv ↦ by simpa using hfresh v hv)
  rw [List.nil_append] at hh
  rw [hh]
  simp

/-- A fresh last key is pushed and persists because there are no further
arrivals. -/
theorem sparseErase_keep_last_of_fresh_key (flags : Finset Vertex)
    (a : Visit) (earlier : List Visit)
    (hfresh : ∀ v ∈ earlier, flagKey flags v ≠ flagKey flags a) :
    a ∈ sparseErase flags (earlier ++ [a]) := by
  rw [sparseErase, Surgery.erase, List.mem_reverse, Surgery.eraseFrom_append,
    Surgery.eraseFrom_cons, Surgery.eraseFrom_nil, Surgery.eraseStep_of_fresh]
  · simp
  · intro h
    obtain ⟨v, hv, he⟩ := List.mem_map.mp h
    have hv' : v ∈ earlier := by
      have hh := (Surgery.eraseFrom_sublist (flagKey flags) [] earlier).subset hv
      simpa using hh
    exact hfresh v hv' he


private theorem eraseFrom_map {α β γ : Type*} [DecidableEq γ]
    (f : α → β) (key : β → γ) (stack arrivals : List α) :
    Surgery.eraseFrom key (stack.map f) (arrivals.map f) =
      (Surgery.eraseFrom (key ∘ f) stack arrivals).map f := by
  induction arrivals generalizing stack with
  | nil => rfl
  | cons a rest ih =>
    have h : Surgery.eraseStep key (stack.map f) (f a) =
        (Surgery.eraseStep (key ∘ f) stack a).map f := by
      simp only [Surgery.eraseStep, List.map_map, List.dropWhile_map, Function.comp_apply]
      split <;> simp_all [Function.comp_def]
    simpa only [List.map_cons, Surgery.eraseFrom_cons, h] using
      ih (Surgery.eraseStep (key ∘ f) stack a)

/-- Sparse erasure commutes with any renumbering that preserves the
distinctness of the original visit indices on this input. -/
theorem sparseErase_reindex (flags : Finset Vertex) (arrival : List Visit) (clock : ℤ → ℤ)
    (hinj : Set.InjOn clock {i | ∃ x, (i, x) ∈ arrival}) :
    sparseErase flags (arrival.map fun a ↦ (clock a.1, a.2)) =
      (sparseErase flags arrival).map fun a ↦ (clock a.1, a.2) := by
  let f (a : Visit) : Visit := (clock a.1, a.2)
  have he (a : Visit) (ha : a ∈ arrival) (b : Visit) (hb : b ∈ arrival) :
      flagKey flags (f a) = flagKey flags (f b) ↔ flagKey flags a = flagKey flags b := by
    by_cases ha' : a.2 ∈ flags <;> by_cases hb' : b.2 ∈ flags <;> simp [f, flagKey, ha', hb']
    exact ⟨hinj ⟨a.2, ha⟩ ⟨b.2, hb⟩, congrArg clock⟩
  have h := eraseFrom_congr_within (flagKey flags ∘ f) (flagKey flags) arrival [] arrival
    (by simp) (fun _ h ↦ h) he
  have hm := eraseFrom_map f (flagKey flags) [] arrival
  simp only [List.map_nil, h] at hm
  simp only [sparseErase, Surgery.erase, List.map_reverse]
  exact congrArg List.reverse hm


private theorem eraseFrom_of_fresh_list {α β : Type*} [DecidableEq β]
    (key : α → β) (stack arrivals : List α) (huniq : (arrivals.map key).Nodup)
    (hdis : List.Disjoint (arrivals.map key) (stack.map key)) :
    Surgery.eraseFrom key stack arrivals = arrivals.reverse ++ stack := by
  induction arrivals generalizing stack with
  | nil => rfl
  | cons a rest ih =>
    have hf : key a ∉ stack.map key := fun h ↦ hdis (by simp) h
    rw [Surgery.eraseFrom_cons, Surgery.eraseStep_of_fresh _ _ _ hf]
    rw [ih (a :: stack) (List.nodup_cons.mp huniq).2]
    · simp
    · intro x hx hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact (List.nodup_cons.mp huniq).1 hx
      · exact hdis (List.mem_cons_of_mem _ hx) hx'

/-- Extending an exploration by arrivals with fresh keys adds unchanged
tails to its erasure. -/
theorem sparseErase_extend_fresh (flags : Finset Vertex) (before middle after : List Visit)
    (hbefore : (before.map (flagKey flags)).Nodup) (hafter : (after.map (flagKey flags)).Nodup)
    (hleft : List.Disjoint (middle.map (flagKey flags)) (before.map (flagKey flags)))
    (hright : List.Disjoint (after.map (flagKey flags)) ((before ++ middle).map (flagKey flags))) :
    sparseErase flags (before ++ middle ++ after) =
      before ++ sparseErase flags middle ++ after := by
  let key := flagKey flags
  have hpre : Surgery.eraseFrom key [] before = before.reverse := by
    rw [eraseFrom_of_fresh_list _ _ _ hbefore (by simp), List.append_nil]
  have hmid : Surgery.eraseFrom key before.reverse middle =
      Surgery.eraseFrom key [] middle ++ before.reverse := by
    have ha : ∀ x ∈ middle, key x ∉ before.reverse.map key := by
      intro x hx h
      exact hleft (List.mem_map_of_mem hx) (by simpa using h)
    simpa only [List.nil_append] using
      Surgery.eraseFrom_append_of_avoids key [] before.reverse middle ha
  have hlast : List.Disjoint (after.map key)
      ((Surgery.eraseFrom key [] middle ++ before.reverse).map key) := by
    intro x hx hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    rcases List.mem_append.mp hy with hy | hy
    · have hy' := (Surgery.eraseFrom_sublist key [] middle).subset hy
      have hm : y ∈ middle := by simpa using hy'
      exact hright hx (List.mem_map_of_mem (List.mem_append_right _ hm))
    · exact hright hx (List.mem_map_of_mem (List.mem_append_left _ (List.mem_reverse.mp hy)))
  change (Surgery.eraseFrom key [] (before ++ middle ++ after)).reverse =
    before ++ (Surgery.eraseFrom key [] middle).reverse ++ after
  rw [Surgery.eraseFrom_append, Surgery.eraseFrom_append, hpre, hmid,
    eraseFrom_of_fresh_list _ _ _ hafter hlast]
  simp [List.append_assoc]


private theorem eraseStep_preserves_bottom {α β : Type*} [DecidableEq β]
    (key : α → β) (before : List α) (base next : α) :
    ∃ after, Surgery.eraseStep key (before ++ [base]) next = after ++ [base] := by
  unfold Surgery.eraseStep
  by_cases hm : key next ∈ (before ++ [base]).map key
  · rw [ite_eq_left hm]
    induction before with
    | nil =>
      have he : key next = key base := by simpa using hm
      exact ⟨[], by simp [he]⟩
    | cons a rest ih =>
      by_cases hr : key a = key next
      · exact ⟨a :: rest, by simp [hr]⟩
      · have hm' : key next ∈ (rest ++ [base]).map key := by
          simp only [List.cons_append, List.map_cons, List.mem_cons, Ne.symm hr, false_or] at hm
          exact hm
        obtain ⟨after, hafter⟩ := ih hm'
        exact ⟨after, by simpa [hr] using hafter⟩
  · exact ⟨next :: before, by rw [ite_eq_right hm]; rfl⟩

private theorem eraseFrom_preserves_bottom {α β : Type*} [DecidableEq β]
    (key : α → β) (before arrivals : List α) (base : α) :
    ∃ after, Surgery.eraseFrom key (before ++ [base]) arrivals = after ++ [base] := by
  induction arrivals generalizing before with
  | nil => exact ⟨before, rfl⟩
  | cons next rest ih =>
    obtain ⟨after, hafter⟩ := eraseStep_preserves_bottom key before base next
    rw [Surgery.eraseFrom_cons, hafter]
    exact ih after

/-- The very first arrival can never be popped from chronological
erasure, including when its flag is on and the path returns to it. -/
theorem sparseErase_keep_first (flags : Finset Vertex) (first : Visit) (rest : List Visit) :
    first ∈ sparseErase flags (first :: rest) := by
  rw [sparseErase, Surgery.erase, List.mem_reverse, Surgery.eraseFrom_cons,
    Surgery.eraseStep_of_fresh _ _ _ (by simp)]
  obtain ⟨after, hafter⟩ := eraseFrom_preserves_bottom (flagKey flags) [] rest first
  simp only [List.nil_append] at hafter
  rw [hafter]
  simp

end Lorentz.UniqueRay
