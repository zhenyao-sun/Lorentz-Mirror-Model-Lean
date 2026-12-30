import LorentzMirror.Affine.JointForestLabels

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- A queued ideal parent label points to the precise physical anchor in
the discoveries already accepted when this task is pending. -/
def LinkedRay (seen : List (Site d)) (task : RayTask d) (ray : ForestRay d) : Prop :=
  task.forestRay ray.parent = ray ∧
    ∀ i, ray.parent = some i → seen[i]? = some task.anchor

theorem LinkedRay.mono {seen : List (Site d)} {t : RayTask d} {r : ForestRay d}
    (h : LinkedRay seen t r) (extra : List (Site d)) :
    LinkedRay (seen ++ extra) t r := by
  refine ⟨h.1, fun i hi => ?_⟩
  have he := h.2 i hi
  have hlt : i < seen.length := List.getElem?_eq_some_iff.mp he |>.choose
  rwa [List.getElem?_append_left hlt]

theorem linkedChildren (seen : List (Site d)) {t : RayTask d} {r : ForestRay d}
    (h : t.forestRay r.parent = r) :
    List.Forall₂ (LinkedRay (seen ++ [t.site])) t.children (r.children seen.length) := by
  have he := t.forestRay_children seen.length r.parent
  rw [h] at he
  rw [← he]
  apply List.forall₂_of_length_eq_of_get
  · simp
  · intro i h₁ h₂
    have ha : (t.children.get ⟨i,h₁⟩).anchor = t.site := by
      have hm : t.children.get ⟨i,h₁⟩ ∈ t.children := List.get_mem _ _
      cases ht : t.depth with
      | zero => simp [RayTask.children, ht] at h₁
      | succ n =>
        obtain ⟨_,_,he'⟩ := List.mem_map.mp (by simpa only [RayTask.children, ht] using hm)
        exact (congrArg RayTask.anchor he').symm
    simp only [List.get_eq_getElem, List.getElem_map] at ha ⊢
    refine ⟨rfl, ?_⟩
    intro j hj
    change some seen.length = some j at hj
    have hj' : seen.length = j := Option.some.inj hj
    subst j
    rw [ha, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

/-- Chronological discoveries, with exact parents checked against the
prefix of already accepted sites at each step. -/
def LinkedStages (seen : List (Site d)) : List (RayTask d) → List (ForestRay d) → Prop
  | [], [] => True
  | task :: tasks, ray :: rays =>
    LinkedRay seen task ray ∧ LinkedStages (seen ++ [task.site]) tasks rays
  | _, _ => False

theorem LinkedStages.alignment {seen : List (Site d)} {tasks : List (RayTask d)} {rays : List (ForestRay d)}
    (h : LinkedStages seen tasks rays) : BirthQueueAlignment tasks rays := by
  induction tasks generalizing seen rays with
  | nil => cases rays with | nil => exact .nil | cons => exact h.elim
  | cons task tasks ih =>
    cases rays with
    | nil => exact h.elim
    | cons ray rays => exact .cons h.1.1 (ih h.2)

/-- On successful completion the stored parent number identifies the
physical anchor, even after intervening blank queries and interleavings
between the two midpoint windows. -/
theorem completed_replay_linked (cutoff : ℕ) (flags : List Bool)
    (s : SearchState d) (rays : List (ForestRay d))
    (h : List.Forall₂ (LinkedRay s.discoveries) s.pending rays)
    (hc : CompleteFlags cutoff s flags) :
    LinkedStages s.discoveries (acceptedRays cutoff s flags) (forestPlan s.discoveries.length rays) := by
  induction flags generalizing s rays with
  | nil =>
    have hs : s.pending = [] := hc.1
    rw [hs] at h
    cases h
    simp [acceptedRays, forestPlan, LinkedStages]
  | cons bit flags ih =>
    have hc' : CompleteFlags cutoff (recordFlag cutoff s bit) flags := hc
    cases hp : s.pending with
    | nil =>
      rw [hp] at h
      cases h
      have hs : recordFlag cutoff s bit = s := by simp [recordFlag, hp]
      rw [hs] at hc'
      have hnil : List.Forall₂ (LinkedRay s.discoveries) s.pending [] := hp ▸ .nil
      simpa [acceptedRays, hp, hs] using ih s [] hnil hc'
    | cons task tail =>
      rw [hp] at h
      cases h with
      | cons hh ht =>
        rename_i ray rays
        cases bit
        · by_cases hout : task.distance + 1 ≥ cutoff
          · exact (Bool.false_ne_true (hc'.2.symm.trans
              (replay_failed_sticky cutoff _ flags (by simp [recordFlag, hp, hout])))).elim
          · let next := recordFlag cutoff s false
            have hs : next = {s with pending := task.advance :: tail} := by simp [next, recordFlag, hp, hout]
            have ha : List.Forall₂ (LinkedRay next.discoveries) next.pending (ray :: rays) := by
              rw [hs]
              exact .cons hh ht
            simpa [acceptedRays, hp, next, hs, recordFlag, hout] using ih next _ ha hc'
        · by_cases hconf : conflicts task s
          · exact (Bool.false_ne_true (hc'.2.symm.trans
              (replay_failed_sticky cutoff _ flags (by simp [recordFlag, hp, hconf])))).elim
          · let next := recordFlag cutoff s true
            have hs : next = ⟨tail ++ task.children, s.discoveries ++ [task.site], s.failed⟩ := by
              simp [next, recordFlag, hp, hconf]
            have ha : List.Forall₂ (LinkedRay next.discoveries) next.pending
                (rays ++ ray.children s.discoveries.length) := by
              rw [hs]
              have htail := ht.imp (fun _ _ h => h.mono [task.site])
              exact listAppend htail (linkedChildren s.discoveries hh.1)
            have hrest := ih next _ ha hc'
            rw [hs] at hrest
            simp only [List.length_append, List.length_singleton] at hrest
            rw [forestPlan]
            have hfinal : LinkedStages s.discoveries (task :: acceptedRays cutoff next flags)
                (ray :: forestPlan (s.discoveries.length + 1) (rays ++ ray.children s.discoveries.length)) :=
              ⟨hh, by rwa [hs]⟩
            simpa [acceptedRays, hp, hconf, next] using hfinal

where
  listAppend {α β : Type} {P : α → β → Prop} {xs xs' : List α} {ys ys' : List β}
      (h : List.Forall₂ P xs ys) (h' : List.Forall₂ P xs' ys') :
      List.Forall₂ P (xs ++ xs') (ys ++ ys') := by
    induction h with
    | nil => exact h'
    | cons hh _ ih => exact .cons hh ih

theorem completed_initial_linked (cutoff : ℕ) (flags : List Bool) (s : SearchState d)
    (h : CompleteFlags cutoff s flags) :
    LinkedStages s.discoveries (acceptedRays cutoff s flags) (forestPlan s.discoveries.length s.idealRoots) := by
  apply completed_replay_linked _ _ _ _ _ h
  unfold SearchState.idealRoots
  induction s.pending with
  | nil => exact .nil
  | cons t ts ih =>
    exact .cons ⟨rfl, fun _ h => by cases h⟩ ih

/-- At stage index i the recorded parent is earlier than i (including any
seeded discoveries), and its physical site is exactly the anchor. -/
theorem LinkedStages.parent_at {seen : List (Site d)} {tasks : List (RayTask d)} {rays : List (ForestRay d)}
    (h : LinkedStages seen tasks rays) (i : ℕ) (hi : i < tasks.length) (hr : i < rays.length)
    (p : ℕ) (hp : rays[i].parent = some p) :
    p < seen.length + i ∧ (seen ++ tasks.map RayTask.site)[p]? = some tasks[i].anchor := by
  induction tasks generalizing seen rays i with
  | nil => simp at hi
  | cons task tasks ih =>
    cases rays with
    | nil => simp at hr
    | cons ray rays =>
      cases i with
      | zero =>
        have he := h.1.2 p hp
        have hlt := (List.getElem?_eq_some_iff.mp he).choose
        exact ⟨by omega, by rwa [List.getElem?_append_left hlt]⟩
      | succ i =>
        have hrest := ih h.2 i (by simp at hi; omega) (by simp at hr; omega) hp
        simp only [List.length_append, List.length_singleton] at hrest
        refine ⟨by omega, ?_⟩
        simpa only [List.append_assoc, List.singleton_append, List.map_cons, List.getElem_cons_succ] using hrest.2

end LorentzMirror.Affine.Raw
