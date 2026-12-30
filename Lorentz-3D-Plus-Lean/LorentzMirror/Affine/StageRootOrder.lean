import LorentzMirror.Affine.StageForestAnchors

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

def SameRayBirth (a b : RayTask d) : Prop :=
  a.anchor = b.anchor ∧ a.direction = b.direction ∧ a.depth = b.depth

/-- The completed transcript scans the entire pre-existing queue before
any descendants born during that replay. Blank answers only advance the
distance of the task at the front of the queue. -/
theorem acceptedRays_initialPrefix (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (h : CompleteFlags cutoff s flags) (roots pending rest : List (RayTask d))
    (hp : s.pending = pending ++ rest) (ha : List.Forall₂ SameRayBirth roots pending) :
    ∃ accepted tail, acceptedRays cutoff s flags = accepted ++ tail ∧
      List.Forall₂ SameRayBirth roots accepted := by
  induction flags generalizing s roots pending rest with
  | nil =>
    have he := h.1
    change s.pending = [] at he
    rw [hp, List.append_eq_nil_iff] at he
    rw [he.1] at ha
    cases ha
    exact ⟨[],[],rfl,.nil⟩
  | cons bit flags ih =>
    have h' : CompleteFlags cutoff (recordFlag cutoff s bit) flags := h
    cases ha with
    | nil => exact ⟨[], acceptedRays cutoff s (bit :: flags), rfl, .nil⟩
    | cons hbirth htail =>
      rename_i root task roots pending
      change s.pending = task :: (pending ++ rest) at hp
      cases bit
      · by_cases hout : task.distance + 1 ≥ cutoff
        · exact (Bool.false_ne_true (h'.2.symm.trans
            (replay_failed_sticky cutoff _ flags (by simp [recordFlag, hp, hout])))).elim
        · have hp' : (recordFlag cutoff s false).pending = (task.advance :: pending) ++ rest := by
            simp [recordFlag, hp, hout]
          obtain ⟨u,v,he,hu⟩ := ih _ h' _ _ _ hp' (.cons hbirth htail)
          exact ⟨u,v,by simpa [acceptedRays, hp] using he,hu⟩
      · by_cases hconf : conflicts task s
        · exact (Bool.false_ne_true (h'.2.symm.trans
            (replay_failed_sticky cutoff _ flags (by simp [recordFlag, hp, hconf])))).elim
        · have hp' : (recordFlag cutoff s true).pending = pending ++ (rest ++ task.children) := by
            simp [recordFlag, hp, hconf, List.append_assoc]
          obtain ⟨u,v,he,hu⟩ := ih _ h' _ _ _ hp' htail
          exact ⟨task :: u,v,by simp [acceptedRays, hp, hconf, he],.cons hbirth hu⟩

theorem completed_initial_task_at (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (h : CompleteFlags cutoff s flags) (i : ℕ) (hi : i < s.pending.length)
    (hj : i < (acceptedRays cutoff s flags).length) :
    SameRayBirth (s.pending[i]'hi) ((acceptedRays cutoff s flags)[i]'hj) := by
  have href : List.Forall₂ SameRayBirth s.pending s.pending := by
    induction s.pending with
    | nil => exact .nil
    | cons t ts ih => exact .cons ⟨rfl,rfl,rfl⟩ ih
  obtain ⟨u,v,he,hu⟩ := acceptedRays_initialPrefix cutoff s flags h s.pending s.pending []
    (by simp) href
  have hb : i < u.length := hu.length_eq ▸ hi
  have hx := hu.get hi hb
  have heq : (acceptedRays cutoff s flags)[i]'hj = u[i]'hb := by
    simp only [he, List.getElem_append_left hb]
  exact heq ▸ hx

def ForestRay.AtDepth (K : ℕ) (r : ForestRay d) : Prop :=
  r.depth ≤ K ∧ (r.parent = none ↔ r.depth = K)

theorem ForestRay.children_atDepth {K i : ℕ} {r : ForestRay d} (h : r.AtDepth K)
    (q : ForestRay d) (hq : q ∈ r.children i) : q.AtDepth K := by
  cases hd : r.depth with
  | zero => simp [ForestRay.children, hd] at hq
  | succ n =>
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (by simpa only [ForestRay.children, hd] using hq)
    have hle := h.1
    rw [hd] at hle
    exact ⟨by change n ≤ K; omega, by change (some i = none ↔ n = K); simp; omega⟩

theorem forestPlan_atDepth (K i : ℕ) (rays : List (ForestRay d))
    (h : ∀ r ∈ rays, r.AtDepth K) : ∀ r ∈ forestPlan i rays, r.AtDepth K := by
  fun_induction forestPlan i rays with
  | case1 stage => simp
  | case2 stage a tail ih =>

    intro r hr
    rcases List.mem_cons.mp hr with hr | hr
    · exact h r (List.mem_cons.mpr (Or.inl hr))
    · apply ih _ r hr
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact h q (List.mem_cons_of_mem _ hq)
      · exact ForestRay.children_atDepth (h a (by simp)) q hq

/-- Initial queue slots have no parent and the only stage labels at full
depth are these roots. Every proper descendant has strictly lower depth. -/
theorem initial_plan_atDepth (K : ℕ) (s : SearchState d)
    (h : ∀ t ∈ s.pending, t.depth = K) :
    ∀ r ∈ forestPlan s.discoveries.length s.idealRoots, r.AtDepth K := by
  apply forestPlan_atDepth
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  simp [RayTask.forestRay, ForestRay.AtDepth, h t ht]

theorem forestPlan_only_children (i : ℕ) (rays : List (ForestRay d))
    (h : ∀ r ∈ rays, r.parent ≠ none) :
    ∀ r ∈ forestPlan i rays, r.parent ≠ none := by
  fun_induction forestPlan i rays with
  | case1 => simp
  | case2 stage a tail ih =>
    intro r hr
    rcases List.mem_cons.mp hr with hr | hr
    · exact h r (List.mem_cons.mpr (Or.inl hr))
    · apply ih _ r hr
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact h q (List.mem_cons_of_mem _ hq)
      · cases hd : a.depth with
        | zero => simp [ForestRay.children, hd] at hq
        | succ n =>
          obtain ⟨v,_,rfl⟩ := List.mem_map.mp (by simpa only [ForestRay.children, hd] using hq)
          exact Option.some_ne_none _

theorem forestPlan_initial_prefix (i : ℕ) (roots pending : List (ForestRay d))
    (h : ∀ r ∈ pending, r.parent ≠ none) :
    ∃ rest, forestPlan i (roots ++ pending) = roots ++ rest ∧ ∀ r ∈ rest, r.parent ≠ none := by
  induction roots generalizing i pending with
  | nil => exact ⟨_, rfl, forestPlan_only_children i pending h⟩
  | cons ray roots ih =>
    have h' : ∀ r ∈ pending ++ ray.children i, r.parent ≠ none := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact h q hq
      · cases hd : ray.depth with
        | zero => simp [ForestRay.children, hd] at hq
        | succ n =>
          obtain ⟨v,_,rfl⟩ := List.mem_map.mp (by simpa only [ForestRay.children, hd] using hq)
          exact Option.some_ne_none _
    obtain ⟨rest,he,hh⟩ := ih (i+1) _ h'
    refine ⟨rest, ?_, hh⟩
    rw [List.cons_append, forestPlan, List.append_assoc, he]
    rfl

theorem initial_plan_none_iff (s : SearchState d) (i : ℕ)
    (hi : i < (forestPlan s.discoveries.length s.idealRoots).length) :
    (forestPlan s.discoveries.length s.idealRoots)[i].parent = none ↔ i < s.pending.length := by
  obtain ⟨tail, he, ht⟩ := forestPlan_initial_prefix s.discoveries.length s.idealRoots []
    (by simp)
  simp only [List.append_nil] at he
  have hlen : s.idealRoots.length = s.pending.length := by simp [SearchState.idealRoots]
  have hh : (s.idealRoots ++ tail)[i]? = some (forestPlan s.discoveries.length s.idealRoots)[i] :=
    (congrArg (fun l : List (ForestRay d) => l[i]?) he).symm.trans (List.getElem?_eq_getElem hi)
  by_cases hq : i < s.pending.length
  · have hl : i < s.idealRoots.length := hlen.symm ▸ hq
    rw [List.getElem?_append_left hl, List.getElem?_eq_getElem hl] at hh
    rw [← Option.some.inj hh]
    simp [SearchState.idealRoots, RayTask.forestRay, hq]
  · have hl : s.idealRoots.length ≤ i := by omega
    have hlen' : i < s.idealRoots.length + tail.length := by simpa only [he, List.length_append] using hi
    have hc : i - s.idealRoots.length < tail.length := by omega
    rw [List.getElem?_append_right hl, List.getElem?_eq_getElem hc] at hh
    rw [← Option.some.inj hh]
    exact iff_of_false (ht _ (List.getElem_mem hc)) hq

end LorentzMirror.Affine.Raw
