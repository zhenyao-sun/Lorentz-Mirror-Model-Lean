import LorentzMirror.Affine.RawStageFailure

open Set

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- The as yet unqueried half of a scheduled ray. -/
def RayTask.future (task : RayTask d) : Set (Site d) :=
  {x | ∃ n ≥ task.distance, raySite task.anchor task.direction n = x}

theorem RayTask.site_mem_future (task : RayTask d) : task.site ∈ task.future :=
  ⟨task.distance, le_rfl, rfl⟩

theorem RayTask.future_on_line (task : RayTask d) :
    task.future ⊆ axisLine task.direction.1 task.anchor := by
  rintro _ ⟨n, _, rfl⟩
  exact raySite_mem_axisLine _ _ _

theorem RayTask.future_advance (task : RayTask d) :
    task.advance.future ⊆ task.future := by
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨n, Nat.le_of_succ_le hn, rfl⟩

theorem RayTask.site_not_mem_advance (task : RayTask d) : task.site ∉ task.advance.future := by
  rintro ⟨n, hn, he⟩
  have h := raySite_injective task.anchor task.direction he
  exact (Nat.not_succ_le_self _ (h ▸ hn))

theorem raySite_add_distance (a : Site d) (v : Port d) (m n : ℕ) :
    raySite (raySite a v m) v n = raySite a v (m + n) := by
  ext j
  by_cases h : j = v.1
  · cases b : v.2 <;> simp [raySite, h, b] <;> omega
  · simp [raySite, h]

theorem child_data (task child : RayTask d) (hm : child ∈ task.children) :
    child.anchor = task.site ∧ child.distance = 1 ∧ child.direction ≠ task.direction.opposite := by
  cases h : task.depth with
  | zero => simp [RayTask.children, h] at hm
  | succ n =>
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (by simpa only [RayTask.children, h] using hm)
    exact ⟨rfl, rfl, by simpa using (List.mem_filter.mp hv).2⟩

theorem child_parallel_forward (task child : RayTask d) (hm : child ∈ task.children)
    (ha : child.direction.1 = task.direction.1) :
    child.direction = task.direction := by
  obtain ⟨_, _, hne⟩ := child_data task child hm
  cases he : child.direction with
  | mk i b =>
    cases hf : task.direction with
    | mk j c =>
      rw [he, hf] at ha hne
      change i = j at ha
      subst j
      change (i, b) ≠ (i, !c) at hne
      cases b <;> cases c <;> simp_all

/-- The only parallel child continues beyond the newly discovered mark,
strictly in the old ray's unqueried half. -/
theorem child_parallel_future (task child : RayTask d) (hm : child ∈ task.children)
    (ha : child.direction.1 = task.direction.1) :
    child.future ⊆ task.advance.future := by
  obtain ⟨he, hd, _⟩ := child_data task child hm
  have hv := child_parallel_forward task child hm ha
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨task.distance + n, by change task.distance + 1 ≤ _; omega, by
    rw [he, hv]
    exact (raySite_add_distance _ _ _ _).symm⟩

/-- A transverse child has a different line from each parallel record
whose anchor was avoided by the arriving moving coordinate. -/
theorem child_transverse_disjoint_recorded (task child old : RayTask d)
    (hm : child ∈ task.children) (htrans : child.direction.1 ≠ task.direction.1)
    (hpar : child.direction.1 = old.direction.1)
    (hfresh : task.site task.direction.1 ≠ old.anchor task.direction.1) :
    Disjoint child.future old.future := by
  have ha := (child_data task child hm).1
  apply Disjoint.mono child.future_on_line old.future_on_line
  rw [← hpar, ha]
  exact born_line_disjoint_registered_parallel htrans hfresh

theorem opposite_positive_rays_disjoint (a : Site d) (i : Fin d) (b : Bool) :
    Disjoint {x | ∃ n : ℕ, 1 ≤ n ∧ raySite a (i, b) n = x}
      {x | ∃ n : ℕ, 1 ≤ n ∧ raySite a (i, !b) n = x} := by
  rw [Set.disjoint_left]
  rintro _ ⟨n, hn, rfl⟩ ⟨m, hm, he⟩
  have h := congrFun he i
  cases b <;> simp [raySite] at h <;> omega

theorem child_parallel_siblings_disjoint (task a b : RayTask d)
    (ha : a ∈ task.children) (hb : b ∈ task.children)
    (hne : a.direction ≠ b.direction) (hp : a.direction.1 = b.direction.1) :
    Disjoint a.future b.future := by
  obtain ⟨hea, hda, _⟩ := child_data task a ha
  obtain ⟨heb, hdb, _⟩ := child_data task b hb
  cases he : a.direction with
  | mk i c =>
    cases hf : b.direction with
    | mk j e =>
      rw [he, hf] at hp hne
      change i = j at hp
      subst j
      have hce : e = !c := by cases c <;> cases e <;> simp_all
      unfold RayTask.future
      rw [hea, heb, hda, hdb, he, hf, hce]
      exact opposite_positive_rays_disjoint _ _ _

/-- A newly accepted hit lies outside any registered transverse line
whose anchor was checked against the moving coordinate. -/
theorem fresh_hit_off_transverse (task old : RayTask d)
    (htrans : old.direction.1 ≠ task.direction.1)
    (hfresh : task.site task.direction.1 ≠ old.anchor task.direction.1) :
    task.site ∉ axisLine old.direction.1 old.anchor :=
  fun h => hfresh (h task.direction.1 htrans.symm)

def ParallelDisjoint (a b : RayTask d) : Prop :=
  a.direction.1 = b.direction.1 → Disjoint a.future b.future

theorem child_queue_pairwise (task : RayTask d) :
    task.children.Pairwise ParallelDisjoint := by
  have hn : (ports d).Nodup := by
    unfold ports
    rw [List.nodup_flatMap]
    refine ⟨by simp, ?_⟩
    have hi : (List.ofFn fun i : Fin d => i).Nodup := List.nodup_ofFn.mpr Function.injective_id
    apply hi.imp
    intro a b hab
    change List.Disjoint [(a, false), (a, true)] [(b, false), (b, true)]
    simp [List.disjoint_left, hab]
  cases h : task.depth with
  | zero => simp [RayTask.children, h]
  | succ n =>
    let pm := (ports d).filter fun v => v != task.direction.opposite
    let spawn (v : Port d) : RayTask d := ⟨task.site, v, 1, n⟩
    have he : task.children = pm.map spawn := by simp [RayTask.children, h, pm, spawn]
    rw [he, List.pairwise_map]
    have hh : pm.Nodup := hn.filter _
    apply hh.imp_of_mem
    intro a b ha hb hne hab
    have ha' : spawn a ∈ task.children := he ▸ List.mem_map_of_mem ha
    have hb' : spawn b ∈ task.children := he ▸ List.mem_map_of_mem hb
    exact child_parallel_siblings_disjoint task _ _ ha' hb' hne hab

/-- A rightward continuation preserves separation from the other pending
parallel rays. Transverse offspring use the new marked anchor instead. -/
theorem queue_hit_pairwise (task : RayTask d) (rest : List (RayTask d))
    (hp : (task :: rest).Pairwise ParallelDisjoint)
    (hf : ∀ r ∈ rest, task.site task.direction.1 ≠ r.anchor task.direction.1) :
    (rest ++ task.children).Pairwise ParallelDisjoint := by
  have ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
  refine List.pairwise_append.mpr ⟨htail, child_queue_pairwise task, ?_⟩
  intro a ha b hb hp
  by_cases htrans : b.direction.1 = task.direction.1
  · exact ((hhead a ha (htrans.symm.trans hp.symm)).mono
      ((child_parallel_future task b hb htrans).trans task.future_advance) Subset.rfl).symm
  · exact (child_transverse_disjoint_recorded task b a hb htrans hp.symm (hf a ha)).symm

theorem queue_blank_pairwise (task : RayTask d) (rest : List (RayTask d))
    (hp : (task :: rest).Pairwise ParallelDisjoint) :
    (task.advance :: rest).Pairwise ParallelDisjoint := by
  have ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
  exact List.pairwise_cons.mpr ⟨fun a ha hp => (hhead a ha hp).mono task.future_advance Subset.rfl, htail⟩

/-- Every past queried point on a parallel ray lies outside the pending
ray. The archive stores a past task at its actual query distance. -/
def ClearParallel (past pending : List (RayTask d)) : Prop :=
  ∀ q ∈ past, ∀ t ∈ pending, q.direction.1 = t.direction.1 → q.site ∉ t.future

theorem clearParallel_blank (task : RayTask d) (past rest : List (RayTask d))
    (hp : (task :: rest).Pairwise ParallelDisjoint)
    (hclear : ClearParallel past (task :: rest)) :
    ClearParallel (task :: past) (task.advance :: rest) := by
  intro q hq t ht he hhit
  rcases List.mem_cons.mp hq with rfl | hq
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact RayTask.site_not_mem_advance _ hhit
    · exact Set.disjoint_left.mp ((List.pairwise_cons.mp hp).1 t ht he)
        (RayTask.site_mem_future _) hhit
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact hclear q hq task List.mem_cons_self he (task.future_advance hhit)
    · exact hclear q hq t (List.mem_cons_of_mem task ht) he hhit

theorem clearParallel_hit (task : RayTask d) (past rest : List (RayTask d))
    (hp : (task :: rest).Pairwise ParallelDisjoint)
    (hclear : ClearParallel past (task :: rest))
    (hf : ∀ q ∈ past, task.site task.direction.1 ≠ q.anchor task.direction.1) :
    ClearParallel (task :: past) (rest ++ task.children) := by
  intro q hq t ht hpar hhit
  rcases List.mem_append.mp ht with hrest | hchild
  · rcases List.mem_cons.mp hq with rfl | he
    · exact Set.disjoint_left.mp ((List.pairwise_cons.mp hp).1 t hrest hpar)
        (RayTask.site_mem_future _) hhit
    · exact hclear q he t (List.mem_cons_of_mem task hrest) hpar hhit
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact RayTask.site_not_mem_advance q (child_parallel_future q t hchild hpar.symm hhit)
    · by_cases hdir : t.direction.1 = task.direction.1
      · exact hclear q hq task List.mem_cons_self (hpar.trans hdir)
          (task.future_advance (child_parallel_future task t hchild hdir hhit))
      · exact Set.disjoint_left.mp (child_transverse_disjoint_recorded task t q hchild hdir
          hpar.symm (hf q hq)) hhit q.site_mem_future

theorem child_own_anchor_outside (task child : RayTask d) (hm : child ∈ task.children) :
    task.site ∉ child.future := by
  obtain ⟨he, hd, _⟩ := child_data task child hm
  rintro ⟨n, hn, hsite⟩
  have h0 : raySite child.anchor child.direction 0 = task.site := by
    ext i
    simp [raySite, he]
  have hz := raySite_injective _ _ (hsite.trans h0.symm)
  omega

def ClearMarks (marks : List (Site d)) (pending : List (RayTask d)) : Prop :=
  ∀ x ∈ marks, ∀ t ∈ pending, x ∉ t.future

theorem clearMarks_blank (task : RayTask d) (marks : List (Site d)) (rest : List (RayTask d))
    (hclear : ClearMarks marks (task :: rest)) : ClearMarks marks (task.advance :: rest) := by
  intro x hx t ht hhit
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hclear x hx _ List.mem_cons_self (RayTask.future_advance _ hhit)
  · exact hclear x hx t (List.mem_cons_of_mem _ ht) hhit

theorem clearMarks_hit (task : RayTask d) (marks : List (Site d)) (rest : List (RayTask d))
    (hp : (task :: rest).Pairwise ParallelDisjoint)
    (hclear : ClearMarks marks (task :: rest))
    (hf : ∀ r ∈ rest, task.site task.direction.1 ≠ r.anchor task.direction.1)
    (hm : ∀ x ∈ marks, task.site task.direction.1 ≠ x task.direction.1) :
    ClearMarks (marks ++ [task.site]) (rest ++ task.children) := by
  intro x hx t ht hhit
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp ht with hr | hc
    · exact hclear x hx t (List.mem_cons_of_mem task hr) hhit
    · by_cases hpar : t.direction.1 = task.direction.1
      · exact hclear x hx task List.mem_cons_self
          (task.future_advance (child_parallel_future task t hc hpar hhit))
      · have hline := t.future_on_line hhit task.direction.1 (Ne.symm hpar)
        rw [(child_data task t hc).1] at hline
        exact hm x hx hline.symm
  · have heq : x = task.site := by simpa using hx
    subst x
    rcases List.mem_append.mp ht with hr | hc
    · by_cases hpar : task.direction.1 = t.direction.1
      · exact Set.disjoint_left.mp ((List.pairwise_cons.mp hp).1 t hr hpar) task.site_mem_future hhit
      · exact fresh_hit_off_transverse task t (Ne.symm hpar) (hf t hr) (t.future_on_line hhit)
    · exact child_own_anchor_outside task t hc hhit

def AnchorsKnown (seeds marks : List (Site d)) (rays : List (RayTask d)) : Prop :=
  ∀ r ∈ rays, r.anchor ∈ seeds ∨ r.anchor ∈ marks

/-- An audit archive stores the actual pending ray at every query.
The archive and all current tasks use only initial anchors or actual marks. -/
structure Registered (seeds : List (Site d)) (s : SearchState d) (past : List (RayTask d)) : Prop where
  separation : s.pending.Pairwise ParallelDisjoint
  clearParallel : ClearParallel past s.pending
  clearMarks : ClearMarks s.discoveries s.pending
  anchors : AnchorsKnown seeds s.discoveries (s.pending ++ past)

def archiveStep (s : SearchState d) (past : List (RayTask d)) : List (RayTask d) :=
  match s.pending with
  | [] => past
  | task :: _ => task :: past

/-- Additional coordinate checks only concern the initial anchors.
All other anchors are already checked by the scheduler's mark collision
test. This predicate is used on the active replay before a true answer. -/
def SeedSafe (seeds : List (Site d)) (s : SearchState d) : Prop :=
  ∀ task rest, s.pending = task :: rest →
    ∀ x ∈ seeds, task.site task.direction.1 ≠ x task.direction.1

theorem registered_step (cutoff : ℕ) (seeds : List (Site d)) (s : SearchState d)
    (past : List (RayTask d)) (b : Bool) (h : Registered seeds s past)
    (hsafe : b = true → SeedSafe seeds s) :
    Registered seeds (recordFlag cutoff s b) (archiveStep s past) := by
  cases hp : s.pending with
  | nil => simpa [recordFlag, archiveStep, hp] using h
  | cons task rest =>
    have hpast : ∀ r ∈ task :: past, r.anchor ∈ seeds ∨ r.anchor ∈ s.discoveries := by
      intro r hr
      apply h.anchors r
      rw [hp]
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ hr
    have hrest : ∀ r ∈ rest, r.anchor ∈ seeds ∨ r.anchor ∈ s.discoveries := by
      intro r hr
      apply h.anchors r
      rw [hp]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ hr)
    have hhead : task.anchor ∈ seeds ∨ task.anchor ∈ s.discoveries := hpast _ List.mem_cons_self
    have hpair := hp ▸ h.separation
    have hpar := hp ▸ h.clearParallel
    have hmarks := hp ▸ h.clearMarks
    cases b
    · by_cases hc : task.distance + 1 ≥ cutoff
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp [recordFlag, hp, hc]
        · simp [ClearParallel, recordFlag, hp, hc]
        · simp [ClearMarks, recordFlag, hp, hc]
        · simpa [AnchorsKnown, recordFlag, archiveStep, hp, hc] using hpast
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [recordFlag, hp, hc] using queue_blank_pairwise task rest hpair
        · simpa [recordFlag, archiveStep, hp, hc] using clearParallel_blank task past rest hpair hpar
        · simpa [recordFlag, hp, hc] using clearMarks_blank task s.discoveries rest hmarks
        · intro r hr
          simp only [recordFlag, hp, Bool.false_eq_true, ite_false, ite_eq_right hc, archiveStep] at hr ⊢
          rcases List.mem_append.mp hr with hr | hr
          · rcases List.mem_cons.mp hr with rfl | hr
            · exact hhead
            · exact hrest r hr
          · exact hpast r hr
    · by_cases hc : conflicts task s
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp [recordFlag, hp, hc]
        · simp [ClearParallel, recordFlag, hp, hc]
        · simp [ClearMarks, recordFlag, hp, hc]
        · simpa [AnchorsKnown, recordFlag, archiveStep, hp, hc] using hpast
      · have hm : ∀ x ∈ s.discoveries, task.site task.direction.1 ≠ x task.direction.1 := by
          intro x hx he
          exact hc (List.any_eq_true.mpr ⟨x, hx, by simpa using he.symm⟩)
        have hf : ∀ r : RayTask d, r.anchor ∈ seeds ∨ r.anchor ∈ s.discoveries →
            task.site task.direction.1 ≠ r.anchor task.direction.1 := by
          rintro r (hr | hr)
          · exact hsafe rfl task rest hp _ hr
          · exact hm _ hr
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [recordFlag, hp, hc] using queue_hit_pairwise task rest hpair (fun r hr => hf r (hrest r hr))
        · simpa [recordFlag, archiveStep, hp, hc] using clearParallel_hit task past rest hpair hpar
            (fun r hr => hf r (hpast r (List.mem_cons_of_mem _ hr)))
        · simpa [recordFlag, hp, hc] using clearMarks_hit task s.discoveries rest hpair hmarks
            (fun r hr => hf r (hrest r hr)) hm
        · intro r hr
          simp only [recordFlag, hp, ite_true, ite_eq_right hc, archiveStep] at hr ⊢
          rcases List.mem_append.mp hr with hr | hr
          · rcases List.mem_append.mp hr with hr | hr
            · exact (hrest r hr).imp_right (List.mem_append_left _)
            · exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr (child_data task r hr).1))
          · exact (hpast r hr).imp_right (List.mem_append_left _)

def midpointTask (a : Site d) (i : Fin d) (b : Bool) (depth : ℕ) : RayTask d :=
  ⟨if b then a + Port.displacement (i, true) else a, (i, b), 0, depth⟩

theorem midpointTask_future (a : Site d) (i : Fin d) (b : Bool) (depth : ℕ) :
    (midpointTask a i b depth).future = range (midpointRay a i b) := by
  ext x
  cases b <;> simp [RayTask.future, midpointTask, midpointRay]

def seedAnchors (a b : Site d) (normal : Fin d) : List (Site d) :=
  (initial a b normal 0).pending.map RayTask.anchor

theorem registered_initial {a b : Site d} {normal tangent : Fin d}
    (ht : tangent ≠ normal) (hd : a tangent ≠ b tangent) (depth : ℕ) :
    Registered (seedAnchors a b normal) (initial a b normal depth) [] := by
  refine ⟨?_, by simp [ClearParallel], by simp [ClearMarks, initial], ?_⟩
  · change [midpointTask a normal false depth, midpointTask a normal true depth,
      midpointTask b normal false depth, midpointTask b normal true depth].Pairwise ParallelDisjoint
    have hs (x : Site d) : ParallelDisjoint (midpointTask x normal false depth)
        (midpointTask x normal true depth) := by
      intro _
      rw [midpointTask_future, midpointTask_future]
      exact midpointRay_opposite_disjoint x normal
    have hw (l r : Bool) : ParallelDisjoint (midpointTask a normal l depth)
        (midpointTask b normal r depth) := by
      intro _
      rw [midpointTask_future, midpointTask_future]
      exact midpointRay_windows_disjoint ht hd l r
    simp [List.pairwise_cons, hs, hw]
  · intro t ht
    left
    have he : (initial a b normal depth).pending.map RayTask.anchor = seedAnchors a b normal := rfl
    rw [← he]
    exact List.mem_map_of_mem (by simpa using ht)

def replayArchive (cutoff : ℕ) (s : SearchState d) (past : List (RayTask d)) :
    List Bool → List (RayTask d)
  | [] => past
  | bit :: h => replayArchive cutoff (recordFlag cutoff s bit) (archiveStep s past) h

/-- The seed checks apply only immediately before a true answer. -/
def SeedSafeHistory (cutoff : ℕ) (seeds : List (Site d)) (s : SearchState d) :
    List Bool → Prop
  | [] => True
  | bit :: h =>
      (bit = true → SeedSafe seeds s) ∧ SeedSafeHistory cutoff seeds (recordFlag cutoff s bit) h

theorem registered_replay (cutoff : ℕ) (seeds : List (Site d)) (s : SearchState d)
    (past : List (RayTask d)) (h : List Bool) (hr : Registered seeds s past)
    (hs : SeedSafeHistory cutoff seeds s h) :
    Registered seeds (replay cutoff s h) (replayArchive cutoff s past h) := by
  induction h generalizing s past with
  | nil => exact hr
  | cons bit h ih => exact ih _ _ (registered_step cutoff seeds s past bit hr hs.1) hs.2

/-- Any repeated active query with a seed-safe past is transverse and
cannot be a previously discovered physical mark. -/
theorem repeated_active_transverse_blank {seeds : List (Site d)} {s : SearchState d}
    {past : List (RayTask d)} (hr : Registered seeds s past)
    {task old : RayTask d} {rest : List (RayTask d)} (hp : s.pending = task :: rest)
    (ho : old ∈ past) (he : old.site = task.site) :
    old.direction.1 ≠ task.direction.1 ∧ old.site ∉ s.discoveries := by
  have htask : task ∈ s.pending := by rw [hp]; exact List.mem_cons_self
  constructor
  · intro hd
    exact hr.clearParallel old ho task htask hd (he.symm ▸ task.site_mem_future)
  · intro hm
    exact hr.clearMarks old.site hm task htask (he.symm ▸ task.site_mem_future)

/-- The older footprint is tested at actual offsets of one active ray.
The count is bounded by the number of transverse axis-anchor labels;
neither the length of the current scan nor the old scan lengths enter. -/
theorem registered_scan_repeat_bound {seeds : List (Site d)} {s : SearchState d}
    {past : List (RayTask d)} (hr : Registered seeds s past)
    {task : RayTask d} {rest : List (RayTask d)} (hp : s.pending = task :: rest)
    (cutoff n : ℕ) (hn : task.distance + n < cutoff) :
    let oldRepeats := (Finset.range n).filter (fun j =>
      ∃ q ∈ past, q.site = query cutoff s (List.replicate j false))
    oldRepeats.card ≤ d * (seeds.length + s.discoveries.length) := by
  classical
  let site (j : ℕ) := (task.advanceBy j).site
  have hsite (j : ℕ) (hj : j < n) :
      query cutoff s (List.replicate j false) = site j := by
    unfold query
    rw [replay_blanks cutoff s task rest hp j (by omega)]
  let oldRepeats := (Finset.range n).filter (fun j => ∃ q ∈ past, q.site = site j)
  have he : (Finset.range n).filter (fun j =>
      ∃ q ∈ past, q.site = query cutoff s (List.replicate j false)) = oldRepeats := by
    apply Finset.filter_congr
    intro j hj
    rw [hsite j (Finset.mem_range.mp hj)]
  dsimp only
  rw [he]
  let inspected := oldRepeats.image site
  have hinj : Function.Injective site := by
    intro j k h
    exact Nat.add_left_cancel (raySite_injective task.anchor task.direction h)
  have hcard : inspected.card = oldRepeats.card := Finset.card_image_of_injective _ hinj
  let registered := (Finset.univ : Finset (Fin d)) ×ˢ (seeds ++ s.discoveries).toFinset
  let transverse := registered.filter fun q => q.1 ≠ task.direction.1
  have hl : ∀ x ∈ inspected, x ∈ axisLine task.direction.1 task.anchor := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact raySite_mem_axisLine _ _ _
  have ht : ∀ x ∈ inspected, ∃ q ∈ transverse, x ∈ axisLine q.1 q.2 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, hqj⟩ := (Finset.mem_filter.mp hj).2
    have htask : task ∈ s.pending := by rw [hp]; exact List.mem_cons_self
    have hf : site j ∈ task.future := ⟨task.distance + j, Nat.le_add_right _ _, rfl⟩
    have hd : q.direction.1 ≠ task.direction.1 := fun hh =>
      hr.clearParallel q hq task htask hh (hqj.symm ▸ hf)
    have ha : q.anchor ∈ (seeds ++ s.discoveries).toFinset := by
      exact List.mem_toFinset.mpr (List.mem_append.mpr (hr.anchors q (List.mem_append_right _ hq)))
    refine ⟨(q.direction.1, q.anchor), Finset.mem_filter.mpr ⟨?_, hd⟩, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩
    · rw [← hqj]
      exact raySite_mem_axisLine _ _ _
  rw [← hcard]
  calc
    _ ≤ transverse.card :=
      transverse_loss_bound transverse task.direction.1 task.anchor Prod.fst Prod.snd
        (fun q hq => Ne.symm (Finset.mem_filter.mp hq).2) inspected hl ht
    _ ≤ registered.card := Finset.card_filter_le _ _
    _ ≤ _ := by
      simp only [registered, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left d ((List.toFinset_card_le (l := seeds ++ s.discoveries)).trans_eq
        List.length_append)

/-- Two distinct blank offsets on the active task are distinct physical
sites. Thus repeats internal to a single active scan need no charge. -/
theorem query_blanks_injective (cutoff : ℕ) (s : SearchState d) (task : RayTask d)
    (rest : List (RayTask d)) (hp : s.pending = task :: rest) {a b : ℕ}
    (ha : task.distance + a < cutoff) (hb : task.distance + b < cutoff)
    (h : query cutoff s (List.replicate a false) = query cutoff s (List.replicate b false)) :
    a = b := by
  unfold query at h
  rw [replay_blanks cutoff s task rest hp a ha, replay_blanks cutoff s task rest hp b hb] at h
  exact Nat.add_left_cancel (raySite_injective task.anchor task.direction h)

end LorentzMirror.Affine.Raw
