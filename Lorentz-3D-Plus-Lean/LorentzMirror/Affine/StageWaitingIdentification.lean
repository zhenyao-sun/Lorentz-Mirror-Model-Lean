import LorentzMirror.Affine.StageRootOrder
import LorentzMirror.Affine.StageChildEdges
import LorentzMirror.Affine.IdealStageCoupling

open scoped Classical

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

private theorem firstTrue_or_allBlank (flags : List Bool) :
    (∃ n tail, flags = List.replicate n false ++ true :: tail) ∨
      flags = List.replicate flags.length false := by
  induction flags with
  | nil => exact Or.inr rfl
  | cons b tail ih =>
    cases b
    · rcases ih with ⟨n,q,h⟩ | h
      · exact Or.inl ⟨n+1,q,by rw [List.replicate_succ, List.cons_append, ← h]⟩
      · exact Or.inr (by rw [List.length_cons, List.replicate_succ, ← h])
    · exact Or.inl ⟨0,tail,rfl⟩

private theorem successfulBlank_bound (cutoff : ℕ) (s : SearchState d) (t : RayTask d)
    (rest : List (RayTask d)) (hp : s.pending = t :: rest) (n : ℕ)
    (hstart : t.distance < cutoff)
    (hgood : (replay cutoff s (List.replicate n false)).failed = false) :
    t.distance + n < cutoff := by
  induction n generalizing s t with
  | zero => simpa using hstart
  | succ n ih =>
    change (replay cutoff (recordFlag cutoff s false) (List.replicate n false)).failed = false at hgood
    by_cases hb : t.distance + 1 ≥ cutoff
    · exact (Bool.false_ne_true (hgood.symm.trans (replay_failed_sticky cutoff _ _
        (by simp [recordFlag, hp, hb])))).elim
    · have hpend : (recordFlag cutoff s false).pending = t.advance :: rest := by
        simp [recordFlag, hp, hb]
      have h := ih _ t.advance hpend (by simpa [RayTask.advance] using Nat.lt_of_not_ge hb) hgood
      simp only [RayTask.advance] at h
      omega

private theorem acceptedRays_blanks (cutoff : ℕ) (s : SearchState d) (n : ℕ) :
    acceptedRays cutoff s (List.replicate n false) = [] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases hp : s.pending <;> simp [List.replicate_succ, acceptedRays, hp, ih]

/-- Flags retained in a completed report are the corresponding initial
values of the adaptive answer tape. No assumptions are made about the
unused suffix. -/
def TapePrefix (flags : List Bool) (f : ℕ → Bool) : Prop :=
  ∀ i (h : i < flags.length), f i = flags[i]

private theorem tapePrefix_split {flags tail : List Bool} {f : ℕ → Bool} {n : ℕ}
    (he : flags = List.replicate n false ++ true :: tail) (hf : TapePrefix flags f) :
    f ∈ successAt n ∧ TapePrefix tail (fun j => f (n+1+j)) := by
  subst flags
  constructor
  · constructor
    · have hh := hf n (by simp)
      simpa [List.getElem_append_right] using hh
    · intro i hi
      have hh := hf i (by simp; omega)
      have hlt : i < (List.replicate n false).length := by simpa using hi
      rw [List.getElem_append_left hlt] at hh
      simpa using hh
  · intro i hi
    have hh := hf (n+1+i) (by simp; omega)
    rw [List.getElem_append_right (by simp; omega)] at hh
    have hidx : n+1+i - (List.replicate n false).length = i+1 := by simp; omega
    simpa only [hidx,List.getElem_cons_succ] using hh

/-- Birth distances at a stage boundary. The midpoint roots start at
distance zero and marked-root scans at distance one; every later child
starts at one regardless of its axis or direction. -/
def queueBirthDistances (offset : ℕ) (tasks : List (RayTask d)) (rays : List (ForestRay d)) : Prop :=
  List.Forall₂ (fun t r => t.distance = if r.parent = none then offset else 1) tasks rays

private theorem queueBirthDistances_append (offset : ℕ)
    {xs ys : List (RayTask d)} {as bs : List (ForestRay d)}
    (h : queueBirthDistances offset xs as) (k : queueBirthDistances offset ys bs) :
    queueBirthDistances offset (xs ++ ys) (as ++ bs) := by
  unfold queueBirthDistances at *
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

private theorem queueBirthDistances_children (offset : ℕ) (t : RayTask d) (r : ForestRay d)
    (hb : t.forestRay r.parent = r) (k : ℕ) :
    queueBirthDistances offset t.children (r.children k) := by
  have he := t.forestRay_children k r.parent
  rw [hb] at he
  rw [← he]
  unfold queueBirthDistances
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro i hi hj
  have ht := child_distance t (t.children.get ⟨i,hi⟩) (List.get_mem _ _)
  simpa [RayTask.forestRay] using ht

/-- Align stage hits and the actual consecutive geometric waiting-prefix
coordinates, accounting for the offset of the original birth queue. -/
def StageDistances (offset : ℕ) : (tasks : List (RayTask d)) →
    (rays : List (ForestRay d)) → (ℕ → Bool) → Prop
  | [], [], _ => True
  | t::ts, r::rs, f =>
    t.distance = (if r.parent = none then offset else 1) + firstSuccess f ∧
      StageDistances offset ts rs (splitWait f).2
  | _, _, _ => False

theorem StageDistances.get {offset : ℕ} {tasks : List (RayTask d)} {rays : List (ForestRay d)}
    {f : ℕ → Bool} (h : StageDistances offset tasks rays f)
    (i : Fin rays.length) (hi : i.val < tasks.length) :
    tasks[i.val].distance = (if rays[i.val].parent = none then offset else 1) +
      waitingPrefix rays.length f i := by
  induction tasks generalizing rays f with
  | nil => simp at hi
  | cons t ts ih =>
    cases rays with
    | nil => exact Fin.elim0 i
    | cons r rs =>
      obtain ⟨hd,ht⟩ := h
      cases i using Fin.cases with
      | zero => exact hd
      | succ k => exact ih ht k (by simpa using hi)

private theorem acceptedRays_empty_queue (cutoff : ℕ) (s : SearchState d)
    (hp : s.pending = []) (flags : List Bool) : acceptedRays cutoff s flags = [] := by
  induction flags with
  | nil => rfl
  | cons b bs ih => simpa [acceptedRays, recordFlag, hp] using ih

/-- In the successful replay, the whole numbered prefix of ideal waits
is read on the physical queue in the same order, including after the
first queue branches. The first-success parser only uses inspected
bits, so arbitrary dummy flags after the queue empties do not enter. -/
theorem completed_stage_distances (cutoff offset : ℕ) (hc : 1 < cutoff) (hoff : offset < cutoff)
    (flags : List Bool) (s : SearchState d) (rays : List (ForestRay d)) (f : ℕ → Bool)
    (hf : TapePrefix flags f) (h : CompleteFlags cutoff s flags)
    (ha : BirthQueueAlignment s.pending rays) (hd : queueBirthDistances offset s.pending rays) :
    StageDistances offset (acceptedRays cutoff s flags) (forestPlan s.discoveries.length rays) f := by
  induction hlen : flags.length using Nat.strong_induction_on generalizing flags s rays f with
  | h len ih =>
    cases hp : s.pending with
    | nil =>
      have hempty := acceptedRays_empty_queue cutoff s hp flags
      rw [hp] at ha
      cases ha
      rw [hempty, forestPlan]
      trivial
    | cons task rest =>
      rw [hp] at ha hd
      cases ha with
      | cons hb ht =>
        cases hd with
        | cons hd htail =>
          rename_i ray rays
          have hstart : task.distance < cutoff := by rw [hd]; split <;> assumption
          rcases firstTrue_or_allBlank flags with ⟨n,tail,he⟩ | he
          · have hbits := tapePrefix_split he hf
            have hshift := (successAt_firstSuccess hbits.1)
            have hgood : (replay cutoff s (List.replicate n false)).failed = false := by
              by_contra hh
              have hbad : (replay cutoff s (List.replicate n false)).failed = true := Bool.eq_true_of_not_eq_false hh
              have hf' := h.2
              rw [he, replay_append] at hf'
              exact Bool.false_ne_true (hf'.symm.trans (replay_failed_sticky cutoff _ _ hbad))
            have hn := successfulBlank_bound cutoff s task rest hp n hstart hgood
            let step := task.advanceBy n
            let base := {s with pending := step :: rest}
            have hbase : replay cutoff s (List.replicate n false) = base := replay_blanks cutoff s task rest hp n hn
            have hrest : CompleteFlags cutoff (recordFlag cutoff base true) tail := by
              have hf' := h
              rw [he] at hf'
              rw [CompleteFlags, replay_append, hbase] at hf'
              exact hf'
            have hnoconf : ¬conflicts step base := by
              intro hh
              have hbad : (recordFlag cutoff base true).failed = true := by simp [recordFlag,base,hh]
              exact Bool.false_ne_true (hrest.2.symm.trans (replay_failed_sticky cutoff _ _ hbad))
            let next : SearchState d := ⟨rest ++ step.children,s.discoveries ++ [step.site],s.failed⟩
            have hnext : recordFlag cutoff base true = next := by simp [recordFlag, base, next, hnoconf]
            rw [hnext] at hrest
            have hb' : step.forestRay ray.parent = ray := hb
            have ha' : BirthQueueAlignment next.pending (rays ++ ray.children s.discoveries.length) :=
              BirthQueueAlignment.append ht (BirthQueueAlignment.children _ hb')
            have hd' : queueBirthDistances offset next.pending (rays ++ ray.children s.discoveries.length) :=
              queueBirthDistances_append offset htail (queueBirthDistances_children offset step ray hb' _)
            have htailwait : TapePrefix tail (splitWait f).2 := by simpa only [splitWait,hshift] using hbits.2
            have hlt : tail.length < len := by rw [← hlen, he]; simp; omega
            have he' := ih tail.length hlt tail next _ _ htailwait hrest ha' hd' rfl
            have hlen' : next.discoveries.length = s.discoveries.length + 1 := by simp [next]
            rw [hlen'] at he'
            have haccept : acceptedRays cutoff s flags = step :: acceptedRays cutoff next tail := by
              rw [he, acceptedRays_append, acceptedRays_blanks, List.nil_append, hbase]
              simp [acceptedRays,base,hnoconf,hnext]
            rw [haccept,forestPlan]
            exact ⟨by change task.distance + n = _; rw [hd,hshift], he'⟩
          · have hn : task.distance + flags.length < cutoff := by
              apply successfulBlank_bound cutoff s task rest hp flags.length hstart
              rw [← he]
              exact h.2
            have hpend := replay_blanks cutoff s task rest hp flags.length hn
            have he' := h.1
            rw [he,hpend] at he'
            cases he'

theorem completed_initial_stage_distances (cutoff offset : ℕ) (hc : 1 < cutoff) (hoff : offset < cutoff)
    (s : SearchState d) (flags : List Bool) (f : ℕ → Bool)
    (hinit : ∀ t ∈ s.pending, t.distance = offset) (hf : TapePrefix flags f)
    (h : CompleteFlags cutoff s flags) :
    StageDistances offset (acceptedRays cutoff s flags) (forestPlan s.discoveries.length s.idealRoots) f := by
  apply completed_stage_distances cutoff offset hc hoff flags s _ f hf h s.align_idealRoots
  unfold SearchState.idealRoots queueBirthDistances
  suffices ∀ tasks : List (RayTask d), (∀ t ∈ tasks, t.distance = offset) →
      List.Forall₂ (fun t r => t.distance = if r.parent = none then offset else 1)
        tasks (tasks.map fun t => t.forestRay none) from this s.pending hinit
  intro tasks ht
  induction tasks with
  | nil => exact .nil
  | cons t ts ih =>
    exact .cons (by simpa [RayTask.forestRay] using ht t (by simp))
      (ih (fun u hu => ht u (List.mem_cons_of_mem _ hu)))

/-- The wait coordinate used by the ideal law is the same numbered
coordinate that sets the observed physical flight length. -/
theorem completedStage_geometric_distance (cutoff offset : ℕ) (hc : 1 < cutoff) (hoff : offset < cutoff)
    (s : SearchState d) (field : Site d ⊕ ℕ → Bool) (n : ℕ)
    (hinit : ∀ t ∈ s.pending, t.distance = offset)
    (h : CompleteFlags cutoff s (Adaptive.history (query cutoff s) field n))
    (i : StageScans s) :
    (acceptedStageTask cutoff s (Adaptive.history (query cutoff s) field n) h i).distance =
      (if (stageRay s i).parent = none then offset else 1) +
      waitingPrefix (forestPlan s.discoveries.length s.idealRoots).length
        (Adaptive.answer (query cutoff s) field) i := by
  let flags := Adaptive.history (query cutoff s) field n
  have hf : TapePrefix flags (Adaptive.answer (query cutoff s) field) := by
    intro j hj
    exact (Adaptive.history_get (query cutoff s) field (by simpa [flags] using hj)).symm
  have hh := completed_initial_stage_distances cutoff offset hc hoff s flags _ hinit hf h
  exact hh.get i ((List.Forall₂.length_eq (completed_initial_linked cutoff flags s h).alignment).symm ▸ i.isLt)

theorem markedStage_geometric_distance (cutoff : ℕ) (hc : 1 < cutoff)
    (root : Site d) (K : ℕ) (field : Site d ⊕ ℕ → Bool) (n : ℕ)
    (h : CompleteFlags cutoff (initialMarked root K)
      (Adaptive.history (query cutoff (initialMarked root K)) field n))
    (i : StageScans (initialMarked root K)) :
    (acceptedStageTask cutoff (initialMarked root K) _ h i).distance =
      waitingPrefix _ (Adaptive.answer (query cutoff (initialMarked root K)) field) i + 1 := by
  have he := completedStage_geometric_distance cutoff 1 hc hc (initialMarked root K) field n
    (fun _ ht => (initialMarked_task_data root K ht).2.1) h i
  simpa [Nat.add_comm] using he

theorem midpointStage_geometric_distance (cutoff : ℕ) (hc : 1 < cutoff)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (field : Site d ⊕ ℕ → Bool) (n : ℕ)
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K)
      (Adaptive.history (query cutoff (initial lo₁ lo₂ normal K)) field n))
    (i : StageScans (initial lo₁ lo₂ normal K)) :
    (acceptedStageTask cutoff (initial lo₁ lo₂ normal K) _ h i).distance =
      waitingPrefix _ (Adaptive.answer (query cutoff (initial lo₁ lo₂ normal K)) field) i +
        if (stageRay (initial lo₁ lo₂ normal K) i).parent = none then 0 else 1 := by
  have he := completedStage_geometric_distance cutoff 0 hc (Nat.zero_lt_of_lt hc)
    (initial lo₁ lo₂ normal K) field n (fun _ ht => (initial_task_data lo₁ lo₂ normal K ht).2) h i
  rw [Nat.add_comm] at he
  exact he

end LorentzMirror.Affine.Raw
