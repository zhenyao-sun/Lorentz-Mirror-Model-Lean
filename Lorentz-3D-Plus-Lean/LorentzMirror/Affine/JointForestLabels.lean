import LorentzMirror.Affine.MarkedRootExploration
import LorentzMirror.Affine.JointWindowLaw
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Forall2

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- The data that determine the order and genealogy of ideal discoveries.
Each accepted scan is labelled by its position in the breadth-first plan. -/
structure ForestRay (d : ℕ) where
  direction : Port d
  depth : ℕ
  parent : Option ℕ

def ForestRay.children (stage : ℕ) (ray : ForestRay d) : List (ForestRay d) :=
  match ray.depth with
  | 0 => []
  | n + 1 => ((ports d).filter (fun v => v != ray.direction.opposite)).map
      fun v => ⟨v, n, some stage⟩

def RayTask.forestRay (task : RayTask d) (parent : Option ℕ) : ForestRay d :=
  ⟨task.direction, task.depth, parent⟩

theorem RayTask.forestRay_children (stage : ℕ) (task : RayTask d) (parent : Option ℕ) :
    task.children.map (fun child => child.forestRay (some stage)) =
      (task.forestRay parent).children stage := by
  cases hd : task.depth <;>
    simp [RayTask.children, ForestRay.children, RayTask.forestRay, hd, Function.comp_def]

def forestBudget (rays : List (ForestRay d)) : ℕ :=
  (rays.map fun ray => searchBudget d ray.depth).sum

theorem ForestRay.children_budget (stage : ℕ) (ray : ForestRay d) :
    forestBudget (ray.children stage) + 1 ≤ searchBudget d ray.depth := by
  let task : RayTask d := ⟨0, ray.direction, 0, ray.depth⟩
  have he : task.forestRay ray.parent = ray := by cases ray; rfl
  rw [← he, ← RayTask.forestRay_children]
  simpa [forestBudget, pendingBudget, RayTask.forestRay, Function.comp_def] using task.children_budget

/-- The deterministic queue of ideal port and parent labels, with no lattice
positions, mark distances, matchings, or path coins in its definition. -/
def forestPlan (stage : ℕ) (rays : List (ForestRay d)) : List (ForestRay d) :=
  match rays with
  | [] => []
  | head :: tail => head :: forestPlan (stage + 1) (tail ++ head.children stage)
termination_by forestBudget rays
decreasing_by
  have h := head.children_budget stage
  simp only [forestBudget, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at *
  omega

def BirthQueueAlignment (tasks : List (RayTask d)) (rays : List (ForestRay d)) : Prop :=
  List.Forall₂ (fun task ray => task.forestRay ray.parent = ray) tasks rays

theorem BirthQueueAlignment.children (stage : ℕ) {task : RayTask d} {ray : ForestRay d}
    (h : task.forestRay ray.parent = ray) :
    BirthQueueAlignment task.children (ray.children stage) := by
  have he := task.forestRay_children stage ray.parent
  rw [h] at he
  rw [← he]
  unfold BirthQueueAlignment
  induction task.children with
  | nil => exact .nil
  | cons child rest ih => exact .cons rfl ih

theorem BirthQueueAlignment.append {tasks more : List (RayTask d)} {rays extra : List (ForestRay d)}
    (h : BirthQueueAlignment tasks rays) (k : BirthQueueAlignment more extra) :
    BirthQueueAlignment (tasks ++ more) (rays ++ extra) := by
  unfold BirthQueueAlignment at *
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

/-- Actual accepted scan tasks, with their distances after all blank queries.
This reads the same flags and tests the same conflicts as the raw scheduler. -/
def acceptedRays (cutoff : ℕ) (s : SearchState d) : List Bool → List (RayTask d)
  | [] => []
  | bit :: flags =>
    let tail := acceptedRays cutoff (recordFlag cutoff s bit) flags
    match s.pending with
    | [] => tail
    | task :: _ => if bit && !conflicts task s then task :: tail else tail

theorem replay_discoveries_eq_acceptedRays (cutoff : ℕ) (s : SearchState d) (flags : List Bool) :
    (replay cutoff s flags).discoveries = s.discoveries ++ (acceptedRays cutoff s flags).map RayTask.site := by
  induction flags generalizing s with
  | nil => simp [replay, acceptedRays]
  | cons bit flags ih =>
    change (replay cutoff (recordFlag cutoff s bit) flags).discoveries = _
    rw [ih]
    cases hp : s.pending with
    | nil => simp [recordFlag, acceptedRays, hp]
    | cons task rest =>
      cases bit
      · by_cases ht : task.distance + 1 ≥ cutoff <;> simp [recordFlag, acceptedRays, hp, ht]
      · by_cases ht : conflicts task s <;> simp [recordFlag, acceptedRays, hp, ht]

theorem acceptedRays_append (cutoff : ℕ) (s : SearchState d) (base rest : List Bool) :
    acceptedRays cutoff s (base ++ rest) =
      acceptedRays cutoff s base ++ acceptedRays cutoff (replay cutoff s base) rest := by
  induction base generalizing s with
  | nil => rfl
  | cons b base ih =>
    have hr : replay cutoff s (b :: base) = replay cutoff (recordFlag cutoff s b) base := rfl
    simp only [List.cons_append, acceptedRays, ih, hr]
    cases hp : s.pending with
    | nil => simp
    | cons t tail =>
      by_cases h : b && !conflicts t s <;> simp [h]

theorem mem_acceptedRays_iff (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (task : RayTask d) : task ∈ acceptedRays cutoff s flags ↔ AcceptedRay cutoff s flags task := by
  constructor
  · induction flags generalizing s with
    | nil => simp [acceptedRays]
    | cons b tail ih =>
      intro ht
      have hl (hh : task ∈ acceptedRays cutoff (recordFlag cutoff s b) tail) :
          AcceptedRay cutoff s (b :: tail) task := by
        obtain ⟨base, rest, todo, he, hp, hc⟩ := ih _ hh
        exact ⟨b :: base, rest, todo, congrArg (List.cons b) he, hp, hc⟩
      rw [acceptedRays] at ht
      split at ht
      · exact hl ht
      · rename_i t todo hp
        by_cases h : b && !conflicts t s
        · simp only [h, ite_true, List.mem_cons] at ht
          rcases ht with rfl | ht
          · have hb : b = true := by cases b <;> simp_all
            have hc : ¬conflicts task s := by
              simpa [hb] using h
            exact ⟨[], tail, todo, by simp [hb], hp, hc⟩
          · exact hl ht
        · exact hl (by simpa [h] using ht)
  · rintro ⟨base, rest, todo, rfl, hp, hc⟩
    rw [show base ++ [true] ++ rest = base ++ true :: rest by simp, acceptedRays_append]
    apply List.mem_append_right
    simp [acceptedRays, hp, hc]

/-- Successful physical scans follow the ideal breadth-first labels in order,
including every parent and departure direction. Both face-root pairs occupy
one queue, so they use one plan of distinct stage indices. -/
theorem completed_replay_forest (cutoff : ℕ) (flags : List Bool)
    (s : SearchState d) (rays : List (ForestRay d)) (h : BirthQueueAlignment s.pending rays)
    (hc : (replay cutoff s flags).pending = [])
    (hf : (replay cutoff s flags).failed = false) :
    BirthQueueAlignment (acceptedRays cutoff s flags) (forestPlan s.discoveries.length rays) := by
  induction flags generalizing s rays with
  | nil =>
    have hc' : s.pending = [] := hc
    rw [hc'] at h
    cases h
    rw [acceptedRays, forestPlan]
    exact .nil
  | cons bit flags ih =>
    change (replay cutoff (recordFlag cutoff s bit) flags).pending = [] at hc
    change (replay cutoff (recordFlag cutoff s bit) flags).failed = false at hf
    cases hp : s.pending with
    | nil =>
      rw [hp] at h
      cases h
      have hh : BirthQueueAlignment (recordFlag cutoff s bit).pending [] := by
        rw [show (recordFlag cutoff s bit).pending = [] by simp [recordFlag, hp]]
        exact .nil
      simpa [acceptedRays, recordFlag, hp] using ih (recordFlag cutoff s bit) [] hh hc hf
    | cons task tail =>
      rw [hp] at h
      cases h with
      | cons hh ht =>
        rename_i ray rays
        cases bit
        · by_cases htout : task.distance + 1 ≥ cutoff
          · exact (Bool.false_ne_true (hf.symm.trans (replay_failed_sticky cutoff _ flags
              (by simp [recordFlag, hp, htout])))).elim
          · have hn : BirthQueueAlignment (recordFlag cutoff s false).pending (ray :: rays) := by
              rw [show (recordFlag cutoff s false).pending = task.advance :: tail by simp [recordFlag, hp, htout]]
              exact .cons hh ht
            simpa [acceptedRays, recordFlag, hp, htout] using
              ih (recordFlag cutoff s false) (ray :: rays) hn hc hf
        · by_cases hconf : conflicts task s
          · exact (Bool.false_ne_true (hf.symm.trans (replay_failed_sticky cutoff _ flags
              (by simp [recordFlag, hp, hconf])))).elim
          · let next := recordFlag cutoff s true
            have hn : BirthQueueAlignment next.pending (rays ++ ray.children s.discoveries.length) := by
              rw [show next.pending = tail ++ task.children by simp [next, recordFlag, hp, hconf]]
              exact BirthQueueAlignment.append ht (BirthQueueAlignment.children _ hh)
            have hresult := ih next _ hn hc hf
            have hlen : next.discoveries.length = s.discoveries.length + 1 := by
              simp [next, recordFlag, hp, hconf]
            rw [hlen] at hresult
            rw [forestPlan]
            have halign : BirthQueueAlignment (task :: acceptedRays cutoff next flags)
                (ray :: forestPlan (s.discoveries.length + 1) (rays ++ ray.children s.discoveries.length)) :=
              .cons hh hresult
            simpa [acceptedRays, hp, hconf, next] using halign

theorem recordFlag_discoveries_nodup (cutoff : ℕ) (s : SearchState d) (bit : Bool)
    (h : s.discoveries.Nodup) : (recordFlag cutoff s bit).discoveries.Nodup := by
  cases hp : s.pending with
  | nil => simpa [recordFlag, hp] using h
  | cons task tail =>
    cases bit
    · by_cases ht : task.distance + 1 ≥ cutoff <;> simpa [recordFlag, hp, ht] using h
    · by_cases hc : conflicts task s
      · simpa [recordFlag, hp, hc] using h
      · simp only [recordFlag, hp, ite_true, hc, Bool.false_eq_true, ite_false, List.nodup_append,
          List.nodup_singleton]
        refine ⟨h, trivial, ?_⟩
        intro x hx y hy hxy
        have hy' : y = task.site := List.mem_singleton.mp hy
        subst y
        subst x
        exact hc (List.any_eq_true.mpr ⟨task.site, hx, by simp⟩)

theorem replay_discoveries_nodup (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (h : s.discoveries.Nodup) : (replay cutoff s flags).discoveries.Nodup := by
  induction flags generalizing s with
  | nil => exact h
  | cons bit tail ih => exact ih (recordFlag cutoff s bit) (recordFlag_discoveries_nodup _ _ _ h)


def SearchState.idealRoots (s : SearchState d) : List (ForestRay d) :=
  s.pending.map fun task => task.forestRay none

theorem SearchState.align_idealRoots (s : SearchState d) :
    BirthQueueAlignment s.pending s.idealRoots := by
  unfold SearchState.idealRoots BirthQueueAlignment
  induction s.pending with
  | nil => exact .nil
  | cons head tail ih => exact .cons rfl ih

theorem midpoint_idealRoots (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) :
    (initial lo₁ lo₂ normal K).idealRoots =
      [⟨(normal, false), K, none⟩, ⟨(normal, true), K, none⟩,
       ⟨(normal, false), K, none⟩, ⟨(normal, true), K, none⟩] := rfl

theorem marked_idealRoots (root : Site d) (K : ℕ) :
    (initialMarked root K).idealRoots = (ports d).map fun v => ⟨v, K, none⟩ := by
  simp [SearchState.idealRoots, initialMarked, RayTask.forestRay, Function.comp_def]

def SearchState.idealSize (s : SearchState d) : ℕ :=
  s.discoveries.length + (forestPlan s.discoveries.length s.idealRoots).length

def CompleteFlags (cutoff : ℕ) (s : SearchState d) (flags : List Bool) : Prop :=
  (replay cutoff s flags).pending = [] ∧ (replay cutoff s flags).failed = false

theorem CompleteFlags.idealSize {cutoff : ℕ} {s : SearchState d} {flags : List Bool}
    (h : CompleteFlags cutoff s flags) :
    (replay cutoff s flags).discoveries.length = s.idealSize := by
  have ha := completed_replay_forest cutoff flags s s.idealRoots s.align_idealRoots h.1 h.2
  simp [replay_discoveries_eq_acceptedRays, SearchState.idealSize,
    (List.Forall₂.length_eq ha)]

/-- Stage coordinates of the common ideal matching field. The already
marked bulk root has label zero; all later labels follow discovery order.
The midpoint start has no extra root. -/
def forestSite (cutoff : ℕ) (s : SearchState d) (flags : List Bool) (l : Fin s.idealSize) : Site d :=
  (replay cutoff s flags).discoveries[l.val]?.getD 0

theorem forestSite_on_complete {cutoff : ℕ} {s : SearchState d} {flags : List Bool}
    (h : CompleteFlags cutoff s flags) (l : Fin s.idealSize) :
    forestSite cutoff s flags l = (replay cutoff s flags).discoveries[l.val]'(h.idealSize.symm ▸ l.isLt) := by
  have hl : l.val < (replay cutoff s flags).discoveries.length := h.idealSize.symm ▸ l.isLt
  simp [forestSite, List.getElem?_eq_getElem hl]

theorem forestSite_injective (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags) :
    Function.Injective (forestSite cutoff s flags) := by
  intro i j hij
  rw [forestSite_on_complete h, forestSite_on_complete h] at hij
  have he := (replay_discoveries_nodup cutoff s flags hs).injective_get hij
  exact Fin.ext (congrArg (fun a => a.val) he)

open MeasureTheory Set

/-- Share the actual fresh matchings with the entire ideal breadth-first
forest on successful replay. In the same product law all stage matchings
are fresh, independent of the flag information and of one another. -/
theorem replayForest_matching_law {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (cutoff : ℕ) (s : SearchState d) (hs : s.discoveries.Nodup)
    (report : X → List Bool) [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]
    (hr : Measurable report) :
    let good : Set X := {x | CompleteFlags cutoff s (report x)}
    let pick := fun x => forestSite cutoff s (report x)
    let src := (Measure.infinitePi (fun _ : Site d => uniformMatching d)).prod
      (Measure.pi (fun _ : Fin s.idealSize => uniformMatching d))
    MeasurePreserving (fun z : X × ((Site d → Matching d) × (Fin s.idealSize → Matching d)) =>
      (z.1, shareSeeds good pick z.1 z.2)) (μ.prod src)
      (μ.prod (Measure.pi fun _ : Fin s.idealSize => uniformMatching d)) := by
  apply shareSeeds_preserves_joint_law
  · exact hr (.of_discrete : MeasurableSet {f : List Bool | CompleteFlags cutoff s f})
  · intro l
    exact (measurable_of_countable (fun f : List Bool => forestSite cutoff s f l)).comp hr
  · exact fun x hx => forestSite_injective cutoff s (report x) hs hx

/-- The shared matching at every successful stage, including the booked
marked root when present, is the actual realized physical matching. -/
theorem forestMatching_eq_physical (cutoff : ℕ) (s : SearchState d)
    (report : List Bool) (h : CompleteFlags cutoff s report)
    (mark : Site d → Bool) (hroot : ∀ x ∈ s.discoveries, mark x = true)
    (hreport : PhysicalReport (query cutoff s) mark report)
    (latent : Site d → Matching d) (fresh : Fin s.idealSize → Matching d) (l : Fin s.idealSize) :
    shareSeeds ({f : List Bool | CompleteFlags cutoff s f}) (forestSite cutoff s)
      report (latent, fresh) l =
      (realizeMarkedSite (mark (forestSite cutoff s report l), latent (forestSite cutoff s report l))).2 := by
  classical
  have hm : mark (forestSite cutoff s report l) = true := by
    apply physical_report_discoveries_marked cutoff s mark report hroot hreport
    rw [forestSite_on_complete h l]
    exact List.getElem_mem _
  exact (ite_eq_left h).trans (by simp [realizeMarkedSite, hm])

end LorentzMirror.Affine.Raw
