import LorentzMirror.Affine.AdaptiveQueries
import LorentzMirror.Affine.RawGeometry

open scoped BigOperators

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- A pending half-line search. Initial midpoint searches start at distance
zero. Searches born at a discovered mark start at distance one. -/
structure RayTask (d : ℕ) where
  anchor : Site d
  direction : Port d
  distance : ℕ
  depth : ℕ

def RayTask.site (task : RayTask d) : Site d :=
  raySite task.anchor task.direction task.distance

def RayTask.advance (task : RayTask d) : RayTask d :=
  {task with distance := task.distance + 1}

structure SearchState (d : ℕ) where
  pending : List (RayTask d)
  discoveries : List (Site d)
  failed : Bool

/-- The four initial searches are queued before any offspring of a hit.
No pairings or physical path signs occur in this state. -/
def initial (lower₁ lower₂ : Site d) (normal : Fin d) (depth : ℕ) : SearchState d where
  pending :=
    [⟨lower₁, (normal, false), 0, depth⟩,
     ⟨lower₁ + Port.displacement (normal, true), (normal, true), 0, depth⟩,
     ⟨lower₂, (normal, false), 0, depth⟩,
     ⟨lower₂ + Port.displacement (normal, true), (normal, true), 0, depth⟩]
  discoveries := []
  failed := false

def ports (d : ℕ) : List (Port d) :=
  (List.ofFn (fun i : Fin d => i)).flatMap fun i => [(i, false), (i, true)]

/-- New transverse lines and the unique forward continuation are put
after the existing pending searches. The incoming port is excluded. -/
def RayTask.children (task : RayTask d) : List (RayTask d) :=
  match task.depth with
  | 0 => []
  | n + 1 => ((ports d).filter (fun v => v != task.direction.opposite)).map
      fun v => ⟨task.site, v, 1, n⟩

/-- A discovery must have a new moving coordinate among previous
discoveries. Rejection stops the exploration before any matching is read. -/
def conflicts (task : RayTask d) (s : SearchState d) : Bool :=
  s.discoveries.any fun x => x task.direction.1 == task.site task.direction.1

def recordFlag (cutoff : ℕ) (s : SearchState d) (bit : Bool) : SearchState d :=
  match s.pending with
  | [] => s
  | task :: rest =>
    if bit then
      if conflicts task s then ⟨[], s.discoveries, true⟩
      else ⟨rest ++ task.children, s.discoveries ++ [task.site], s.failed⟩
    else if task.distance + 1 ≥ cutoff then ⟨[], s.discoveries, true⟩
    else {s with pending := task.advance :: rest}

/-- Replay the geometric scheduler using only the supplied mark flags. -/
def replay (cutoff : ℕ) (start : SearchState d) (flags : List Bool) : SearchState d :=
  flags.foldl (recordFlag cutoff) start

/-- The raw lattice query read by the adaptive flag procedure. The value
on an empty queue is a dummy site and its answer never enters the state. -/
def query (cutoff : ℕ) (start : SearchState d) : Adaptive.Query (Site d) :=
  fun flags => match (replay cutoff start flags).pending with
    | [] => 0
    | task :: _ => task.site

def searchBudget (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + (2 * d) * searchBudget d n

def pendingBudget (tasks : List (RayTask d)) : ℕ :=
  (tasks.map fun task => searchBudget d task.depth).sum

@[simp] theorem pendingBudget_nil : pendingBudget ([] : List (RayTask d)) = 0 := rfl

@[simp] theorem pendingBudget_cons (task : RayTask d) (rest : List (RayTask d)) :
    pendingBudget (task :: rest) = searchBudget d task.depth + pendingBudget rest := rfl

@[simp] theorem pendingBudget_append (a b : List (RayTask d)) :
    pendingBudget (a ++ b) = pendingBudget a + pendingBudget b := by
  simp [pendingBudget]

theorem RayTask.children_budget (task : RayTask d) :
    pendingBudget task.children + 1 ≤ searchBudget d task.depth := by
  classical
  cases h : task.depth with
  | zero => simp [RayTask.children, h, searchBudget, pendingBudget]
  | succ n =>
    simp only [RayTask.children, h, pendingBudget, List.map_map, Function.comp_def,
      searchBudget]
    have hc := List.length_filter_le (p := fun v : Port d => v != task.direction.opposite) (ports d)
    have he : (ports d).length = 2 * d := by
      simp [ports, List.length_flatMap, Nat.mul_comm, Function.comp_def, List.ofFn_const]
    rw [he] at hc
    rw [List.map_const', List.sum_replicate_nat]
    have hm := Nat.mul_le_mul_right (searchBudget d n) hc
    omega

/-- The scheduler spends at most one unit of its branching budget per
accepted discovery. Blank answers leave it unchanged. -/
theorem recordFlag_budget (cutoff : ℕ) (s : SearchState d) (bit : Bool) :
    (recordFlag cutoff s bit).discoveries.length + pendingBudget (recordFlag cutoff s bit).pending ≤
      s.discoveries.length + pendingBudget s.pending := by
  unfold recordFlag
  split
  · exact le_rfl
  · rename_i task rest h
    rw [h, pendingBudget_cons]
    by_cases hb : bit
    · rw [ite_eq_left hb]
      by_cases hf : conflicts task s
      · simp [hf, pendingBudget]
      · simp only [ite_eq_right hf, List.length_append, List.length_singleton, pendingBudget_append]
        have he := task.children_budget
        omega
    · rw [ite_eq_right hb]
      split
      · simp [pendingBudget]
      · simp only [pendingBudget_cons, RayTask.advance]
        exact le_rfl

theorem replay_budget (cutoff : ℕ) (start : SearchState d) (flags : List Bool) :
    (replay cutoff start flags).discoveries.length + pendingBudget (replay cutoff start flags).pending ≤
      start.discoveries.length + pendingBudget start.pending := by
  induction flags generalizing start with
  | nil => exact le_rfl
  | cons bit rest ih =>
    exact (ih (recordFlag cutoff start bit)).trans (recordFlag_budget cutoff start bit)

/-- The two-window raw exploration finds at most the four rooted search
budgets, before any matching is exposed. The bound is deterministic in the
full adaptive flag transcript. -/
theorem two_window_discovery_bound (cutoff : ℕ) (lower₁ lower₂ : Site d) (normal : Fin d)
    (depth : ℕ) (flags : List Bool) :
    (replay cutoff (initial lower₁ lower₂ normal depth) flags).discoveries.length ≤
      4 * searchBudget d depth := by
  have h := replay_budget cutoff (initial lower₁ lower₂ normal depth) flags
  have hb : pendingBudget (initial lower₁ lower₂ normal depth).pending =
      4 * searchBudget d depth := by
    simp only [initial, pendingBudget_cons, pendingBudget_nil, add_zero]
    omega
  rw [hb] at h
  exact (Nat.le_add_right _ _).trans (by simpa [initial] using h)


end LorentzMirror.Affine.Raw
