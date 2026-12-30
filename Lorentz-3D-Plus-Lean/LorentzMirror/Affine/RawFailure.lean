import LorentzMirror.Affine.RawExploration
import LorentzMirror.Affine.StageProbability

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

def RayTask.advanceBy (task : RayTask d) (n : ℕ) : RayTask d :=
  {task with distance := task.distance + n}

/-- Replaying blanks up to the next hit stays on exactly the current
physical half-line and leaves every pending sibling unchanged. -/
theorem replay_blanks (cutoff : ℕ) (s : SearchState d) (task : RayTask d)
    (rest : List (RayTask d)) (hp : s.pending = task :: rest)
    (n : ℕ) (hn : task.distance + n < cutoff) :
    replay cutoff s (List.replicate n false) =
      {s with pending := task.advanceBy n :: rest} := by
  induction n generalizing s task with
  | zero =>
    cases s
    simp_all [replay, RayTask.advanceBy]
  | succ n ih =>
    have hc : ¬ task.distance + 1 ≥ cutoff := by omega
    have hstep : recordFlag cutoff s false = {s with pending := task.advance :: rest} := by
      simp [recordFlag, hp, hc]
    change replay cutoff (recordFlag cutoff s false) (List.replicate n false) = _
    rw [hstep, ih _ _ rfl (by simp [RayTask.advance]; omega)]
    simp only [RayTask.advance, RayTask.advanceBy]
    congr 1
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Candidate first-hit positions whose moving coordinate is already
registered among the discoveries of this actual scheduler state. -/
def conflictOffsets (cutoff : ℕ) (s : SearchState d) : Finset ℕ :=
  match s.pending with
  | [] => ∅
  | task :: _ =>
    (Finset.range (cutoff - task.distance)).filter (fun n => conflicts (task.advanceBy n) s)

theorem conflictOffsets_card (cutoff : ℕ) (s : SearchState d) :
    (conflictOffsets cutoff s).card ≤ s.discoveries.length := by
  classical
  cases hp : s.pending with
  | nil => simp [conflictOffsets, hp]
  | cons task rest =>
    let axis := task.direction.1
    let f (n : ℕ) := (task.advanceBy n).site axis
    let seen := (s.discoveries.map fun x => x axis).toFinset
    have hinj : Function.Injective f := by
      intro a b he
      have hd : (task.advanceBy a).distance = (task.advanceBy b).distance := by
        cases h : task.direction.2 <;> simp [f, RayTask.site, raySite, axis, RayTask.advanceBy, h] at he ⊢ <;> omega
      exact Nat.add_left_cancel hd
    have hcard : (conflictOffsets cutoff s).card ≤ seen.card := by
      apply Finset.card_le_card_of_injOn f ?_ hinj.injOn
      intro n hn
      change n ∈ conflictOffsets cutoff s at hn
      have hh : n ∈ (Finset.range (cutoff - task.distance)).filter
          (fun j => conflicts (task.advanceBy j) s) := by simpa only [conflictOffsets, hp] using hn
      have hc : conflicts (task.advanceBy n) s = true := (Finset.mem_filter.mp hh).2
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp hc
      have he' : x axis = f n := by simpa [f, axis, RayTask.advanceBy] using he
      change f n ∈ seen
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he'⟩)
    exact hcard.trans (by simpa [seen] using List.toFinset_card_le (l := s.discoveries.map fun x => x axis))

/-- The candidate report genuinely ends in an adaptive coordinate
collision. It uses mark answers only and does not inspect a matching. -/
theorem conflictOffset_causes_failure (cutoff : ℕ) (s : SearchState d) {n : ℕ}
    (hn : n ∈ conflictOffsets cutoff s) :
    (replay cutoff s (List.replicate n false ++ [true])).failed = true := by
  cases hp : s.pending with
  | nil => simp [conflictOffsets, hp] at hn
  | cons task rest =>
    have hmem := Finset.mem_filter.mp (by simpa only [conflictOffsets, hp] using hn :
      n ∈ (Finset.range (cutoff - task.distance)).filter (fun n => conflicts (task.advanceBy n) s))
    have hpos : task.distance + n < cutoff := by have := Finset.mem_range.mp hmem.1; omega
    unfold replay
    rw [List.foldl_append, show List.foldl (recordFlag cutoff) s (List.replicate n false) =
      {s with pending := task.advanceBy n :: rest} from replay_blanks cutoff s task rest hp n hpos]
    simp only [List.foldl_cons, List.foldl_nil, recordFlag, ite_eq_left rfl]
    have hc : conflicts (task.advanceBy n) {s with pending := task.advanceBy n :: rest} = true :=
      hmem.2
    simp [hc]

/-- A physical search starts at a first visit to its discovery count.
The union of all coordinate collision reports before the branching budget
is exhausted has the explicit polynomial-in-budget loss. -/
theorem two_window_conflict_report_probability (cutoff : ℕ) (lower₁ lower₂ : Site d)
    (normal : Fin d) (depth : ℕ) (p : I) :
    let start := initial lower₁ lower₂ normal depth
    let ask := query cutoff start
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
    let M := 4 * searchBudget d depth
    let score (h : List Bool) := (replay cutoff start h).discoveries.length
    μ (⋃ k : Fin M, ⋃ h : {h // Adaptive.FirstStage score k.val h},
        ⋃ n ∈ conflictOffsets cutoff (replay cutoff start h.val),
        Adaptive.report ask (h.val ++ List.replicate n false ++ [true])) ≤
      (M : ℝ≥0∞)^2 * ENNReal.ofReal (p : ℝ) := by
  dsimp only
  let start := initial lower₁ lower₂ normal depth
  let ask := query cutoff start
  let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
  let M := 4 * searchBudget d depth
  let score (h : List Bool) := (replay cutoff start h).discoveries.length
  let bad (h : List Bool) := conflictOffsets cutoff (replay cutoff start h)
  let ev (k : Fin M) := ⋃ h : {h // Adaptive.FirstStage score k.val h},
    ⋃ n ∈ bad h.val, Adaptive.report ask (h.val ++ List.replicate n false ++ [true])
  change μ (⋃ k : Fin M, ev k) ≤ _
  have hb (h : List Bool) : (bad h).card ≤ M :=
    (conflictOffsets_card cutoff _).trans (two_window_discovery_bound cutoff _ _ _ _ _)
  calc
    _ ≤ ∑ k : Fin M, μ (ev k) := measure_iUnion_fintype_le μ ev
    _ ≤ ∑ _ : Fin M, (M : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) :=
      Finset.sum_le_sum fun k _ => Adaptive.stage_forbidden_hit_le ask score k.val M bad hb p
    _ = _ := by
      change (∑ _ : Fin M, (M : ℝ≥0∞) * ENNReal.ofReal (p : ℝ)) =
        (M : ℝ≥0∞)^2 * ENNReal.ofReal (p : ℝ)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        pow_two, mul_assoc]

end LorentzMirror.Affine.Raw
