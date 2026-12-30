import LorentzMirror.Escape.Retention.ClippedFlightExclusions
import LorentzMirror.Escape.Retention.ProbePrefixBudget

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {d : ℕ}

/-- A recorded straight fragment visits each site at most once.
The two fragments of a flight are represented separately. -/
structure ProbeFragment (d : ℕ) where
  line : ProbeLine d
  sites : Finset (Site d)
  onLine : ∀ x ∈ sites, line.Contains x

/-- Parallel lines with distinct transverse coordinates cannot
share a queried site. -/
theorem ProbeLine.equal_coordinates_of_parallel_meet (u v : ProbeLine d) (h : u.axis = v.axis)
    {x : Site d} (hu : u.Contains x) (hv : v.Contains x) :
    ∀ i ≠ u.axis, u.base i = v.base i := by
  intro i hi
  exact (hu i hi).symm.trans (hv i (h ▸ hi))

/-- At most one repeated query is charged to each pair of transverse
fragments. For parallel fragments the required physical certificate
is disjointness, including for the two pieces of one returning line. -/
theorem ProbeFragment.inter_card_le_one (f g : ProbeFragment d)
    (hparallel : f.line.axis = g.line.axis → Disjoint f.sites g.sites) :
    (f.sites ∩ g.sites).card ≤ 1 := by
  by_cases h : f.line.axis = g.line.axis
  · rw [Finset.disjoint_iff_inter_eq_empty.mp (hparallel h),Finset.card_empty]
    omega
  · apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hxf,hxg⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyf,hyg⟩ := Finset.mem_inter.mp hy
    exact ProbeLine.intersection_unique f.line g.line h
      (f.onLine x hxf) (g.onLine x hxg) (f.onLine y hyf) (g.onLine y hyg)

/-- The indices of regular repeated departures in one fragment are
bounded by the number of previously visited transverse fragments.
All query sites in this fragment are distinct. -/
theorem ProbeFragment.repeated_card_le {J : Type*}
    (f : ProbeFragment d) (before : J → ProbeFragment d) (older : Finset J)
    (hparallel : ∀ j ∈ older, f.line.axis = (before j).line.axis →
      Disjoint f.sites (before j).sites) :
    (f.sites ∩ older.biUnion (fun j => (before j).sites)).card ≤ older.card := by
  let S := fun j => f.sites ∩ (before j).sites
  have hsub : f.sites ∩ older.biUnion (fun j => (before j).sites) ⊆ older.biUnion S := by
    intro x hx
    obtain ⟨hf,hold⟩ := Finset.mem_inter.mp hx
    obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hold
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_inter.mpr ⟨hf,hxj⟩⟩
  calc
    _ ≤ (older.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ older, (S j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ older, 1 := Finset.sum_le_sum fun j hj =>
      f.inter_card_le_one (before j) (hparallel j hj)
    _ = _ := by simp

/-- A physical record with `F` regular fragments and `L` old
fragments gains the explicit deterministic safe-query bound
`F*(F+L)`. Actual terminal and turn-site exclusions can restrict
the counted queries further. -/
theorem physical_repeat_query_budget (F L : ℕ)
    (new : Fin F → ProbeFragment d) (old : Fin L → ProbeFragment d)
    (hnew : ∀ i j, j < i → (new i).line.axis = (new j).line.axis →
      Disjoint (new i).sites (new j).sites)
    (hold : ∀ i j, (new i).line.axis = (old j).line.axis →
      Disjoint (new i).sites (old j).sites) :
    (∑ i, ((new i).sites ∩
      ((Finset.univ.filter fun j => j < i).biUnion (fun j => (new j).sites) ∪
        Finset.univ.biUnion (fun j => (old j).sites))).card) ≤ F*(F+L) := by
  classical
  have hsum : (∑ _ : Fin F, (F+L)) = F*(F+L) := by simp
  rw [← hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  let before := Finset.univ.filter fun j : Fin F => j < i
  have hcard : before.card ≤ F := by
    simpa [before] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin F))) (fun j => j < i)
  have h1 := (new i).repeated_card_le new before (fun j hj => hnew i j (Finset.mem_filter.mp hj).2)
  have h2 := (new i).repeated_card_le old Finset.univ (fun j _ => hold i j)
  rw [Finset.inter_union_distrib_left]
  exact (Finset.card_union_le _ _).trans
    (add_le_add (h1.trans hcard) (h2.trans_eq (by simp)))

end LorentzMirror.Retention
