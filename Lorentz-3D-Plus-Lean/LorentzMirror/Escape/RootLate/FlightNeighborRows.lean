import LorentzMirror.Escape.RootLate.PhysicalFlightHazard

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ} {region : Finset (Site d)}

/-- A physical line label sets the varying coordinate to zero. -/
def incidenceLine (a : GridState region) : ProbeLine d :=
  ⟨a.2.1,Function.update a.1.val a.2.1 0⟩

theorem incidenceLine_contains (a : GridState region) : (incidenceLine a).Contains a.1.val := by
  intro i hi
  exact (Function.update_of_ne hi _ _).symm

@[simp] theorem incidenceLine_axis (a : GridState region) : (incidenceLine a).axis = a.2.1 := rfl

theorem incidenceLine_eq_of_same (a b : GridState region) (ha : a.2.1 = b.2.1)
    (hon : (incidenceLine a).Contains b.1.val) :
    incidenceLine a = incidenceLine b := by
  cases a with
  | mk x u =>
    cases b with
    | mk y v =>
      change u.1 = v.1 at ha
      unfold incidenceLine
      congr 1
      funext i
      by_cases hi : i = u.1
      · have hv : i = v.1 := hi.trans ha
        simp [hi,hv,← ha]
      · have hv : i ≠ v.1 := by rwa [← ha]
        rw [Function.update_of_ne hi,Function.update_of_ne hv]
        exact ((incidenceLine_contains (x,u) i hi).trans (hon i hi).symm)

noncomputable def crossingPortsOnLine (low : Site d) (forward : Fin d → Bool)
    (B : ℕ) (line : ProbeLine d) : Finset (GridState (gridRegion low forward B)) :=
  (gridCrossingPorts low forward B).filter (fun a => incidenceLine a = line)

theorem crossingPortsOnLine_card (low : Site d) (forward : Fin d → Bool)
    (B : ℕ) (line : ProbeLine d) : (crossingPortsOnLine low forward B line).card ≤ 2 := by
  let S := crossingPortsOnLine low forward B line
  let sign (z : ↥S) := z.1.2.2
  have hinj : Function.Injective sign := by
    intro x y hsign
    obtain ⟨hx,hxl⟩ := Finset.mem_filter.mp x.property
    obtain ⟨hy,hyl⟩ := Finset.mem_filter.mp y.property
    have hp : x.1.2 = y.1.2 := Prod.ext
      (congrArg ProbeLine.axis (hxl.trans hyl.symm)) hsign
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) hp
    funext i
    by_cases hi : i = x.1.2.1
    · subst i
      have hv := crossing_face_value low forward y.1 hy
      rw [← hp] at hv
      exact (crossing_face_value low forward x.1 hx).trans hv.symm
    · exact ((incidenceLine_contains x.1 i hi).trans (congrArg (fun l : ProbeLine d => l.base i)
        (hxl.trans hyl.symm))).trans
          ((incidenceLine_contains y.1 i (by simpa only [incidenceLine_axis,← hp] using hi)).symm)
  have h := Fintype.card_le_of_injective sign hinj
  simpa [S] using h

/-- The exterior neighbors of a row are the rows of the actual live
boundary links on that row. -/
noncomputable def flightRowNeighbors (low : Site d) (forward : Fin d → Bool) (B : ℕ)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (line : ProbeLine d) : Finset (ProbeLine d) :=
  (crossingPortsOnLine low forward B line).biUnion fun a =>
    ((L.move a).map incidenceLine).toFinset

theorem flightRowNeighbors_card (low : Site d) (forward : Fin d → Bool) (B : ℕ)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (line : ProbeLine d) :
    (flightRowNeighbors low forward B L line).card ≤ 2 := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ crossingPortsOnLine low forward B line, 1 :=
      Finset.sum_le_sum fun a _ => by cases L.move a <;> simp
    _ ≤ _ := by simpa using crossingPortsOnLine_card low forward B line

/-- The enlarged finite list contains both the supplied rows and every
row reached from one of their actual boundary ports. -/
noncomputable def flightRowsWithNeighbors (low : Site d) (forward : Fin d → Bool) (B : ℕ)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (listed : Finset (ProbeLine d)) :
    Finset (ProbeLine d) :=
  listed ∪ listed.biUnion (flightRowNeighbors low forward B L)

theorem flightRowsWithNeighbors_card (low : Site d) (forward : Fin d → Bool) (B : ℕ)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (listed : Finset (ProbeLine d)) :
    (flightRowsWithNeighbors low forward B L listed).card ≤ 3*listed.card := by
  have h : (listed.biUnion (flightRowNeighbors low forward B L)).card ≤ 2*listed.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ listed, 2 := Finset.sum_le_sum fun line _ =>
        flightRowNeighbors_card low forward B L line
      _ = _ := by simp [Nat.mul_comm]
  exact (Finset.card_union_le _ _).trans (by omega)


/-- For a specified arrival there is at most one live outgoing
predecessor. This version avoids a separate reversibility argument. -/
noncomputable def flightRowPredecessors (low : Site d) (forward : Fin d → Bool) (B : ℕ)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (line : ProbeLine d) : Finset (ProbeLine d) :=
  (crossingPortsOnLine low forward B line).biUnion fun y =>
    (Finset.univ.filter (fun a => L.move a = some y)).image incidenceLine

theorem flightRowPredecessors_card (low : Site d) (forward : Fin d → Bool) (B : ℕ)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (line : ProbeLine d) :
    (flightRowPredecessors low forward B L line).card ≤ 2 := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ crossingPortsOnLine low forward B line, 1 := by
      apply Finset.sum_le_sum
      intro y _
      refine Finset.card_image_le.trans (Finset.card_le_one.mpr ?_)
      intro a ha b hb
      exact L.injective_on_live (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    _ ≤ _ := by simpa using crossingPortsOnLine_card low forward B line

/-- This is the list forbidden for the next outgoing line: previous
lines and the predecessors of every possible exterior reentry on them. -/
noncomputable def incomingBlockedRows (low : Site d) (forward : Fin d → Bool) (B : ℕ)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (listed : Finset (ProbeLine d)) :
    Finset (ProbeLine d) :=
  listed ∪ listed.biUnion (flightRowPredecessors low forward B L)

theorem incomingBlockedRows_card (low : Site d) (forward : Fin d → Bool) (B : ℕ)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (listed : Finset (ProbeLine d)) :
    (incomingBlockedRows low forward B L listed).card ≤ 3*listed.card := by
  have hu : (listed.biUnion (flightRowPredecessors low forward B L)).card ≤ 2*listed.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ listed, 2 := Finset.sum_le_sum fun line _ =>
        flightRowPredecessors_card low forward B L line
      _ = _ := by simp [Nat.mul_comm]
  exact (Finset.card_union_le _ _).trans (by omega)

theorem mem_incomingBlockedRows_of_hop (low : Site d) (forward : Fin d → Bool) (B : ℕ)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (listed : Finset (ProbeLine d))
    {out a : GridState (gridRegion low forward B)} (hm : L.move out = some a)
    (ha : a ∈ gridCrossingPorts low forward B) (hold : incidenceLine a ∈ listed) :
    incidenceLine out ∈ incomingBlockedRows low forward B L listed := by
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨incidenceLine a,hold,Finset.mem_biUnion.mpr
    ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩,Finset.mem_image.mpr
      ⟨out,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,rfl⟩⟩⟩


theorem straightFragment_line {a b : GridState region} {n : ℕ}
    (h : straightFragment a n b) : incidenceLine a = incidenceLine b := by
  apply incidenceLine_eq_of_same
  · exact congrArg Prod.fst (straightFragment_geometry h).1.symm
  · intro i hi
    exact (straightFragment_onLine h i hi).trans (incidenceLine_contains a i hi)

@[simp] theorem incidenceLine_opposite (a : GridState region) :
    incidenceLine (a.1,a.2.opposite) = incidenceLine a := rfl

/-- An allowed outgoing line stays off every listed old row for the
whole short flight, including after its possible exterior hop. -/
theorem shortPhysicalFlight_avoids_listed (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (listed : Finset (ProbeLine d)) (a b : GridState (gridRegion low forward B))
    (n : ℕ) (hn : n < B) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    incidenceLine a ∉ incomingBlockedRows low forward B L listed →
    straightArrival L a n = some b → incidenceLine b ∉ listed := by
  intro L hs hb hbOld
  rcases shortPhysicalFlight_fragments low forward ω keep hkeep a b n hn hb with h |
    ⟨k,j,before,after,hkj,hbefore,hout,hlink,hin,hafter⟩
  · exact hs (Finset.mem_union_left _ ((straightFragment_line h).symm ▸ hbOld))
  · have he : incidenceLine (before.1,before.2.opposite) = incidenceLine a :=
      (incidenceLine_opposite before).trans (straightFragment_line hbefore).symm
    have ha : incidenceLine after ∈ listed := (straightFragment_line hafter).symm ▸ hbOld
    exact hs (he ▸ mem_incomingBlockedRows_of_hop low forward B L listed hlink hin ha)

end LorentzMirror.Escape.RootLate
