import LorentzMirror.Escape.Coefficient.AxisTrailDeficit

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient

variable {d : ℕ}

noncomputable def recorded (A : Finset (Site d)) (v : ℕ → Site d) (j : ℕ) : Finset (Site d) :=
  A ∪ visited v j

/-- Coincidences in a post-seed trail are counted against the actual
pre-seed list as well as against the earlier vertices of that trail. -/
noncomputable def relativeCoincidences (A : Finset (Site d)) (v : ℕ → Site d)
    (axis : ℕ → Fin d) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun j => v (j+1) ∉ recorded A v j ∧
    (axis j,v (j+1) (axis j)) ∈ coordinates (recorded A v j))

private theorem coordinates_union (A B : Finset (Site d)) :
    coordinates (A ∪ B) = coordinates A ∪ coordinates B := by
  ext ⟨i,z⟩
  simp only [mem_coordinates,Finset.mem_union]
  aesop

private theorem recorded_succ (A : Finset (Site d)) (v : ℕ → Site d) (j : ℕ) :
    recorded A v (j+1) = insert (v (j+1)) (recorded A v j) := by
  simp [recorded,visited_succ,Finset.union_insert]

private theorem coordinates_recorded_succ (A : Finset (Site d)) (v : ℕ → Site d)
    (axis : ℕ → Fin d) (j : ℕ)
    (hstep : ∀ i ≠ axis j, v (j+1) i = v j i) :
    coordinates (recorded A v (j+1)) =
      insert (axis j,v (j+1) (axis j)) (coordinates (recorded A v j)) := by
  rw [recorded,coordinates_union,coordinates_visited_succ v axis j hstep,Finset.union_insert,
    ← coordinates_union]
  rfl

theorem relativeCoincidences_eq_deficit (A : Finset (Site d)) (v : ℕ → Site d)
    (axis : ℕ → Fin d) (L : ℕ) (hstart : v 0 ∈ A)
    (hstep : ∀ j < L, ∀ i ≠ axis j, v (j+1) i = v j i) :
    ((relativeCoincidences A v axis L).card : ℤ) =
      deficit (recorded A v L) - deficit A := by
  induction L with
  | zero =>
    have he : recorded A v 0 = A := by
      rw [recorded,Finset.union_eq_left]
      intro z hz
      obtain ⟨k,hk,rfl⟩ := mem_visited.mp hz
      have hk0 : k = 0 := by omega
      exact hk0 ▸ hstart
    simp [relativeCoincidences,he]
  | succ j ih =>
    have hh := ih (fun k hk => hstep k hk.step)
    have he : relativeCoincidences A v axis (j+1) =
        if v (j+1) ∉ recorded A v j ∧
            (axis j,v (j+1) (axis j)) ∈ coordinates (recorded A v j) then
          insert j (relativeCoincidences A v axis j) else relativeCoincidences A v axis j := by
      rw [relativeCoincidences,Finset.range_add_one,Finset.filter_insert]
      rfl
    have hj : j ∉ relativeCoincidences A v axis j := by simp [relativeCoincidences]
    unfold deficit at hh ⊢
    rw [he,coordinates_recorded_succ A v axis j (hstep j (by omega)),recorded_succ]
    by_cases hv : v (j+1) ∈ recorded A v j
    · have hcoord : (axis j,v (j+1) (axis j)) ∈ coordinates (recorded A v j) :=
        mem_coordinates.mpr ⟨_,hv,rfl⟩
      rw [ite_eq_right (fun hw => hw.1 hv),Finset.insert_eq_of_mem hv,Finset.insert_eq_of_mem hcoord]
      exact hh
    · by_cases hcoord : (axis j,v (j+1) (axis j)) ∈ coordinates (recorded A v j)
      · rw [ite_eq_left ⟨hv,hcoord⟩,Finset.card_insert_of_notMem hj,Finset.card_insert_of_notMem hv,
          Finset.insert_eq_of_mem hcoord,Nat.cast_succ,Nat.cast_succ]
        omega
      · rw [ite_eq_right (fun hw => hcoord hw.2),Finset.card_insert_of_notMem hv,
          Finset.card_insert_of_notMem hcoord,Nat.cast_succ,Nat.cast_succ]
        omega

end LorentzMirror.Escape.RootLate
