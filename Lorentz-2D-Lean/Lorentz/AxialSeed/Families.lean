module

public import Lorentz.AxialSeed.Mean
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Classical Function MeasureTheory Lorentz.Geometry Lorentz.Surgery

/-- A family of actual prolonged pieces in one physical field. Distinct
pieces in the same tube have disjoint undirected bond supports. -/
structure TubeFamily (ω : Config) (tube : Vertex → Prop) (J : ℕ) where
  path : Fin J → Prolonged ω tube
  disjoint : ∀ i j : Fin J, i ≠ j →
    Disjoint (TraceSegment.support (path i).darts) (TraceSegment.support (path j).darts)

private theorem count_of_disjoint_capture {J : ℕ} {inside : Finset Vertex} {ω : Config}
    {tube : Vertex → Prop} (F : TubeFamily ω tube J) (selected : Finset (CutStub inside))
    (hc : ∀ k, ∃ a ∈ selected, ∃ i j, a.trace ω = dartInterval (F.path k).darts i j) :
    J ≤ selected.card := by
  choose a ha i j h using hc
  have hinj : Injective a := by
    intro k l he
    by_contra hne
    have hd : (a k).dart ∈ (a k).trace ω :=
      List.mem_of_head? (terminal_head?_eq _ _)
    have hk : (a k).dart ∈ (F.path k).darts := by
      rw [h] at hd
      exact List.drop_subset _ _ (List.take_subset _ _ hd)
    have hl : (a k).dart ∈ (F.path l).darts := by
      rw [he]
      rw [he, h] at hd
      exact List.drop_subset _ _ (List.take_subset _ _ hd)
    have hk' : (a k).dart.bond ∈ TraceSegment.support (F.path k).darts :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hk)
    have hl' : (a k).dart.bond ∈ TraceSegment.support (F.path l).darts :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    exact Finset.disjoint_left.mp (F.disjoint k l hne) hk' hl'
  simpa using Finset.card_le_card_of_injOn a (s := (Finset.univ : Finset (Fin J)))
    (fun k _ ↦ ha k) hinj.injOn

/-- All prolonged members are captured, and the resulting starts are
distinct. -/
theorem shallow_count_of_families {s : ℤ} {m : ℝ} {ω : Config} {J : ℕ}
    (hs : 0 ≤ s) (hm : 0 ≤ m) (hm₁ : m ≤ 3/5)
    (F : TubeFamily ω (risingTube s m) J)
    (hleft : ∀ k, (F.path k).first.tail.1 < 0)
    (hright : ∀ k, 20*s < ((successor ω)^[(F.path k).darts.length] (F.path k).first).tail.1) :
    J ≤ (axialStarts (inside := shallowCut s) s ω).card := by
  apply count_of_disjoint_capture F
  intro k
  obtain ⟨a,i,j,_,_,he,ha⟩ := shallow_capture hs hm hm₁ (F.path k) (hleft k) (hright k)
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,i,j,he⟩

theorem steep_left_count_of_families {s : ℤ} {m : ℝ} {ω : Config} {J : ℕ}
    (hs : 2 ≤ s) (hm : 3/5 ≤ m) (hm₁ : m ≤ 1)
    (F : TubeFamily ω (risingTube s m) J)
    (hleft : ∀ k, (F.path k).first.tail.1 < 0)
    (hright : ∀ k, 20*s < ((successor ω)^[(F.path k).darts.length] (F.path k).first).tail.1) :
    J ≤ (sideStarts s m .left ω).card := by
  apply count_of_disjoint_capture F
  intro k
  obtain ⟨a,i,j,_,_,he,ha⟩ := steep_left_capture hs hm hm₁ (F.path k) (hleft k) (hright k)
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,i,j,he⟩

theorem steep_right_count_of_families {s : ℤ} {m : ℝ} {ω : Config} {J : ℕ}
    (hs : 2 ≤ s) (hm : 3/5 ≤ m) (hm₁ : m ≤ 1)
    (F : TubeFamily ω (fallingTube s m) J)
    (hright : ∀ k, 20*s < (F.path k).first.tail.1)
    (hleft : ∀ k, ((successor ω)^[(F.path k).darts.length] (F.path k).first).tail.1 < 0) :
    J ≤ (sideStarts s m .right ω).card := by
  apply count_of_disjoint_capture F
  intro k
  obtain ⟨a,i,j,_,_,he,ha⟩ := steep_right_capture hs hm hm₁ (F.path k) (hright k) (hleft k)
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,i,j,he⟩

end Lorentz.AxialSeed
