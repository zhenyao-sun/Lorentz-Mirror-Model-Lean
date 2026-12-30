module

public import Lorentz.RootedRouteCapture

@[expose] public section

namespace Lorentz.Geometry

open ArmCollisionSums Surgery Function MeasureTheory
open scoped Classical

/-- The canonical and the left-to-right counts of the same full
physical paths in the clipped tube. -/
noncomputable def rootedClippedPaths (r : ℕ) (ω : Config) (g : Fin 9) :
    Finset (CutStub (square 0 r)) :=
  (terminals (square 0 r) ω).filter fun a =>
    RootedClippedRoute r ω g a ∨ RootedClippedRoute r ω g (reverseStub a ω)

noncomputable def rootedClippedOrientedStarts (r : ℕ) (ω : Config) (g : Fin 9) :
    Finset (CutStub (square 0 r)) :=
  Finset.univ.filter (RootedClippedRoute r ω g)

private theorem otherEnd_eq_reverseStub {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    LocalCounts.otherEnd a ω = reverseStub a ω := rfl

theorem rootedClippedTopWindow_disjoint {r : ℕ} {g : Fin 9} {a : Dart}
    (hl : rootedClippedTopWindow r g true a) (hr : rootedClippedTopWindow r g false a) : False := by
  have hd := (abs_le.mp hl.2).2
  have he := (abs_le.mp hr.2).1
  norm_num at hd he
  linarith

private theorem rootedClippedRoute_no_reverse {r : ℕ} {ω : Config} {g : Fin 9}
    {a : CutStub (square 0 r)} (h : RootedClippedRoute r ω g a) :
    ¬ RootedClippedRoute r ω g (reverseStub a ω) :=
  fun hh => rootedClippedTopWindow_disjoint hh.left h.right

/-- Orient each canonical terminal path at its actual left window. The
map neither changes a physical path nor duplicates its two stubs. -/
noncomputable def rootedClippedOrient (r : ℕ) (ω : Config) (g : Fin 9)
    (a : CutStub (square 0 r)) : CutStub (square 0 r) :=
  if RootedClippedRoute r ω g a then a else reverseStub a ω

private theorem rootedClippedOrient_injOn (r : ℕ) (ω : Config) (g : Fin 9) :
    Set.InjOn (rootedClippedOrient r ω g) (↑(rootedClippedPaths r ω g)) := by
  intro a ha b hb he
  have hA := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hB := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  rw [otherEnd_eq_reverseStub] at hA hB
  unfold rootedClippedOrient at he
  by_cases h₁ : RootedClippedRoute r ω g a <;> by_cases h₂ : RootedClippedRoute r ω g b
  · rwa [ite_eq_left h₁,ite_eq_left h₂] at he
  · rw [ite_eq_left h₁,ite_eq_right h₂] at he
    rw [he,reverseStub_involution] at hA
    exact (lt_asymm hA hB).elim
  · rw [ite_eq_right h₁,ite_eq_left h₂] at he
    rw [← he,reverseStub_involution] at hB
    exact (lt_asymm hA hB).elim
  · rw [ite_eq_right h₁,ite_eq_right h₂] at he
    simpa only [reverseStub_involution] using congrArg (fun d => reverseStub d ω) he

theorem rootedClippedOrient_image (r : ℕ) (ω : Config) (g : Fin 9) :
    (rootedClippedPaths r ω g).image (rootedClippedOrient r ω g) =
      rootedClippedOrientedStarts r ω g := by
  ext a
  simp only [rootedClippedOrientedStarts,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨b,hb,rfl⟩
    have h := (Finset.mem_filter.mp hb).2
    rcases h with h | h
    · simpa [rootedClippedOrient,h] using h
    · have hn : ¬ RootedClippedRoute r ω g b := fun hh => rootedClippedRoute_no_reverse hh h
      simpa [rootedClippedOrient,hn] using h
  · intro ha
    let rank := Fintype.equivFin (CutStub (square 0 r))
    have hne : rank a ≠ rank (reverseStub a ω) := by
      intro h
      exact LocalCounts.otherEnd_ne a ω (rank.injective h).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨a,Finset.mem_filter.mpr ⟨?_,Or.inl ha⟩,?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩
      · simp [rootedClippedOrient,ha]
    · refine ⟨reverseStub a ω,Finset.mem_filter.mpr ⟨?_,Or.inr ?_⟩,?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        simpa only [otherEnd_eq_reverseStub,reverseStub_involution] using hgt
      · simpa only [reverseStub_involution] using ha
      · simp [rootedClippedOrient,rootedClippedRoute_no_reverse ha,reverseStub_involution]

theorem rootedClippedPaths_card_eq_oriented (r : ℕ) (ω : Config) (g : Fin 9) :
    (rootedClippedPaths r ω g).card = (rootedClippedOrientedStarts r ω g).card := by
  rw [← rootedClippedOrient_image,Finset.card_image_of_injOn (rootedClippedOrient_injOn r ω g)]

/-- The exact full-trace midpoint-and-tube test used by the window
count concentration theorem. -/
def rootedClippedTraceTest (r : ℕ) (g : Fin 9) (L : List Dart) : Prop :=
  ∃ first last : Dart, L.head? = some first ∧ L.getLast? = some last ∧
    rootedClippedTopWindow r g true first ∧ rootedClippedTopWindow r g false last.reverse ∧
    ∀ p ∈ LocalCounts.tracePoints (PackingExits.cutSquare 0 r) L,
      rootedUTube (Exposure.entranceGapCoordinate g) (rootedClipNormalize r p).1 (rootedClipNormalize r p).2

theorem rootedClippedTraceTest_iff (r : ℕ) (ω : Config) (g : Fin 9)
    (a : CutStub (square 0 r)) :
    rootedClippedTraceTest r g (a.trace ω) ↔ RootedClippedRoute r ω g a := by
  constructor
  · rintro ⟨first,last,hfirst,hlast,hl,hr,hTube⟩
    rw [terminal_head?_eq,Option.some.injEq] at hfirst
    rw [terminal_last?_eq_reverseStub,Option.some.injEq] at hlast
    rw [← hfirst] at hl
    rw [← hlast,Dart.reverse_reverse] at hr
    exact ⟨hl,hr,hTube⟩
  · intro h
    exact ⟨a.dart,(reverseStub a ω).dart.reverse,terminal_head?_eq a ω,
      terminal_last?_eq_reverseStub ω a,h.left,by simpa only [Dart.reverse_reverse] using h.right,h.tube⟩

theorem rootedClippedPaths_card_eq_windowCount (r : ℕ) (ω : Config) (g : Fin 9) :
    (rootedClippedPaths r ω g).card =
      LocalCounts.windowCount (fun _ : CutStub (square 0 r) => ())
        (fun _ => square 0 r) id (fun _ => rootedClippedTraceTest r g) ω := by
  rw [rootedClippedPaths_card_eq_oriented]
  unfold rootedClippedOrientedStarts LocalCounts.windowCount Adaptive.terminalCount
  congr 1
  ext a
  simp [rootedClippedTraceTest_iff]

theorem rootedClippedPaths_card_extend (r : ℕ) (ω : Config) (g : Fin 9) :
    (rootedClippedPaths r (Adaptive.extendFilling (square 0 r) (fun x => ω x)) g).card =
      (rootedClippedPaths r ω g).card := by
  rw [rootedClippedPaths_card_eq_windowCount,rootedClippedPaths_card_eq_windowCount]
  exact LocalCounts.windowCount_extend (sites := square 0 r) (fun _ : CutStub (square 0 r) => ())
    (fun _ => square 0 r) id (fun _ => rootedClippedTraceTest r g)
    (fun _ _ hx => hx) ω

end Lorentz.Geometry
