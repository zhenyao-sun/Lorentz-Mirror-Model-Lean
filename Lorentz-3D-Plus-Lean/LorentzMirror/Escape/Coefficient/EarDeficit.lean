import LorentzMirror.Escape.Coefficient.CoordinateDeficit

namespace LorentzMirror.Escape.Coefficient

open Finset

/-- Interior vertices of an added path, excluding both endpoints. -/
def earInterior (v : ℕ → Site d) (L : ℕ) : Finset (Site d) :=
  ((Finset.range (L - 1)).image fun j => v (j+1))

theorem earInterior_card {v : ℕ → Site d} {L : ℕ}
    (h : Set.InjOn (fun j => v (j+1)) (Finset.range (L-1) : Set ℕ)) :
    (earInterior v L).card = L - 1 := by
  rw [earInterior, Finset.card_image_of_injOn h, Finset.card_range]

/-- Each simple ear with old endpoints has coordinate deficit at least the
number of its moving axes minus one. This is the increment used when the
closed trail is assembled from a cycle and residual ears. -/
theorem ear_deficit (A : Finset (Site d)) (v : ℕ → Site d) (axis : ℕ → Fin d) {L : ℕ}
    (hL : 0 < L) (hfirst : v 0 ∈ A) (hlast : v L ∈ A)
    (hstep : ∀ j < L, ∀ i ≠ axis j, v (j + 1) i = v j i)
    (hinj : Set.InjOn (fun j => v (j+1)) (Finset.range (L-1) : Set ℕ))
    (hold : Disjoint (earInterior v L) A) :
    (coordinates (A ∪ earInterior v L)).card + A.card +
      ((Finset.range L).image axis).card ≤ (A ∪ earInterior v L).card + (coordinates A).card + 1 := by
  classical
  let B := coordinates (A ∪ earInterior v L)
  have hs : coordinates A ⊆ B := by
    rintro ⟨i,u⟩ h
    obtain ⟨x,hx,he⟩ := mem_coordinates.mp h
    exact mem_coordinates.mpr ⟨x,Finset.mem_union_left _ hx,he⟩
  have hsub : B \ coordinates A ⊆ coordinates ((Finset.range (L+1)).image v) \ coordinates A := by
    rintro ⟨i,u⟩ h
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨x,hx,he⟩ := mem_coordinates.mp hb
    rcases Finset.mem_union.mp hx with hx | hx
    · exact False.elim (hn (mem_coordinates.mpr ⟨x,hx,he⟩))
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_sdiff.mpr ⟨mem_coordinates.mpr
        ⟨v (j+1), Finset.mem_image.mpr ⟨j+1,Finset.mem_range.mpr (by omega),rfl⟩,he⟩, hn⟩
  have he := (Finset.card_le_card hsub).trans
    (new_coordinates_bound A v axis L hfirst hlast hstep)
  rw [Finset.card_sdiff_of_subset hs] at he
  have hc := Finset.card_le_card hs
  have hi : ((Finset.range L).image axis).card ≤ L :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  rw [Finset.card_union_of_disjoint hold.symm, earInterior_card hinj]
  change B.card + A.card + ((Finset.range L).image axis).card ≤ A.card + (L - 1) + (coordinates A).card + 1
  omega

end LorentzMirror.Escape.Coefficient
