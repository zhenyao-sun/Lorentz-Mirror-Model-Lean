import LorentzMirror.Foundation.Model
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range

open Finset

namespace LorentzMirror.Escape.Coefficient

/-- Coordinates are tagged by their axes before counting distinct values. -/
def coordinates (A : Finset (Site d)) : Finset (Fin d × ℤ) :=
  A.biUnion (fun x => Finset.univ.image (fun i : Fin d => (i, x i)))

@[simp] theorem mem_coordinates {A : Finset (Site d)} {i : Fin d} {u : ℤ} :
    (i, u) ∈ coordinates A ↔ ∃ x ∈ A, x i = u := by
  simp [coordinates, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]

theorem fixed_to_end (v : ℕ → Site d) (axis : ℕ → Fin d) {L : ℕ}
    (hstep : ∀ j < L, ∀ i ≠ axis j, v (j + 1) i = v j i)
    (i : Fin d) (k : ℕ) (hk : k ≤ L) (h : ∀ j, k ≤ j → j < L → axis j ≠ i) :
    v L i = v k i := by
  have he (j : ℕ) (hj₁ : k ≤ j) (hj₂ : j ≤ L) : v j i = v k i := by
    induction j, hj₁ using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have hj' : j < L := Nat.lt_of_succ_le hj₂
      rw [hstep j hj' i (h j hj hj').symm, ih hj'.le]
  exact he L hk le_rfl

/-- A path of `L` axis-aligned pieces between old vertices introduces at most
`L - r` new tagged coordinates, where `r` is the number of axes used. Each
new coordinate is charged to its first occurrence. The last piece on each
axis cannot be charged because it reaches an old endpoint coordinate. -/
theorem new_coordinates_bound (A : Finset (Site d)) (v : ℕ → Site d) (axis : ℕ → Fin d) (L : ℕ)
    (hfirst : v 0 ∈ A) (hlast : v L ∈ A)
    (hstep : ∀ j < L, ∀ i ≠ axis j, v (j + 1) i = v j i) :
    (coordinates ((Finset.range (L + 1)).image v) \ coordinates A).card ≤
      L - ((Finset.range L).image axis).card := by
  classical
  let R := Finset.range L
  let earlier := R.filter (fun j => ∃ k ∈ R, j < k ∧ axis k = axis j)
  let f := fun j => (axis j, v (j + 1) (axis j))
  have hsub : coordinates ((Finset.range (L + 1)).image v) \ coordinates A ⊆ earlier.image f := by
    rintro ⟨i,u⟩ h
    obtain ⟨hnew, hold⟩ := Finset.mem_sdiff.mp h
    obtain ⟨x, hx, hu⟩ := mem_coordinates.mp hnew
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hfind : ∃ j, j ≤ L ∧ v j i = u := ⟨n, Nat.le_of_lt_succ (Finset.mem_range.mp hn), hu⟩
    obtain ⟨hjL, hju⟩ := Nat.find_spec hfind
    have hj₀ : Nat.find hfind ≠ 0 := by
      intro h0
      exact hold (mem_coordinates.mpr ⟨v 0, hfirst, h0 ▸ hju⟩)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
    rw [hj] at hjL hju
    have hjr : j < L := by omega
    have hji : axis j = i := by
      by_contra hneq
      have he := hstep j hjr i (Ne.symm hneq)
      exact Nat.find_min hfind (by omega : j < Nat.find hfind) ⟨hjr.le, he.symm.trans hju⟩
    have hthird : ∃ k ∈ R, j < k ∧ axis k = axis j := by
      by_contra! hh
      have hconst (k : ℕ) (hjk : j + 1 ≤ k) (hkL : k < L) : axis k ≠ i := by
        intro he
        exact hh k (Finset.mem_range.mpr hkL) (by omega) (he.trans hji.symm)
      have he := fixed_to_end v axis hstep i (j + 1) hjL hconst
      exact hold (mem_coordinates.mpr ⟨v L, hlast, he.trans hju⟩)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjr, hthird⟩,
      Prod.ext hji (by simpa [f, hji] using hju)⟩
  have himage : R.image axis = (R \ earlier).image axis := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      let B := R.filter (fun k => axis k = i)
      have hB : B.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩
      let z := B.max' hB
      have hz : z ∈ B := Finset.max'_mem B hB
      obtain ⟨hzR, hzi⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzR, ?_⟩, hzi⟩
      rintro hk
      obtain ⟨k, hkR, hlt, hki⟩ := (Finset.mem_filter.mp hk).2
      have hkB : k ∈ B := Finset.mem_filter.mpr ⟨hkR, hki.trans hzi⟩
      exact (not_lt_of_ge (Finset.le_max' B k hkB)) hlt
    · intro hi
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨j, (Finset.mem_sdiff.mp hj).1, he⟩
  have hcard : (R \ earlier).card = L - earlier.card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    exact congrArg (· - earlier.card) (Finset.card_range L)
  have hlastCount := Finset.card_image_le (s := R \ earlier) (f := axis)
  rw [← himage, hcard] at hlastCount
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hbound : earlier.card ≤ L := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (Finset.card_range L)
  exact hle.trans (by change earlier.card ≤ L - (R.image axis).card; omega)

/-- Previously recorded vertices, including the initial vertex. -/
def visited (v : ℕ → Site d) (j : ℕ) :
    Finset (Site d) := (Finset.range (j + 1)).image v

@[simp] theorem mem_visited {v : ℕ → Site d} {j : ℕ} {x : Site d} :
    x ∈ visited v j ↔ ∃ k ≤ j, v k = x := by
  simp [visited, Finset.mem_image]

theorem visited_succ (v : ℕ → Site d) (j : ℕ) :
    visited v (j + 1) = insert (v (j + 1)) (visited v j) := by
  unfold visited
  rw [Finset.range_add_one (n := j + 1), Finset.image_insert]

/-- Recording a new visit can add only the coordinate on the arrival axis. -/
theorem coordinates_visited_succ (v : ℕ → Site d) (axis : ℕ → Fin d) (j : ℕ)
    (hstep : ∀ i ≠ axis j, v (j + 1) i = v j i) :
    coordinates (visited v (j + 1)) =
      insert (axis j, v (j + 1) (axis j)) (coordinates (visited v j)) := by
  rw [visited_succ]
  ext ⟨i,u⟩
  simp only [mem_coordinates, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨x, rfl | hx, hu⟩
    · by_cases hi : i = axis j
      · exact Or.inl ⟨hi, hi ▸ hu.symm⟩
      · exact Or.inr ⟨v j, mem_visited.mpr ⟨j, le_rfl, rfl⟩, (hstep i hi).symm.trans hu⟩
    · exact Or.inr ⟨x, hx, hu⟩
  · rintro (⟨rfl, rfl⟩ | ⟨x, hx, hu⟩)
    · exact ⟨v (j + 1), Or.inl rfl, rfl⟩
    · exact ⟨x, Or.inr hx, hu⟩

/-- A coordinate coincidence is a newly recorded vertex with no newly recorded
coordinate. This counts coincidences without counting ordinary repeated visits. -/
def coincidences (v : ℕ → Site d) (axis : ℕ → Fin d) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun j => v (j + 1) ∉ visited v j ∧
    (axis j, v (j + 1) (axis j)) ∈ coordinates (visited v j))

theorem coincidence_count (v : ℕ → Site d) (axis : ℕ → Fin d) (L : ℕ)
    (hstep : ∀ j < L, ∀ i ≠ axis j, v (j + 1) i = v j i) :
    (coincidences v axis L).card + (coordinates (visited v L)).card + 1 =
      (visited v L).card + d := by
  induction L with
  | zero =>
    have h : coordinates (visited v 0) = Finset.univ.image (fun i : Fin d => (i, v 0 i)) := by
      simp [visited, coordinates]
    rw [h, Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)]
    simp [coincidences, visited, Nat.add_comm]
  | succ j ih =>
    have hj := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    rw [coordinates_visited_succ v axis j (hstep j (Nat.lt_succ_self j)), visited_succ]
    have hs :
        coincidences v axis (j + 1) =
          if v (j + 1) ∉ visited v j ∧
              (axis j, v (j + 1) (axis j)) ∈ coordinates (visited v j) then
            insert j (coincidences v axis j) else coincidences v axis j := by
      unfold coincidences
      rw [Finset.range_add_one (n := j), Finset.filter_insert]
    have hjs : j ∉ coincidences v axis j := by simp [coincidences]

    by_cases hx : v (j + 1) ∈ visited v j
    · have ha : (axis j, v (j + 1) (axis j)) ∈ coordinates (visited v j) :=
        mem_coordinates.mpr ⟨v (j + 1), hx, rfl⟩
      rw [hs, ite_eq_right (by exact fun h => h.1 hx), Finset.insert_eq_of_mem hx,
        Finset.insert_eq_of_mem ha]
      exact hj
    · by_cases ha : (axis j, v (j + 1) (axis j)) ∈ coordinates (visited v j)
      · rw [hs, ite_eq_left ⟨hx, ha⟩, Finset.card_insert_of_notMem hjs,
          Finset.insert_eq_of_mem ha, Finset.card_insert_of_notMem hx]
        omega
      · rw [hs, ite_eq_right (by exact fun h => ha h.2), Finset.card_insert_of_notMem ha,
          Finset.card_insert_of_notMem hx]
        omega

/-- For a vertex-simple closed cycle of pieces, the number of coincidences
is at least the number of used axes minus one. -/
theorem cycle_axes_le_coincidences_add_one (v : ℕ → Site d) (axis : ℕ → Fin d) (L : ℕ)
    (hL : 0 < L) (hclose : v L = v 0)
    (hsimple : Set.InjOn v (Finset.range L : Set ℕ))
    (hstep : ∀ j < L, ∀ i ≠ axis j, v (j + 1) i = v j i) :
    ((Finset.range L).image axis).card ≤ (coincidences v axis L).card + 1 := by
  have hcard : (visited v L).card = L := by
    rw [visited, Finset.range_add_one, Finset.image_insert, hclose,
      Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL, rfl⟩),
      Finset.card_image_of_injOn hsimple, Finset.card_range]
  let A : Finset (Site d) := {v 0}
  have ha : (coordinates A).card = d := by
    simp only [A, coordinates, Finset.singleton_biUnion]
    rw [Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)]
    simp
  have hsub : coordinates A ⊆ coordinates (visited v L) := by
    rintro ⟨i,u⟩ hcoord
    obtain ⟨x, hx, hxu⟩ := mem_coordinates.mp hcoord
    have he : x = v 0 := Finset.mem_singleton.mp hx
    subst x
    exact mem_coordinates.mpr ⟨v 0, mem_visited.mpr ⟨0, Nat.zero_le L, rfl⟩, hxu⟩
  have hb := new_coordinates_bound A v axis L (Finset.mem_singleton_self _) (by simp [A, hclose])
    hstep
  change (coordinates (visited v L) \ coordinates A).card ≤ _ at hb
  rw [Finset.card_sdiff_of_subset hsub, ha] at hb
  have hs := coincidence_count v axis L hstep
  have hi : ((Finset.range L).image axis).card ≤ L :=
    Finset.card_image_le.trans_eq (Finset.card_range L)
  rw [hcard] at hs
  have hca := Finset.card_le_card hsub
  rw [ha] at hca
  omega

end LorentzMirror.Escape.Coefficient
