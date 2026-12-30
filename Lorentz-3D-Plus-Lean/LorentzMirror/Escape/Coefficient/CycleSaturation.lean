import LorentzMirror.Escape.Coefficient.AxisTrailDeficit

namespace LorentzMirror.Escape.Coefficient

open Finset SimpleGraph

private theorem last_axis_before (v : ℕ → Site d) (axis : ℕ → Fin d) {L a b : ℕ}
    (hstep : ∀ j < L, ∀ i ≠ axis j, v (j+1) i = v j i) (hb : b ≤ L)
    (i : Fin d) (h : ∃ j, a ≤ j ∧ j < b ∧ axis j = i) :
    ∃ j, a ≤ j ∧ j < b ∧ axis j = i ∧ v (j+1) i = v b i := by
  classical
  let B := (range b).filter fun j => a ≤ j ∧ axis j = i
  obtain ⟨j,ha,hj,hi⟩ := h
  have he : B.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,ha,hi⟩⟩
  let k := B.max' he
  obtain ⟨hk,hka,hki⟩ := mem_filter.mp (max'_mem B he)
  have hkb := mem_range.mp hk
  have he' := fixed_to_end v axis (L := b) (fun j hj => hstep j (hj.trans_le hb))
    i (k+1) (by omega) (fun l hl hlb hli => by
      have hlB : l ∈ B := mem_filter.mpr ⟨mem_range.mpr hlb,by omega,hli⟩
      have := le_max' B l hlB
      omega)
  exact ⟨k,hka,hkb,hki,he'.symm⟩

/-- At saturation each used axis tags the next value of each of its steps.
Those tags are all distinct; the remaining coordinate values are precisely
the initial values on unused axes. -/
theorem saturated_cycle_arrival_injective (v : ℕ → Site d) (axis : ℕ → Fin d) (L : ℕ)
    (hclose : v L = v 0)
    (hstep : ∀ j < L, ∀ i ≠ axis j, v (j+1) i = v j i)
    (hsat : (coordinates (visited v L)).card + ((range L).image axis).card = L + d) :
    Set.InjOn (fun j => (axis j,v (j+1) (axis j))) (range L : Set ℕ) := by
  classical
  let R := range L
  let A := R.image axis
  let U : Finset (Fin d) := univ \ A
  let f := fun j => (axis j,v (j+1) (axis j))
  let g := fun i => (i,v 0 i)
  have hcover : coordinates (visited v L) ⊆ R.image f ∪ U.image g := by
    rintro ⟨i,u⟩ hx
    obtain ⟨x,hx,hu⟩ := mem_coordinates.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_visited.mp hx
    apply mem_union.mpr
    by_cases hi : i ∈ A
    · left
      by_cases hm : ∃ j, 0 ≤ j ∧ j < b ∧ axis j = i
      · obtain ⟨j,_,hj,hji,he⟩ := last_axis_before v axis hstep hb i hm
        exact mem_image.mpr ⟨j,mem_range.mpr (hj.trans_le hb),
          Prod.ext hji (by simpa [f,hji,hu] using he)⟩
      · have hroot := fixed_to_end v axis (L := b) (fun j hj => hstep j (hj.trans_le hb))
          i 0 (Nat.zero_le _) (fun j _ hj hji => hm ⟨j,Nat.zero_le _,hj,hji⟩)
        obtain ⟨j,hj,hji⟩ := mem_image.mp hi
        obtain ⟨k,_,hk,hki,he⟩ := last_axis_before v axis hstep (le_refl L) i
          ⟨j,Nat.zero_le _,mem_range.mp hj,hji⟩
        exact mem_image.mpr ⟨k,mem_range.mpr hk,
          Prod.ext hki (by simpa [f,hki,hclose,← hroot,hu] using he)⟩
    · right
      have hroot := fixed_to_end v axis (L := b) (fun j hj => hstep j (hj.trans_le hb))
        i 0 (Nat.zero_le _) (fun j _ hj hji => hi
          (mem_image.mpr ⟨j,mem_range.mpr (hj.trans_le hb),hji⟩))
      exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,Prod.ext rfl (hroot.symm.trans hu)⟩
  have hle := (card_le_card hcover).trans (card_union_le _ _)
  have hR : R.card = L := card_range _
  have hU : U.card = d - A.card := by simp [U,card_sdiff_of_subset (subset_univ A)]
  have hA : A.card ≤ d := by simpa using card_le_card (subset_univ A)
  have hg : (U.image g).card ≤ U.card := card_image_le
  have hf : (R.image f).card ≤ R.card := card_image_le
  have hs : (coordinates (visited v L)).card + A.card = L + d := hsat
  exact card_image_iff.mp (show (R.image f).card = R.card by omega)

/-- A tagged coordinate value occupies a single cyclic block when all arrival
tags are distinct. Between two occurrences one arc stays in that block. -/
theorem cyclic_coordinate_block (v : ℕ → Site d) (axis : ℕ → Fin d) {L a b : ℕ}
    (hclose : v L = v 0)
    (hstep : ∀ j < L, ∀ i ≠ axis j, v (j+1) i = v j i)
    (hinj : Set.InjOn (fun j => (axis j,v (j+1) (axis j))) (range L : Set ℕ))
    (hab : a ≤ b) (hb : b ≤ L) (i : Fin d) (heq : v a i = v b i) :
    (∀ j, a ≤ j → j < b → axis j ≠ i) ∨
      (∀ j < L, j < a ∨ b ≤ j → axis j ≠ i) := by
  classical
  by_cases hm : ∃ j, a ≤ j ∧ j < b ∧ axis j = i
  · right
    obtain ⟨j,hja,hjb,hji,hjv⟩ := last_axis_before v axis hstep hb i hm
    have hne (k : ℕ) (hk : k < L) (hki : axis k = i) (hkv : v (k+1) i = v b i)
        (hn : k ≠ j) : False := by
      apply hn
      exact hinj (mem_range.mpr hk) (mem_range.mpr (hjb.trans_le hb))
        (Prod.ext (hki.trans hji.symm) (by simp [hki,hji,hkv,hjv]))
    have hpre : ∀ k, k < a → axis k ≠ i := by
      intro k hk hki
      obtain ⟨l,_,hla,hli,hlv⟩ := last_axis_before v axis hstep (hab.trans hb) i
        ⟨k,Nat.zero_le _,hk,hki⟩
      exact hne l (hla.trans_le (hab.trans hb)) hli (hlv.trans heq) (by omega)
    have hv₀ := fixed_to_end v axis (L := a) (fun j hj => hstep j (hj.trans_le (hab.trans hb)))
      i 0 (Nat.zero_le _) (fun k _ hk => hpre k hk)
    intro k hk hs hki
    rcases hs with hka | hkb
    · exact hpre k hka hki
    · obtain ⟨l,hlb,hl,hli,hv⟩ := last_axis_before v axis hstep (le_refl L) i ⟨k,hkb,hk,hki⟩
      exact hne l hl hli (by rw [hv,hclose,← hv₀,heq]) (by omega)
  · exact Or.inl fun j hja hjb hji => hm ⟨j,hja,hjb,hji⟩


theorem cycle_arrival_injective_of_deficit_eq {G : SimpleGraph (Site d)} {u : Site d}
    (w : G.Walk u u) (hw : w.IsCycle) (hG : AxisAligned G) (hd : 0 < d)
    (hsat : deficit w.support.toFinset = (axesOf w hG hd).card) :
    Set.InjOn (fun j => (walkAxis w hG hd j,w.getVert (j+1) (walkAxis w hG hd j)))
      (range w.length : Set ℕ) := by
  classical
  have hL : 0 < w.length := by have := hw.three_le_length; omega
  have hclose : w.getVert w.length = w.getVert 0 := by simp
  have hi : Set.InjOn w.getVert (range w.length : Set ℕ) := by
    intro i hi j hj h
    exact hw.getVert_injOn'
      (show i ≤ w.length - 1 by have := mem_range.mp hi; omega)
      (show j ≤ w.length - 1 by have := mem_range.mp hj; omega) h
  have hcard : (visited w.getVert w.length).card = w.length := by
    rw [visited,range_add_one,image_insert,hclose,
      insert_eq_of_mem (mem_image.mpr ⟨0,mem_range.mpr hL,rfl⟩),
      card_image_of_injOn hi,card_range]
  apply saturated_cycle_arrival_injective _ _ _ hclose (fun _ h => walkAxis_off w hG hd h)
  rw [deficit,walk_support_visited,hcard] at hsat
  unfold axesOf at hsat
  change _ + ((range w.length).image (walkAxis w hG hd)).card = _
  omega

end LorentzMirror.Escape.Coefficient
