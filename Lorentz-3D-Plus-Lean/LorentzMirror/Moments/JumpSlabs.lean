import LorentzMirror.Moments.JumpFootprint

namespace LorentzMirror.Moments

/-- A nearest-neighbor crossing of two integer coordinate levels
contains a crossing confined between the levels. Use the last visit
to the lower level before the first visit to the upper level. -/
theorem confined_slab_crossing (x : ℕ → ℤ) (n : ℕ) {a b : ℤ} (hab : a < b)
    (hstart : x 0 ≤ a) (hend : b ≤ x n)
    (hstep : ∀ i < n, x (i + 1) ≤ x i + 1) :
    ∃ l r : ℕ, l < r ∧ r ≤ n ∧ x l = a ∧ x r = b ∧
      ∀ i, l ≤ i → i ≤ r → a ≤ x i ∧ x i ≤ b := by
  classical
  have hex : ∃ i, b ≤ x i := ⟨n, hend⟩
  let r := Nat.find hex
  have hr : b ≤ x r := Nat.find_spec hex
  have hrn : r ≤ n := Nat.find_min' hex hend
  have hrmin (i : ℕ) (hi : i < r) : x i < b := by
    exact lt_of_not_ge (Nat.find_min hex hi)
  have hrpos : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    rw [hz] at hr
    omega
  have hrex : x r = b := by
    have hi := hrmin (r - 1) (by omega)
    have hs := hstep (r - 1) (by omega)
    rw [show r - 1 + 1 = r by omega] at hs
    omega
  let prior := (Finset.range r).filter (fun i => x i ≤ a)
  have hp : prior.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrpos, hstart⟩⟩
  let l := prior.max' hp
  have hlm : l ∈ prior := Finset.max'_mem _ _
  have hl : l < r ∧ x l ≤ a := by
    simpa only [prior, Finset.mem_filter, Finset.mem_range] using hlm
  have hafter (i : ℕ) (hli : l < i) (hir : i < r) : a < x i := by
    by_contra! ha
    have hi : i ∈ prior := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, ha⟩
    exact (not_lt_of_ge (Finset.le_max' prior i hi)) hli
  have hlex : x l = a := by
    have hs := hstep l (hl.1.trans_le hrn)
    by_cases he : l + 1 = r
    · rw [he, hrex] at hs
      omega
    · have hi := hafter (l + 1) (by omega) (by omega)
      omega
  refine ⟨l, r, hl.1, hrn, hlex, hrex, fun i hli hir => ?_⟩
  rcases eq_or_lt_of_le hli with rfl | hli
  · exact ⟨hlex.ge, (hrmin l hl.1).le⟩
  · rcases eq_or_lt_of_le hir with rfl | hir
    · exact ⟨hab.le.trans hr, hrex.le⟩
    · exact ⟨(hafter i hli hir).le, (hrmin i hir).le⟩

/-- Two separated coordinate slabs each have a confined crossing.
Take the second crossing first and search its prefix for the first
crossing. Their lattice sites belong to disjoint slabs. -/
theorem two_confined_slab_crossings (x : ℕ → ℤ) (n : ℕ) {a b c f : ℤ}
    (hab : a < b) (hbc : b < c) (hcf : c < f) (hstart : x 0 ≤ a) (hend : f ≤ x n)
    (hstep : ∀ i < n, x (i + 1) ≤ x i + 1) :
    ∃ l r l' r' : ℕ, l < r ∧ r < l' ∧ l' < r' ∧ r' ≤ n ∧
      x l = a ∧ x r = b ∧ x l' = c ∧ x r' = f ∧
      (∀ i, l ≤ i → i ≤ r → a ≤ x i ∧ x i ≤ b) ∧
      (∀ i, l' ≤ i → i ≤ r' → c ≤ x i ∧ x i ≤ f) := by
  obtain ⟨l', r', hlr', hrn', hl', hr', hconf'⟩ :=
    confined_slab_crossing x n hcf (hstart.trans (hab.le.trans hbc.le)) hend hstep
  have hend' : b ≤ x l' := hbc.le.trans hl'.ge
  obtain ⟨l, r, hlr, hrl', hl, hr, hconf⟩ :=
    confined_slab_crossing x l' hab hstart hend'
      (fun i hi => hstep i (hi.trans (hlr'.trans_le hrn')))
  have hlt : r < l' := by
    apply lt_of_le_of_ne hrl'
    intro h
    rw [h] at hr
    exact hbc.ne (hr.symm.trans hl')
  exact ⟨l, r, l', r', hlr, hlt, hlr', hrn', hl, hr, hl', hr', hconf, hconf'⟩

/-- Among `card Bad + 2` separated candidate slabs, at least two
avoid every projected hole. A hole has width at most `w`, and the
candidate slabs have width `3w` and gaps larger than `w`.
This permits fixed candidates in the multiscale trimming step. -/
theorem two_slabs_away_from_holes {Bad : Type*} [Fintype Bad] (lower upper : Bad → ℤ)
    (a w : ℤ) (hw : 0 < w) (hwidth : ∀ k, upper k ≤ lower k + w) :
    let start := fun i : Fin (Fintype.card Bad + 2) => a + (i.val : ℤ) * (4 * w + 1)
    let finish := fun i => start i + 3 * w
    ∃ i j : Fin (Fintype.card Bad + 2), i < j ∧
      (∀ k, finish i < lower k ∨ upper k < start i) ∧
      (∀ k, finish j < lower k ∨ upper k < start j) := by
  classical
  intro start finish
  let intersects (i : Fin (Fintype.card Bad + 2)) (k : Bad) :=
    lower k ≤ finish i ∧ start i ≤ upper k
  have hone (k : Bad) : ∀ i j, intersects i k → intersects j k → i = j := by
    intro i j hi hj
    have hgap {i j : Fin (Fintype.card Bad + 2)} (h : i < j) : finish i + w < start j := by
      have hi' : (i.val : ℤ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
      have hmul := mul_le_mul_of_nonneg_right hi' (show 0 ≤ 4 * w + 1 by omega)
      dsimp [finish, start]
      nlinarith only [hmul]
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((not_lt_of_ge (hj.2.trans ((hwidth k).trans (add_le_add_left hi.1 _)))) (hgap h))
    · exact h
    · exact False.elim ((not_lt_of_ge (hi.2.trans ((hwidth k).trans (add_le_add_left hj.1 _)))) (hgap h))
  let bad := Finset.univ.filter (fun i => ∃ k, intersects i k)
  let good := Finset.univ.filter (fun i => ¬ ∃ k, intersects i k)
  have hwit (i : bad) : ∃ k, intersects i.val k := (Finset.mem_filter.mp i.property).2
  let pick (i : bad) : Bad := (hwit i).choose
  have hp : Function.Injective pick := by
    intro i j h
    apply Subtype.ext
    have hi : intersects i.val (pick i) := (hwit i).choose_spec
    have hj : intersects j.val (pick j) := (hwit j).choose_spec
    rw [← h] at hj
    exact hone (pick i) _ _ hi hj
  have hb : bad.card ≤ Fintype.card Bad := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick hp
  have he : bad.card + good.card = Fintype.card Bad + 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (Fintype.card Bad + 2)))) (fun i => ∃ k, intersects i k)
  have htwo : 1 < good.card := by omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp htwo
  have hf (p : Fin (Fintype.card Bad + 2)) (hp : p ∈ good) :
      ∀ k, finish p < lower k ∨ upper k < start p := by
    intro k
    by_contra! h
    exact (Finset.mem_filter.mp hp).2 ⟨k, h⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, hf i hi, hf j hj⟩
  · exact ⟨j, i, h, hf j hj, hf i hi⟩

namespace CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- The lattice site of the dart, using the adjacent physical site at
a terminal. Appending a terminal's half-bond changes no site
coordinate in this convention. -/
def dartSite : V.Dart → Site d
  | .inl x => x.1.val
  | .inr t => t.val.1.val

theorem dartSite_exposedTurn (a : V.Dart) :
    V.dartSite (V.exposedTurn ω core a) = V.dartSite a := by
  classical
  cases a with
  | inr => rfl
  | inl x => by_cases hx : x.1.val ∈ core <;> simp [exposedTurn, hx, scatter, dartSite]

private theorem dartSite_cross_bounds (a : V.Dart) (i : Fin d) :
    V.dartSite a i - 1 ≤ V.dartSite (V.cross a) i ∧
      V.dartSite (V.cross a) i ≤ V.dartSite a i + 1 := by
  classical
  cases a with
  | inr t => simp [cross, dartSite]
  | inl x =>
    by_cases hx : V.IsTerminated x
    · simp [cross, dartSite, hx]
    · simp only [cross, dite_eq_right hx, dartSite, PortAt.neighbor, Pi.add_apply]
      rcases x with ⟨s, j, b⟩
      by_cases hij : i = j <;> cases b <;> simp [Port.displacement, hij] <;> omega

/-- A coordinate changes by at most one during each elementary
crossing of the actual compressed physical route. -/
theorem jumpSite_step_bounds (e : V.Jump ω core) (i : Fin d) (k : ℕ) :
    let A := V.alternating ω core
    let x := fun j => V.dartSite (A.step^[j] e.val).val i
    x k - 1 ≤ x (k + 1) ∧ x (k + 1) ≤ x k + 1 := by
  intro A x
  have he : x (k + 1) = V.dartSite (V.cross (A.step^[k] e.val).val) i := by
    change V.dartSite (A.step^[k + 1] e.val).val i = _
    rw [Function.iterate_succ_apply']
    exact congrFun (V.dartSite_exposedTurn ω core (V.cross (A.step^[k] e.val).val)) i
  rw [he]
  exact V.dartSite_cross_bounds (A.step^[k] e.val).val i

/-- On an actual labelled jump, if an axial coordinate crosses two
integer planes before its first stop, a contiguous subroute stays
inside the intervening slab and realizes both endpoints. -/
theorem jump_confined_slab_crossing (e : V.Jump ω core) (i : Fin d)
    (k n : ℕ) (hn : k + n < (V.alternating ω core).length e)
    {a b : ℤ} (hab : a < b)
    (hstart : V.dartSite (V.route ω core e ⟨k, by omega⟩) i ≤ a)
    (hend : b ≤ V.dartSite (V.route ω core e ⟨k + n, hn⟩) i) :
    ∃ l r : Fin ((V.alternating ω core).length e),
      k ≤ l.val ∧ l.val < r.val ∧ r.val ≤ k + n ∧
      V.dartSite (V.route ω core e l) i = a ∧
      V.dartSite (V.route ω core e r) i = b ∧
      ∀ j : Fin ((V.alternating ω core).length e), l ≤ j → j ≤ r →
        a ≤ V.dartSite (V.route ω core e j) i ∧ V.dartSite (V.route ω core e j) i ≤ b := by
  let A := V.alternating ω core
  let x (j : ℕ) := V.dartSite (A.step^[k + j] e.val).val i
  obtain ⟨l, r, hlr, hrn, hl, hr, hwithin⟩ :=
    confined_slab_crossing x n hab (by simpa [x, route] using hstart) hend
      (fun j _ => by simpa only [x, Nat.add_assoc] using (V.jumpSite_step_bounds ω core e i (k + j)).2)
  let left : Fin ((V.alternating ω core).length e) := ⟨k + l, by omega⟩
  let right : Fin ((V.alternating ω core).length e) := ⟨k + r, by omega⟩
  refine ⟨left, right, Nat.le_add_right _ _, ?_, ?_, hl, hr, ?_⟩
  · change k + l < k + r
    omega
  · change k + r ≤ k + n
    omega
  intro j hlj hjr
  have hlj' : k + l ≤ j.val := hlj
  have hjr' : j.val ≤ k + r := hjr
  have he := hwithin (j.val - k) (by omega) (by omega)
  simpa only [x, route, show k + (j.val - k) = j.val by omega] using he

/-- An actual long labelled jump contains two contiguous crossings
of disjoint width-(3w) slabs avoiding every projected hole of width
at most (w). Later trimming can be confined to these two subroutes. -/
theorem jump_two_slabs_away_from_holes (e : V.Jump ω core) (i : Fin d)
    (k n : ℕ) (hn : k + n < (V.alternating ω core).length e)
    {Bad : Type*} [Fintype Bad] (lower upper : Bad → ℤ)
    (a w : ℤ) (hw : 0 < w) (hwidth : ∀ j, upper j ≤ lower j + w)
    (hstart : V.dartSite (V.route ω core e ⟨k, by omega⟩) i ≤ a)
    (hend : a + ((Fintype.card Bad : ℤ) + 1) * (4 * w + 1) + 3 * w ≤
      V.dartSite (V.route ω core e ⟨k + n, hn⟩) i) :
    let A := V.alternating ω core
    let x := fun j => V.dartSite (A.step^[k + j] e.val).val i
    ∃ (l r l' r' : ℕ) (u v : ℤ),
      l < r ∧ r < l' ∧ l' < r' ∧ r' ≤ n ∧ u + 3 * w < v ∧
      x l = u ∧ x r = u + 3 * w ∧ x l' = v ∧ x r' = v + 3 * w ∧
      (∀ j, l ≤ j → j ≤ r → u ≤ x j ∧ x j ≤ u + 3 * w) ∧
      (∀ j, l' ≤ j → j ≤ r' → v ≤ x j ∧ x j ≤ v + 3 * w) ∧
      (∀ j, u + 3 * w < lower j ∨ upper j < u) ∧
      (∀ j, v + 3 * w < lower j ∨ upper j < v) := by
  intro A x
  obtain ⟨j, j', hj, havoid, havoid'⟩ := two_slabs_away_from_holes lower upper a w hw hwidth
  let u := a + (j.val : ℤ) * (4 * w + 1)
  let v := a + (j'.val : ℤ) * (4 * w + 1)
  have hu : x 0 ≤ u := by
    have h : x 0 ≤ a := by simpa [x, route] using hstart
    refine h.trans ?_
    have hmul := mul_nonneg (Nat.cast_nonneg j.val : (0 : ℤ) ≤ j.val)
      (show 0 ≤ 4 * w + 1 by omega)
    dsimp [u]
    linarith only [hmul]
  have hv : v + 3 * w ≤ x n := by
    have hi : (j'.val : ℤ) ≤ (Fintype.card Bad : ℤ) + 1 := by
      have h : j'.val ≤ Fintype.card Bad + 1 := by have hj := j'.isLt; omega
      exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_right hi (show 0 ≤ 4 * w + 1 by omega)
    exact (show v + 3 * w ≤ _ from by dsimp [v]; linarith only [hh]).trans hend
  have huv : u + 3 * w < v := by
    have hi : (j.val : ℤ) + 1 ≤ j'.val := by exact_mod_cast Nat.succ_le_of_lt hj
    have hh := mul_le_mul_of_nonneg_right hi (show 0 ≤ 4 * w + 1 by omega)
    dsimp [u, v]
    nlinarith only [hh, hw]
  obtain ⟨l, r, l', r', hlr, hrr', hlr', hrn, hl, hr, hl', hr', hstay, hstay'⟩ :=
    two_confined_slab_crossings x n (show u < u + 3 * w by omega) huv
      (show v < v + 3 * w by omega) hu hv
      (fun j _ => by simpa only [x, Nat.add_assoc] using (V.jumpSite_step_bounds ω core e i (k + j)).2)
  exact ⟨l, r, l', r', u, v, hlr, hrr', hlr', hrn, huv, hl, hr, hl', hr', hstay, hstay', havoid, havoid'⟩

end CutVolume
end LorentzMirror.Moments
