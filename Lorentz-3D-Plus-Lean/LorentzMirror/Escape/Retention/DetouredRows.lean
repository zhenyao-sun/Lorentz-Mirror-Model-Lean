import LorentzMirror.Escape.Retention.GridDetourCurrent

namespace LorentzMirror.Retention

open SimpleGraph SimpleGraphCurrent
open scoped Classical BigOperators

variable {A R : Type*} [Fintype A] [Fintype R]
  (G : SimpleGraph A) (T : SimpleGraph R) (deleted : Finset (A × R))

local notation "Survivor" => {x : A × R // x ∉ deleted}

noncomputable abbrev survivorGraph : SimpleGraph Survivor := (G □ T).induce {x | x ∉ deleted}

def RowIntact (r : R) : Prop := ∀ a : A, (a,r) ∉ deleted

private def rowEmbed (r : R) (h : RowIntact deleted r) : A → Survivor := fun a => ⟨(a,r),h a⟩

private def rowHom (r : R) (h : RowIntact deleted r) :
    G →g survivorGraph G T deleted :=
  ⟨rowEmbed deleted r h,fun he => Or.inl ⟨he,rfl⟩⟩

private theorem rowHom_injective (r : R) (h : RowIntact deleted r) :
    Function.Injective (rowHom G T deleted r h) := fun _ _ he =>
  congrArg (fun x : Survivor => x.val.1) he

private theorem rowRoute_support (r : R) (h : RowIntact deleted r) {a b : A}
    (p : G.Walk a b)
    {e : (survivorGraph G T deleted).edgeSet}
    (he : e ∈ (ofWalk (survivorGraph G T deleted) (p.map (rowHom G T deleted r h))).edges) :
    (edgeTail (survivorGraph G T deleted) e).val.2 = r := by
  let H := survivorGraph G T deleted
  have hh := List.mem_map_of_mem (f := (Subtype.val : H.edgeSet → Sym2 Survivor)) he
  rw [ofWalk_edges,Walk.edges_map] at hh
  obtain ⟨z,_,hz⟩ := List.mem_map.mp hh
  obtain ⟨⟨u,v⟩,huv⟩ := Sym2.mk_surjective z
  have hv : s(rowEmbed deleted r h u,rowEmbed deleted r h v) = e.val := by
    rw [← hz, ← huv]
    rfl
  rw [← edge_mk_tail_head H e] at hv
  rcases (Sym2.mk_eq_mk_iff (p := (rowEmbed deleted r h u,rowEmbed deleted r h v))
    (q := (edgeTail H e,edgeHead H e))).mp hv with hp | hp
  · exact (congrArg (fun p : Survivor × Survivor => p.1.val.2) hp).symm
  · exact (congrArg (fun p : Survivor × Survivor => p.2.val.2) hp).symm

/-- Transport within an intact row, with explicit support in that row.
The energy is bounded by the row diameter times squared total mass. -/
theorem intactRow_current (r : R) (hr : RowIntact deleted r) {N : ℕ}
    {I : Type*} [Fintype I] (h : HasWalkBound G N)
    (source target : I → A) (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∃ J : (survivorGraph G T deleted).edgeSet → ℝ,
      (∀ e, (edgeTail (survivorGraph G T deleted) e).val.2 ≠ r → J e = 0) ∧
      (∀ x, currentDivergence
        (edgeTail (survivorGraph G T deleted)) (edgeHead (survivorGraph G T deleted)) J x =
          (∑ i, if rowEmbed deleted r hr (source i) = x then m i else 0) -
            ∑ i, if rowEmbed deleted r hr (target i) = x then m i else 0) ∧
      ∑ e, (J e)^2 ≤ (N : ℝ) * (∑ i, m i)^2 := by
  let H := survivorGraph G T deleted
  let p (i : I) := (h (source i) (target i)).choose
  let q (i : I) := (p i).toPath.val.map (rowHom G T deleted r hr)
  let route (i : I) := ofWalk H (q i)
  have hsimple (i : I) : (route i).edges.Nodup := by
    apply List.Nodup.of_map (Subtype.val : H.edgeSet → Sym2 Survivor)
    rw [ofWalk_edges]
    exact ((Walk.isTrail_map_iff_of_injective (rowHom_injective G T deleted r hr)).mpr
      (p i).toPath.property.isTrail).edges_nodup
  have hlength (i : I) : (route i).edges.length ≤ N := by
    rw [ofWalk_length,Walk.length_map]
    exact (p i).length_bypass_le_length.trans (h (source i) (target i)).choose_spec
  refine ⟨CurrentRoute.routedCurrent route m, ?_, ?_,
    CurrentRoute.routedCurrent_energy_mass route m N hm hsimple hlength⟩
  swap
  · intro x
    have h := CurrentRoute.routedCurrent_divergence route m x
    have happ (a : A) : rowHom G T deleted r hr a = rowEmbed deleted r hr a := rfl
    simp only [happ] at h
    convert h using 3 <;> first | rfl | split
    all_goals first
      | exact (ite_eq_left (by assumption)).symm
      | exact (ite_eq_right (by assumption)).symm
  intro e he
  unfold CurrentRoute.routedCurrent
  apply Finset.sum_eq_zero
  intro i _
  rw [(route i).unit_eq_zero_of_notMem (fun hi =>
    he (rowRoute_support G T deleted r hr (p i).toPath.val hi)),mul_zero]

private theorem badRows_card_le :
    (Finset.univ.filter fun r : R => ¬RowIntact deleted r).card ≤ deleted.card := by
  classical
  have hh : (Finset.univ.filter fun r : R => ¬RowIntact deleted r) = deleted.image Prod.snd := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,RowIntact,not_forall,
      not_not,Prod.exists]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,r,ha,rfl⟩,fun ⟨a,b,hab,hb⟩ => ⟨a,hb ▸ hab⟩⟩
  rw [hh]
  exact Finset.card_image_le


/-- Superpose the normal row transports through the surviving vertices.
Intact rows use disjoint edge sets. Only rows meeting a deleted child
use the rectangular detour bound. The formulation gives the exact
pushed source and target measures, before the deleted-child correction. -/
theorem detouredRows_current {N M : ℕ}
    {I : Type*} [Fintype I]
    (hN : HasWalkBound G N) (hM : HasWalkBound (survivorGraph G T deleted) M)
    (redirect : A × R → Survivor)
    (hid : ∀ x (hx : x ∉ deleted), redirect x = ⟨x,hx⟩)
    (source target : I → A) (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∃ J : (survivorGraph G T deleted).edgeSet → ℝ,
      (∀ x, currentDivergence
        (edgeTail (survivorGraph G T deleted)) (edgeHead (survivorGraph G T deleted)) J x =
          ∑ r, ((∑ i, if redirect (source i,r) = x then m i else 0) -
            ∑ i, if redirect (target i,r) = x then m i else 0)) ∧
      ∑ e, (J e)^2 ≤
        2 * ((Fintype.card R : ℝ) * N + (deleted.card : ℝ)^2 * M) * (∑ i, m i)^2 := by
  let H := survivorGraph G T deleted
  let d (r : R) (x : Survivor) :=
    (∑ i, if redirect (source i,r) = x then m i else 0) -
      ∑ i, if redirect (target i,r) = x then m i else 0
  let q := (∑ i, m i)^2
  have row (r : R) : ∃ J : H.edgeSet → ℝ,
      (∀ e, RowIntact deleted r → (edgeTail H e).val.2 ≠ r → J e = 0) ∧
      (∀ x, currentDivergence (edgeTail H) (edgeHead H) J x = d r x) ∧
      ∑ e, (J e)^2 ≤ (if RowIntact deleted r then (N : ℝ) else M) * q := by
    by_cases hr : RowIntact deleted r
    · obtain ⟨J,hs,hd,hE⟩ := intactRow_current G T deleted r hr hN source target m hm
      refine ⟨J,fun e _ => hs e,fun x => ?_,by simpa [q,hr] using hE⟩
      have he (z : A) : redirect (z,r) = rowEmbed deleted r hr z := hid _ (hr z)
      convert hd x using 3 <;> simp_all [d,he]
    · obtain ⟨J,hd,hE⟩ := exists_transport_of_walkBound H hM
        (fun i => redirect (source i,r)) (fun i => redirect (target i,r)) m hm
      refine ⟨J,fun _ hh => (hr hh).elim,fun x => ?_,?_⟩
      · unfold d
        convert hd x using 3 <;> first | rfl | (ext e; simp) | (split <;> simp_all)
      · rw [ite_eq_right hr]
        convert hE using 2 <;> ext z <;> simp
  choose J hsupport hdiv henergy using row
  let good (r : R) (e : H.edgeSet) : ℝ := if RowIntact deleted r then J r e else 0
  let bad (r : R) (e : H.edgeSet) : ℝ := if RowIntact deleted r then 0 else J r e
  have hgood (e : H.edgeSet) :
      (Finset.univ.filter fun r => good r e ≠ 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr s hs
    have atRow (t : R) (ht : t ∈ Finset.univ.filter fun r => good r e ≠ 0) :
        (edgeTail H e).val.2 = t := by
      have hne := (Finset.mem_filter.mp ht).2
      have ht' : RowIntact deleted t := by
        by_contra nh
        exact hne (by simp [good,nh])
      by_contra nh
      exact hne (by simp [good,ht',hsupport t e ht' nh])
    exact (atRow r hr).symm.trans (atRow s hs)
  have hbad (e : H.edgeSet) :
      (Finset.univ.filter fun r => bad r e ≠ 0).card ≤ deleted.card := by
    apply (Finset.card_le_card (t := Finset.univ.filter fun r => ¬RowIntact deleted r) ?_).trans
      (badRows_card_le deleted)
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hh => ?_⟩
    exact (Finset.mem_filter.mp hr).2 (by simp [bad,hh])
  have hGoodSum : ∑ r, ∑ e, (good r e)^2 ≤ (Fintype.card R : ℝ) * N * q := by
    calc
      _ ≤ ∑ _ : R, (N : ℝ) * q := by
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hr : RowIntact deleted r
        · simpa [good,hr] using henergy r
        · simp [good,hr,q] <;> positivity
      _ = _ := by simp [mul_assoc]
  have hBadSum : ∑ r, ∑ e, (bad r e)^2 ≤ (deleted.card : ℝ) * M * q := by
    let f : Finset R := Finset.univ.filter fun r => ¬RowIntact deleted r
    have he : (∑ r, ∑ e, (bad r e)^2) = ∑ r ∈ f, ∑ e, (J r e)^2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : RowIntact deleted r <;> simp [bad,f,hr]
    rw [he]
    calc
      _ ≤ ∑ _ ∈ f, (M : ℝ) * q := by
        refine Finset.sum_le_sum fun r hr => ?_
        simpa only [ite_eq_right (Finset.mem_filter.mp hr).2] using henergy r
      _ = (f.card : ℝ) * M * q := by simp [mul_assoc]
      _ ≤ _ := by
        gcongr
        exact_mod_cast badRows_card_le deleted
  have hg := (current_superposition_energy good 1 hgood).trans (by simpa using hGoodSum)
  have hb := (current_superposition_energy bad deleted.card hbad).trans
    (mul_le_mul_of_nonneg_left hBadSum (Nat.cast_nonneg _))
  have hsplit (e : H.edgeSet) : (∑ r, J r e) = (∑ r, good r e) + ∑ r, bad r e := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : RowIntact deleted r <;> simp [good,bad,hr]
  refine ⟨fun e => ∑ r, J r e,fun x => ?_,?_⟩
  · rw [currentDivergence_sum]
    exact Finset.sum_congr rfl fun r _ => hdiv r x
  · calc
      _ ≤ ∑ e, 2 * ((∑ r, good r e)^2 + (∑ r, bad r e)^2) := by
        refine Finset.sum_le_sum fun e _ => ?_
        simp only [hsplit]
        nlinarith [sq_nonneg ((∑ r, good r e)-(∑ r, bad r e))]
      _ = 2 * ((∑ e, (∑ r, good r e)^2) + ∑ e, (∑ r, bad r e)^2) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib]
      _ ≤ _ := by
        have h := add_le_add hg hb
        change _ ≤ 2 * ((Fintype.card R : ℝ) * N + (deleted.card : ℝ)^2 * M) * q
        linarith [mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)]

end LorentzMirror.Retention
