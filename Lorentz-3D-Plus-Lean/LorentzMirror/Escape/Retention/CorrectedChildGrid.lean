import LorentzMirror.Escape.Retention.JoinedChildGrid
import LorentzMirror.Escape.Retention.RestrictedCorrection

namespace LorentzMirror.Retention

open SimpleGraph SimpleGraphCurrent
open scoped Classical BigOperators

variable (b n : ℕ) (deleted : Finset (Child b n))

private abbrev Base := Fin b × Row b n
private abbrev Live := {x : Child b n // x ∉ deleted}

private def isSide (left : Bool) (x : Child b n) : Prop := (x.1.val < b ↔ left = true)

private def sideEmbedding (left : Bool) : Base b n ↪ Child b n where
  toFun x := (if left then leftIndex b x.1 else rightIndex b x.1,x.2)
  inj' := by
    intro x z h
    apply Prod.ext
    · apply Fin.ext
      have he := congrArg (fun y : Child b n => y.1.val) h
      cases left <;> simpa [leftIndex,rightIndex] using he
    · exact congrArg (fun z : Child b n => z.2) h

private theorem sideEmbedding_isSide (left : Bool) (x : Base b n) :
    isSide b n left (sideEmbedding b n left x) := by
  have hx := x.1.isLt
  cases left <;> simp [isSide,sideEmbedding,leftIndex,rightIndex] <;> omega

private theorem sideEmbedding_surj (left : Bool) (x : Child b n) (h : isSide b n left x) :
    ∃ z, sideEmbedding b n left z = x := by
  rcases x with ⟨k,r⟩
  have hk := k.isLt
  cases left with
  | true =>
    have hb : k.val < b := h.mpr rfl
    refine ⟨(⟨k.val,hb⟩,r),Prod.ext (Fin.ext rfl) rfl⟩
  | false =>
    have hb : b ≤ k.val := Nat.le_of_not_gt (fun he => Bool.noConfusion (h.mp he))
    let z : Fin b := ⟨k.val-b,by omega⟩
    refine ⟨(z,r),Prod.ext (Fin.ext ?_) rfl⟩
    change b+(k.val-b) = k.val
    omega

noncomputable def survivingSide (left : Bool) : Finset (Live b n deleted) :=
  Finset.univ.filter fun x => isSide b n left x.val

private noncomputable def liveSideEquiv (left : Bool) :
    {x : Base b n // sideEmbedding b n left x ∉ deleted} ≃
      ↥(survivingSide b n deleted left) :=
  Equiv.ofBijective
    (fun x => ⟨⟨sideEmbedding b n left x.val,x.property⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,sideEmbedding_isSide b n left x.val⟩⟩)
    ⟨fun x y h => Subtype.ext ((sideEmbedding b n left).injective
      (congrArg (fun z : ↥(survivingSide b n deleted left) => z.val.val) h)),
      fun y => by
        have hs := (Finset.mem_filter.mp y.property).2
        obtain ⟨z,hz⟩ := sideEmbedding_surj b n left y.val.val hs
        exact ⟨⟨z,fun h => y.val.property (hz ▸ h)⟩,
          Subtype.ext (Subtype.ext hz)⟩⟩

private theorem sideEmbedding_adj (left : Bool) {x y : Base b n}
    (h : (pathGraph b □ gridCoordinatesGraph b (n+2)).Adj x y) :
    (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj
      (sideEmbedding b n left x) (sideEmbedding b n left y) := by
  rcases h with ⟨hord,hrow⟩ | ⟨hind,hgrid⟩
  · refine Or.inl ⟨?_,hrow⟩
    rw [pathGraph_adj] at hord ⊢
    cases left <;> simp [sideEmbedding,leftIndex,rightIndex] <;> omega
  · exact Or.inr ⟨hind,congrArg (fun i => if left then leftIndex b i else rightIndex b i) hgrid⟩

/-- Any two surviving children of one parent can be joined inside
that parent, even after the deletion of two children from the joined
rectangle. The connecting route stays inside the surviving side. -/
theorem survivingSide_reachable (left : Bool) (hb : 3 ≤ b) (hD : deleted.card ≤ 2)
    (x y : ↥(survivingSide b n deleted left)) :
    Relation.ReflTransGen
      (fun u v : ↥(survivingSide b n deleted left) =>
        (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj u.val.val v.val.val) x y := by
  let missing := Finset.univ.filter (fun z : Base b n => sideEmbedding b n left z ∈ deleted)
  have hmissing : missing.card ≤ 2 :=
    (Finset.card_le_card_of_injOn (sideEmbedding b n left)
      (fun _ hz => (Finset.mem_filter.mp hz).2)
      (fun _ _ _ _ h => (sideEmbedding b n left).injective h)).trans hD
  have hlive (z : Base b n) : z ∉ missing ↔ sideEmbedding b n left z ∉ deleted := by
    simp [missing]
  let e := liveSideEquiv b n deleted left
  let lift (z : {z : Base b n // z ∉ missing}) :=
    e ⟨z.val,(hlive z.val).mp z.property⟩
  let xx : {z : Base b n // z ∉ missing} :=
    ⟨(e.symm x).val,(hlive _).mpr (e.symm x).property⟩
  let yy : {z : Base b n // z ∉ missing} :=
    ⟨(e.symm y).val,(hlive _).mpr (e.symm y).property⟩
  obtain ⟨w,_⟩ := rectangularGrid_delete_two_walk_bound b b n hb (by omega) missing hmissing xx yy
  have hw {u v : {z : Base b n // z ∉ missing}}
      (w : ((pathGraph b □ gridCoordinatesGraph b (n+2)).induce {z | z ∉ missing}).Walk u v) :
      Relation.ReflTransGen (fun i j : ↥(survivingSide b n deleted left) =>
        (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj i.val.val j.val.val) (lift u) (lift v) := by
    induction w with
    | nil => exact .refl
    | @cons u z v had _ ih =>
      have he : (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj
          (lift u).val.val (lift z).val.val := by
        change (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj
          (sideEmbedding b n left u.val) (sideEmbedding b n left z.val)
        exact sideEmbedding_adj b n left had
      exact ih.head he
  have hxx : lift xx = x := by
    change e (e.symm x) = x
    exact e.apply_symm_apply x
  have hyy : lift yy = y := by
    change e (e.symm y) = y
    exact e.apply_symm_apply y
  simpa only [hxx,hyy] using hw w

private theorem sameParent_of_side {left : Bool} (x z : Base b n) :
    sameParent b n (sideEmbedding b n left x) (sideEmbedding b n left z) :=
  (sideEmbedding_isSide b n left x).trans (sideEmbedding_isSide b n left z).symm

private theorem side_report (left : Bool) (hb : 3 ≤ b) (hD : deleted.card ≤ 2)
    (hOne : ∀ x ∈ deleted, ∀ y ∈ deleted, sameParent b n x y → x=y) :
    let S := survivingSide b n deleted left
    let f := joinedRedirect b n deleted hb hD ∘ sideEmbedding b n left
    (∃ e : Base b n ≃ ↥S, ∀ a, f a = (e a).val) ∨
      ∃ (e : Base b n ≃ Unit ⊕ ↥S) (y : Live b n deleted), y ∈ S ∧
        f (e.symm (.inl ())) = y ∧ ∀ a : ↥S, f (e.symm (.inr a)) = a.val := by
  classical
  intro S f
  let live (x : Base b n) := sideEmbedding b n left x ∉ deleted
  let g := liveSideEquiv b n deleted left
  have hmem (x : Base b n) : f x ∈ S := by
    change joinedRedirect b n deleted hb hD (sideEmbedding b n left x) ∈ survivingSide b n deleted left
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(joinedRedirect_sameParent b n deleted hb hD _).symm.trans
      (sideEmbedding_isSide b n left x)⟩
  have hid (z : {x // live x}) : f z.val = (g z).val := by
    change joinedRedirect b n deleted hb hD (sideEmbedding b n left z.val) = _
    rw [joinedRedirect,dite_eq_left z.property]
    rfl
  by_cases hex : ∃ a, ¬ live a
  · obtain ⟨a,ha⟩ := hex
    let u : {x // ¬ live x} ≃ Unit :=
      ⟨fun _ => (),fun _ => ⟨a,ha⟩,fun x => by
        apply Subtype.ext
        apply (sideEmbedding b n left).injective
        exact (hOne _ (Classical.not_not.mp x.property) _ (Classical.not_not.mp ha)
          (sameParent_of_side b n x.val a)).symm,fun _ => rfl⟩
    let e := (Equiv.sumCompl live).symm.trans
      ((g.sumCongr u).trans (Equiv.sumComm _ _))
    have hright (x : ↥S) : e.symm (.inr x) = (g.symm x).val := rfl
    exact Or.inr ⟨e,f (e.symm (.inl ())),hmem _,rfl,fun x => by
      rw [hright,hid,Equiv.apply_symm_apply]⟩
  · have h : ∀ a, live a := fun a => Classical.not_not.mp (fun hh => hex ⟨a,hh⟩)
    let i : Base b n ≃ {x // live x} :=
      ⟨fun a => ⟨a,h a⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    exact Or.inl ⟨i.trans g,fun a => hid (i a)⟩

/-- One actual fine-grid transfer between the uniform good-child
distributions of two adjacent parents, allowing one missing child in
each parent. The divergence includes both child-mass corrections. -/
theorem correctedChildGrid_current (hb : 3 ≤ b) (hD : deleted.card ≤ 2)
    (hOne : ∀ x ∈ deleted, ∀ y ∈ deleted, sameParent b n x y → x=y) :
    let H := survivorGraph (pathGraph (2*b)) (gridCoordinatesGraph b (n+2)) deleted
    let rows : ℝ := Fintype.card (Row b n)
    let M : ℕ := 2*(2*b) + (n+2)*(b-1)
    ∃ J : H.edgeSet → ℝ,
      (∀ x, currentDivergence (edgeTail H) (edgeHead H) J x =
        uniformOn (survivingSide b n deleted true) x -
        uniformOn (survivingSide b n deleted false) x) ∧
      ∑ e, (J e)^2 ≤ 3 * ((4+8*((n : ℝ)+6))*b/rows +
        2*(M : ℝ)/((b : ℝ)*rows)^2) := by
  intro H rows M
  let rho := joinedRedirect b n deleted hb hD
  let f (left : Bool) := rho ∘ sideEmbedding b n left
  have hM : HasWalkBound H M :=
    rectangularGrid_delete_two_walk_bound (2*b) b n (by omega) (by omega) deleted hD
  obtain ⟨J,hJ,hJenergy⟩ := joinedChildGrid_current b n deleted hb hD
  have hcount : (Fintype.card (Base b n) : ℝ) = (b : ℝ)*rows := by
    simp [Base,rows,Fintype.card_prod]
  have hcorrect (left : Bool) : ∃ K : H.edgeSet → ℝ,
      (∀ v, currentDivergence (edgeTail H) (edgeHead H) K v = uniformPush (f left) v -
        uniformOn (survivingSide b n deleted left) v) ∧
      ∑ e, (K e)^2 ≤ (M : ℝ)/((b : ℝ)*rows)^2 := by
    obtain ⟨K,hK,hKE⟩ := exists_uniformPush_correction H hM _ (f left)
      (side_report b n deleted left hb hD hOne)
    rw [hcount] at hKE
    exact ⟨K,hK,hKE⟩
  obtain ⟨L,hL,hLE⟩ := hcorrect true
  obtain ⟨R,hR,hRE⟩ := hcorrect false
  have hJ' (x : Live b n deleted) : currentDivergence (edgeTail H) (edgeHead H) J x =
      uniformPush (f true) x - uniformPush (f false) x := by
    have hsum (g : Fin b → Row b n → Live b n deleted) :
        (∑ r, ∑ i, if g i r = x then 1 / ((b : ℝ)*rows) else 0) =
          (∑ v : Base b n, if g v.1 v.2 = x then (1 : ℝ) else 0) / ((b : ℝ)*rows) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm (s := (Finset.univ : Finset (Fin b)))]
      simp only [div_eq_mul_inv,Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
      split <;> simp_all
    rw [hJ,Finset.sum_sub_distrib,hsum _,hsum _]
    simp only [uniformPush,hcount,f,Function.comp_apply,sideEmbedding,ite_true,Bool.false_eq_true,ite_false]
    rfl
  refine ⟨fun e => J e-L e+R e,?_,?_⟩
  · intro v
    have hlin (F K U : H.edgeSet → ℝ) :
        currentDivergence (edgeTail H) (edgeHead H) (fun e => F e-K e+U e) v =
          currentDivergence (edgeTail H) (edgeHead H) F v -
            currentDivergence (edgeTail H) (edgeHead H) K v +
            currentDivergence (edgeTail H) (edgeHead H) U v := by
      unfold currentDivergence
      have h (p : Prop) [Decidable p] (a b c : ℝ) :
          (if p then a-b+c else 0) =
            (if p then a else 0) - (if p then b else 0) + (if p then c else 0) := by split <;> simp_all
      simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      ring
    rw [hlin,hJ',hL,hR]
    ring
  · calc
      _ ≤ ∑ e, 3*((J e)^2+(L e)^2+(R e)^2) := by
        refine Finset.sum_le_sum fun e _ => ?_
        nlinarith [sq_nonneg (J e+L e),sq_nonneg (J e-R e),sq_nonneg (L e+R e)]
      _ = 3*((∑ e, (J e)^2)+(∑ e, (L e)^2)+(∑ e, (R e)^2)) := by
        simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        rfl
      _ ≤ _ := by
        change (∑ e, J e ^ 2) ≤ (4 + 8 * ((n : ℝ)+6))*b/rows at hJenergy
        have hr := add_le_add (add_le_add hJenergy hLE) hRE
        have hmul := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 3)
        convert hmul using 1 <;> ring

/-- The concrete squared norm is of order `b^(2-d)` in dimension
`d = n+3`, with an explicit dimension-dependent constant. -/
theorem correctedChildGrid_current_power (hb : 3 ≤ b) (hD : deleted.card ≤ 2)
    (hOne : ∀ x ∈ deleted, ∀ y ∈ deleted, sameParent b n x y → x = y) :
    let H := survivorGraph (pathGraph (2*b)) (gridCoordinatesGraph b (n+2)) deleted
    ∃ J : H.edgeSet → ℝ,
      (∀ x, currentDivergence (edgeTail H) (edgeHead H) J x =
        uniformOn (survivingSide b n deleted true) x -
        uniformOn (survivingSide b n deleted false) x) ∧
      ∑ e, (J e)^2 ≤ (12+30*((n : ℝ)+6))/(b : ℝ)^(n+1) := by
  intro H
  obtain ⟨J,hJ,henergy⟩ := correctedChildGrid_current b n deleted hb hD hOne
  refine ⟨J,hJ,henergy.trans ?_⟩
  let rows : ℝ := Fintype.card (Row b n)
  let B : ℝ := b
  let M : ℕ := 2*(2*b) + (n+2)*(b-1)
  have hB : 1 ≤ B := by unfold B; exact_mod_cast (by omega : 1 ≤ b)
  have hrows : rows = B^(n+2) := by
    dsimp [rows,B,Row]
    rw [gridCoordinates_card,Nat.cast_pow]
  have hr : 1 ≤ rows := hrows.symm ▸ one_le_pow₀ hB
  have hm : (M : ℝ) ≤ ((n : ℝ)+6)*B := by
    have h : M ≤ (n+6)*b := by
      unfold M
      calc
        _ ≤ 2*(2*b)+(n+2)*b := Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
        _ = _ := by ring
    unfold B
    exact_mod_cast h
  have hrowsB : rows ≤ (B*rows)^2 := by
    have hs : rows ≤ B*rows := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ rows by linarith)]
    have hp : 1 ≤ B*rows := hr.trans hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ B*rows by linarith)]
  have hc : (M : ℝ)/(B*rows)^2 ≤ ((n : ℝ)+6)*B/rows := by
    refine (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) hrowsB
  have he : (B^ (n+1))*B = rows := by rw [hrows,← pow_succ]
  change 3 * ((4+8*((n : ℝ)+6))*B/rows + 2*(M : ℝ)/(B*rows)^2) ≤ _
  calc
    _ ≤ 3 * ((4+8*((n : ℝ)+6))*B/rows + 2*(((n : ℝ)+6)*B/rows)) := by
      rw [mul_div_assoc 2]
      gcongr
    _ = (12+30*((n : ℝ)+6))/(b : ℝ)^(n+1) := by
      change _ = (12+30*((n : ℝ)+6))/B^(n+1)
      rw [← he]
      have hb0 : B ≠ 0 := by linarith
      field_simp
      ring

theorem survivingSide_true_iff {b n : ℕ} {missing : Finset (Child b n)}
    (x : {x // x ∉ missing}) :
    x ∈ survivingSide b n missing true ↔ x.val.1.val < b := by
  simp [survivingSide,isSide]

theorem survivingSide_false_iff {b n : ℕ} {missing : Finset (Child b n)}
    (x : {x // x ∉ missing}) :
    x ∈ survivingSide b n missing false ↔ b ≤ x.val.1.val := by
  simp [survivingSide,isSide,not_lt]

end LorentzMirror.Retention
