import LorentzMirror.Escape.Retention.DetouredRows

namespace LorentzMirror.Retention

open SimpleGraph SimpleGraphCurrent
open scoped Classical BigOperators

variable (b n : ℕ)

abbrev Row := GridCoordinates b (n+2)
abbrev Child := Fin (2*b) × Row b n

variable (deleted : Finset (Child b n))

def sameParent (x y : Child b n) : Prop :=
  (x.1.val < b ↔ y.1.val < b)

private theorem exists_surviving_sameParent (hb : 3 ≤ b) (hD : deleted.card ≤ 2)
    (x : Child b n) : ∃ y : Child b n, y ∉ deleted ∧ sameParent b n x y := by
  classical
  let k := if x.1.val < b then 0 else b
  let f : Fin 3 → Child b n := fun i =>
    (⟨k+i.val,by dsimp [k]; split <;> have := i.isLt <;> omega⟩,x.2)
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun z : Child b n => z.1.val) h))
  obtain ⟨i,hi⟩ : ∃ i, f i ∉ deleted := by
    by_contra! ha
    have h : ((Finset.univ : Finset (Fin 3)).image f).card ≤ deleted.card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => ha i)
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin] at h
    omega
  refine ⟨f i,hi,?_⟩
  change x.1.val < b ↔ k+i.val < b
  by_cases hx : x.1.val < b <;> simp [k,hx] <;> have := i.isLt <;> omega

/-- Redistribute the deleted children only within their own parent.
Surviving children remain at their original coordinates. -/
noncomputable def joinedRedirect (hb : 3 ≤ b) (hD : deleted.card ≤ 2)
    (x : Child b n) : {y // y ∉ deleted} :=
  if hx : x ∉ deleted then ⟨x,hx⟩ else
    ⟨(exists_surviving_sameParent b n deleted hb hD x).choose,
      (exists_surviving_sameParent b n deleted hb hD x).choose_spec.1⟩

theorem joinedRedirect_sameParent (hb : 3 ≤ b) (hD : deleted.card ≤ 2) (x : Child b n) :
    sameParent b n x (joinedRedirect b n deleted hb hD x).val := by
  by_cases h : x ∉ deleted
  · simp [joinedRedirect,h,sameParent]
  · simpa only [joinedRedirect,dite_eq_right h] using
      (exists_surviving_sameParent b n deleted hb hD x).choose_spec.2

def leftIndex (i : Fin b) : Fin (2*b) := ⟨i.val,by have := i.isLt; omega⟩

def rightIndex (i : Fin b) : Fin (2*b) := ⟨b+i.val,by have := i.isLt; omega⟩

/-- Cardinality of the tangential coordinate rows. -/
theorem gridCoordinates_card (k : ℕ) : Fintype.card (GridCoordinates b k) = b^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Fin b × GridCoordinates b k) = _
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ,mul_comm]

set_option maxHeartbeats 900000 in
/-- Route unit mass across two adjacent parents after pushing each deleted
child's mass to a survivor in its own parent. This is the current before
correcting the pushed distributions to uniform ones. -/
theorem joinedChildGrid_current (hb : 3 ≤ b) (hD : deleted.card ≤ 2) :
    let H := survivorGraph (pathGraph (2*b)) (gridCoordinatesGraph b (n+2)) deleted
    let rows : ℝ := Fintype.card (Row b n)
    let mass : ℝ := 1 / ((b : ℝ)*rows)
    ∃ J : H.edgeSet → ℝ,
      (∀ x, currentDivergence (edgeTail H) (edgeHead H) J x =
        ∑ r : Row b n,
          ((∑ i : Fin b, if joinedRedirect b n deleted hb hD (leftIndex b i,r) = x then mass else 0) -
            ∑ i : Fin b, if joinedRedirect b n deleted hb hD (rightIndex b i,r) = x then mass else 0)) ∧
      ∑ e, (J e)^2 ≤ (4 + 8*((n : ℝ)+6))*b / rows := by
  intro H rows mass
  let G := pathGraph (2*b)
  let T := gridCoordinatesGraph b (n+2)
  let rho := joinedRedirect b n deleted hb hD
  have hid (x : Child b n) (hx : x ∉ deleted) : rho x = ⟨x,hx⟩ := by
    simp [rho,joinedRedirect,hx]
  let N := 2*b - 1
  let M := 2*(2*b) + (n+2)*(b-1)
  have hN : HasWalkBound G N := pathGraph_walk_bound _
  have hM : HasWalkBound H M :=
    rectangularGrid_delete_two_walk_bound (2*b) b n (by omega) (by omega) deleted hD
  have hR : 1 ≤ rows := by
    change (1 : ℝ) ≤ Fintype.card (GridCoordinates b (n+2))
    rw [gridCoordinates_card]
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hmass : (∑ _ : Fin b, mass) = 1/rows := by
    simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mass]
    field_simp
  obtain ⟨J,hJ,hE⟩ := detouredRows_current G T deleted hN hM rho hid
    (leftIndex b) (rightIndex b) (fun _ => mass) (fun _ => by dsimp [mass]; positivity)
  refine ⟨J,?_,?_⟩
  · intro x
    convert hJ x using 5 <;> first | rfl | (split <;> simp_all [rho])
  · rw [hmass] at hE
    have hN' : (N : ℝ) ≤ 2*(b : ℝ) := by exact_mod_cast (show N ≤ 2*b by dsimp [N]; omega)
    have hM' : (M : ℝ) ≤ ((n : ℝ)+6)*b := by
      have h : M ≤ (n+6)*b := by
        dsimp [M]
        calc
          _ ≤ 2*(2*b) + (n+2)*b := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _
          _ = _ := by ring
      exact_mod_cast h
    have hD' : (deleted.card : ℝ)^2 ≤ 4 := by
      have h : (deleted.card : ℝ) ≤ 2 := by exact_mod_cast hD
      nlinarith
    have hB : rows * (N : ℝ) + (deleted.card : ℝ)^2 * M ≤
        rows * (2*b) + 4*((n : ℝ)+6)*b := by
      calc
        _ ≤ rows*(2*b)+4*(((n : ℝ)+6)*b) :=
          add_le_add (mul_le_mul_of_nonneg_left hN' (by positivity))
            (mul_le_mul hD' hM' (by positivity) (by norm_num))
        _ = _ := by ring
    have hC : rows*(2*b)+4*((n : ℝ)+6)*b ≤ (2+4*((n : ℝ)+6))*b*rows := by nlinarith
    have hE' := mul_le_mul_of_nonneg_right (hB.trans hC) (sq_nonneg (1/rows))
    have hbound : 2 * (rows * (N : ℝ) + (deleted.card : ℝ)^2 * (M : ℝ)) *
        (1 / rows)^2 ≤ (4+8*((n : ℝ)+6))*b/rows := by
      calc
        _ ≤ 2 * ((2+4*((n : ℝ)+6))*b*rows) * (1/rows)^2 := by linarith
        _ = _ := by field_simp; ring
    refine le_trans ?_ hbound
    convert hE using 2 <;> first | rfl | (ext z; simp)

end LorentzMirror.Retention
