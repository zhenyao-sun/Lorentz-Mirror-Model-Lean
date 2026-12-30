import LorentzMirror.Escape.Coefficient.CountedBridges
import LorentzMirror.Escape.Coefficient.WordIntervals
import Mathlib.Data.List.OfFn

open Finset

namespace LorentzMirror.Escape.Coefficient

def PositiveTuple (k m : ℕ) :=
  {u : Fin k → ℕ // (∑ i, u i) = m ∧ ∀ i, 0 < u i}

def positiveTupleList (k m : ℕ) : PositiveTuple k m ≃ {w // w ∈ positiveWords k m} where
  toFun u := ⟨List.ofFn u.val,mem_positiveWords.mpr ⟨by simp,by rw [List.sum_ofFn]; exact u.property.1,
    fun x hx => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact u.property.2 i⟩⟩
  invFun w := by
    obtain ⟨hlen,hsum,hpos⟩ := mem_positiveWords.mp w.property
    let u := fun i : Fin k => w.val.get (Fin.cast hlen.symm i)
    have he : List.ofFn u = w.val := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi hi'
        rw [List.getElem_ofFn]
        rfl
    refine ⟨u,?_,?_⟩
    · rw [← List.sum_ofFn,he,hsum]
    · intro i
      exact hpos _ (List.get_mem _ _)
  left_inv u := by
    apply Subtype.ext
    funext j
    simp
  right_inv w := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa using (mem_positiveWords.mp w.property).1.symm
    · intro i hi hi'
      rw [List.getElem_ofFn]
      rfl


private def posCast {k : ℕ} (u : Fin k → ℕ) (i : Fin k) : ℤ := u i
private def negCast {k : ℕ} (u : Fin k → ℕ) (i : Fin k) : ℤ := -(u i : ℤ)

private theorem posCast_total {k : ℕ} (u : Fin k → ℕ) :
    wordTotal (posCast u) = ((∑ i, u i : ℕ) : ℤ) := by simp [wordTotal,posCast,Nat.cast_sum]

private theorem negCast_total {k : ℕ} (u : Fin k → ℕ) :
    wordTotal (negCast u) = -((∑ i, u i : ℕ) : ℤ) := by simp [wordTotal,negCast,Nat.cast_sum,sum_neg_distrib]

/-- Closing words with ordered positive and negative index blocks of the
given sizes and common unsigned total. -/
def SignedFiber {k l n : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n) (m : ℕ) :=
  {u : Fin n → ℤ //
    wordTotal (leftWord e u) = m ∧ wordTotal (rightWord e u) = -(m : ℤ) ∧
      (∀ i, 0 < leftWord e u i) ∧ ∀ i, rightWord e u i < 0}

private def posFiber {k m : ℕ} (w : Fin k → ℤ) (hm : wordTotal w = m)
    (hp : ∀ i, 0 < w i) : PositiveTuple k m := by
  refine ⟨fun i => (w i).toNat,?_ ,?_⟩
  · have he : posCast (fun i => (w i).toNat) = w :=
      funext fun i => Int.toNat_of_nonneg (hp i).le
    rw [← he,posCast_total] at hm
    exact_mod_cast hm
  · intro i
    have h : 0 < ((w i).toNat : ℤ) := by rw [Int.toNat_of_nonneg (hp i).le]; exact hp i
    exact_mod_cast h

private def negFiber {k m : ℕ} (w : Fin k → ℤ) (hm : wordTotal w = -(m : ℤ))
    (hp : ∀ i, w i < 0) : PositiveTuple k m := by
  apply posFiber (-w) (by simpa using congrArg Neg.neg hm)
  exact fun i => neg_pos.mpr (hp i)

/-- For any fixed positive index mask, two ordered positive compositions
are exactly the signed bridges with that mask and total. -/
noncomputable def signedFiberEquiv {k l n : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n) (m : ℕ) :
    SignedFiber e m ≃ (PositiveTuple k m × PositiveTuple l m) where
  toFun v := (posFiber (leftWord e v.val) v.property.1 v.property.2.2.1,
    negFiber (rightWord e v.val) v.property.2.1 v.property.2.2.2)
  invFun p := ⟨joinWord e (posCast p.1.val) (negCast p.2.val), by
    rw [leftWord_join,rightWord_join,posCast_total,negCast_total,p.1.property.1,p.2.property.1]
    exact ⟨rfl,rfl,fun i => by change (0 : ℤ) < (p.1.val i : ℤ); exact_mod_cast p.1.property.2 i,
      fun i => by simpa [negCast] using p.2.property.2 i⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext a
    have hu : posCast ((posFiber (leftWord e v.val) v.property.1 v.property.2.2.1).val) =
        leftWord e v.val := by
      funext j
      exact Int.toNat_of_nonneg (v.property.2.2.1 j).le
    have hv : negCast ((negFiber (rightWord e v.val) v.property.2.1 v.property.2.2.2).val) =
        rightWord e v.val := by
      funext j
      change -(((-(rightWord e v.val j)).toNat : ℕ) : ℤ) = _
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr (v.property.2.2.2 j).le),neg_neg]
    change joinWord e (posCast _) (negCast _) a = v.val a
    rw [hu,hv]
    unfold joinWord
    cases h : e.symm a <;> simp only [leftWord,rightWord,Sum.elim_inl,Sum.elim_inr] <;>
      rw [← h,e.apply_symm_apply]
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext j
    · change (leftWord e (joinWord e (posCast p.1.val) (negCast p.2.val)) j).toNat = _
      rw [leftWord_join]
      rfl
    · change (-(rightWord e (joinWord e (posCast p.1.val) (negCast p.2.val)) j)).toNat = _
      rw [rightWord_join]
      simp [negCast]

theorem wordMass_posCast {k : ℕ} (u : Fin k → ℕ) (hu : ∀ j, 0 < u j) (t : ℝ) :
    wordMass t (posCast u) = ∏ j, (t/2)*(1-t)^(u j-1) := by
  unfold wordMass
  apply prod_congr rfl
  intro j _
  have hh : posCast u j ≠ 0 := by
    have ht := hu j
    change (u j : ℤ) ≠ 0
    exact_mod_cast ht.ne'
  simp [signedMass,posCast,(hu j).ne']

theorem wordMass_negCast {k : ℕ} (u : Fin k → ℕ) (hu : ∀ j, 0 < u j) (t : ℝ) :
    wordMass t (negCast u) = ∏ j, (t/2)*(1-t)^(u j-1) :=
  (wordMass_neg t (posCast u)).trans (wordMass_posCast u hu t)

theorem signedFiber_mass {k l n : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n) (m : ℕ)
    (t : ℝ) (p : PositiveTuple k m × PositiveTuple l m) :
    wordMass t ((signedFiberEquiv e m).symm p).val =
      (∏ j, (t/2)*(1-t)^(p.1.val j-1)) * ∏ j, (t/2)*(1-t)^(p.2.val j-1) := by
  change wordMass t (joinWord e (posCast p.1.val) (negCast p.2.val)) = _
  rw [wordMass_split e,leftWord_join,rightWord_join,
    wordMass_posCast _ p.1.property.2,wordMass_negCast _ p.2.property.2]


noncomputable instance (k m : ℕ) : Fintype (PositiveTuple k m) :=
  Fintype.ofEquiv _ (positiveTupleList k m).symm

noncomputable instance {k l n : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n) (m : ℕ) :
    Fintype (SignedFiber e m) := Fintype.ofEquiv _ (signedFiberEquiv e m).symm

noncomputable def compositionMass (t : ℝ) (k m : ℕ) : ℝ :=
  ∑ w ∈ positiveWords k m, (w.map (fun len => t/2*(1-t)^(len-1))).prod

private theorem positiveTuple_mass_sum (t : ℝ) (k m : ℕ) :
    (∑ u : PositiveTuple k m, ∏ j, t/2*(1-t)^(u.val j-1)) = compositionMass t k m := by
  unfold compositionMass
  rw [← sum_attach (s := positiveWords k m)]
  change (∑ u : PositiveTuple k m, _) = ∑ w : {w // w ∈ positiveWords k m}, _
  apply Fintype.sum_equiv (positiveTupleList k m)
  intro u
  change _ = ((List.ofFn u.val).map _).prod
  rw [List.map_ofFn,List.prod_ofFn]
  rfl

theorem signedFiber_mass_sum {k l n : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n) (m : ℕ) (t : ℝ) :
    (∑ u : SignedFiber e m, wordMass t u.val) = compositionMass t k m * compositionMass t l m := by
  calc
    _ = ∑ p : PositiveTuple k m × PositiveTuple l m,
        (∏ j, t/2*(1-t)^(p.1.val j-1)) * ∏ j, t/2*(1-t)^(p.2.val j-1) := by
      apply Fintype.sum_equiv (signedFiberEquiv e m)
      intro u
      have h := signedFiber_mass e m t (signedFiberEquiv e m u)
      simpa only [Equiv.symm_apply_apply] using h
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,← sum_mul,positiveTuple_mass_sum]

theorem signedFiber_abs_total {k l n : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n) (m : ℕ)
    (u : SignedFiber e m) :
    (∑ j, (u.val j).natAbs) = 2*m := by
  let p := signedFiberEquiv e m u
  have he : u.val = joinWord e (posCast p.1.val) (negCast p.2.val) :=
    (congrArg Subtype.val ((signedFiberEquiv e m).symm_apply_apply u)).symm
  calc
    _ = ∑ j : Fin k ⊕ Fin l, (u.val (e j)).natAbs :=
      (Equiv.sum_comp e (fun j => (u.val j).natAbs)).symm
    _ = _ := by
      rw [Fintype.sum_sum_type,he]
      simp [joinWord,posCast,negCast,p.1.property.1,p.2.property.1,two_mul]

theorem descriptionMass_finset_eq (t : ℝ) (k l m : ℕ) :
    (∑ w ∈ closingDescriptions k l m,
      ((w.2.1.map (fun len => t/2*(1-t)^(len-1))).prod *
        (w.2.2.map (fun len => t/2*(1-t)^(len-1))).prod)) =
      (((k+l).choose k : ℕ) : ℝ) * (compositionMass t k m * compositionMass t l m) := by
  let f (w : List ℕ) := (w.map (fun len => t/2*(1-t)^(len-1))).prod
  let P := ((univ : Finset (Fin (k+l))).powersetCard k)
  let U := positiveWords k m
  let V := positiveWords l m
  change (∑ w ∈ P ×ˢ (U ×ˢ V), f w.2.1 * f w.2.2) =
    _ * ((∑ w ∈ U, f w) * ∑ w ∈ V, f w)
  rw [sum_product]
  have h : (∑ w ∈ U ×ˢ V, f w.1 * f w.2) = (∑ w ∈ U, f w) * ∑ w ∈ V, f w := by
    rw [sum_product]
    simp only [← mul_sum,← sum_mul]
  change (∑ _ ∈ P, ∑ y ∈ U ×ˢ V, f y.1 * f y.2) = _
  rw [h]
  simp [P,nsmul_eq_mul]

theorem compositionMass_zero (t : ℝ) {m : ℕ} (hm : 0 < m) : compositionMass t 0 m = 0 := by
  simp [compositionMass,positiveWords,hm.ne']

end LorentzMirror.Escape.Coefficient
