import LorentzMirror.Escape.Coefficient.WordBounds

open Finset

namespace LorentzMirror.Escape.Coefficient

noncomputable section

def leftWord {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (v : Fin n → ℤ) : Fin a → ℤ :=
  fun i => v (e (.inl i))

def rightWord {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (v : Fin n → ℤ) : Fin b → ℤ :=
  fun i => v (e (.inr i))

theorem wordTotal_split {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (v : Fin n → ℤ) :
    wordTotal v = wordTotal (leftWord e v) + wordTotal (rightWord e v) := by
  unfold wordTotal
  rw [← e.sum_comp v,Fintype.sum_sum_type]
  rfl

theorem wordMass_split {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (v : Fin n → ℤ) (t : ℝ) :
    wordMass t v = wordMass t (leftWord e v) * wordMass t (rightWord e v) := by
  unfold wordMass
  change (∏ i, (signedMass t ∘ v) i) = _
  rw [← e.prod_comp (signedMass t ∘ v),Fintype.prod_sum_type]
  rfl

def joinWord {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)
    (w : Fin a → ℤ) (z : Fin b → ℤ) (i : Fin n) : ℤ := Sum.elim w z (e.symm i)

@[simp] theorem leftWord_join {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)
    (w : Fin a → ℤ) (z : Fin b → ℤ) : leftWord e (joinWord e w z) = w := by
  funext i
  simp [leftWord,joinWord]

@[simp] theorem rightWord_join {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)
    (w : Fin a → ℤ) (z : Fin b → ℤ) : rightWord e (joinWord e w z) = z := by
  funext i
  simp [rightWord,joinWord]

/-- Closing separately on a subset of indices and its complement is
equivalent to a pair of independent closing words. -/
def closedWordSplit {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) :
    {v : Fin n → ℤ // wordTotal (leftWord e v) = 0 ∧ wordTotal (rightWord e v) = 0} ≃
      {w : Fin a → ℤ // wordTotal w = 0} × {z : Fin b → ℤ // wordTotal z = 0} where
  toFun v := (⟨leftWord e v.val,v.property.1⟩,⟨rightWord e v.val,v.property.2⟩)
  invFun p := ⟨joinWord e p.1.val p.2.val, by
    rw [leftWord_join,rightWord_join]
    exact ⟨p.1.property,p.2.property⟩⟩
  left_inv v := Subtype.ext (by
    funext i
    unfold joinWord
    cases hi : e.symm i <;>
      simp only [hi,Sum.elim_inl,Sum.elim_inr,leftWord,rightWord] <;>
      rw [← hi,e.apply_symm_apply])
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · exact leftWord_join e p.1.val p.2.val
    · exact rightWord_join e p.1.val p.2.val

@[simp] private theorem closedWordSplit_symm_val {a b n : ℕ}
    (e : Fin a ⊕ Fin b ≃ Fin n)
    (p : {w : Fin a → ℤ // wordTotal w = 0} × {z : Fin b → ℤ // wordTotal z = 0}) :
    ((closedWordSplit e).symm p).val = joinWord e p.1.val p.2.val := rfl

private theorem wordTotalMass_summable {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    Summable (fun w : {w : Fin n → ℤ // wordTotal w = 0} => wordMass t w.val) :=
  (wordMass_hasSum ht ht1 n).summable.subtype (wordTotal · = 0)

private theorem sum_pair_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) (hf : Summable f) (hg : Summable g) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' x, f x) * (∑' y, g y) := by
  let F := fun p : α × β => f p.1 * g p.2
  have h : Summable F := (summable_prod_of_nonneg (fun p => mul_nonneg (hf₀ p.1) (hg₀ p.2))).mpr
    ⟨fun x => hg.mul_left (f x),by simp only [F,tsum_mul_left]; exact hf.mul_right _⟩
  rw [h.tsum_prod]
  simp [F,tsum_mul_left,tsum_mul_right]

set_option maxHeartbeats 600000 in
theorem closedWord_separateMass_eq {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) :
    (∑' v : {v : Fin n → ℤ // wordTotal (leftWord e v) = 0 ∧ wordTotal (rightWord e v) = 0},
      wordMass t v.val) = wordTotalMass t a 0 * wordTotalMass t b 0 := by
  rw [← (closedWordSplit e).symm.tsum_eq]
  calc
    _ = ∑' p : {w : Fin a → ℤ // wordTotal w = 0} × {z : Fin b → ℤ // wordTotal z = 0},
        wordMass t p.1.val * wordMass t p.2.val := by
      apply tsum_congr
      intro p
      rw [wordMass_split e]
      simp only [closedWordSplit_symm_val,leftWord_join,rightWord_join]
    _ = _ := by
      unfold wordTotalMass
      exact sum_pair_of_nonneg
        (f := fun w : {w : Fin a → ℤ // wordTotal w = 0} => wordMass t w.val)
        (g := fun z : {z : Fin b → ℤ // wordTotal z = 0} => wordMass t z.val)
        (fun w => wordMass_nonneg ht.le ht1 w.val) (fun z => wordMass_nonneg ht.le ht1 z.val)
        (wordTotalMass_summable ht ht1 a) (wordTotalMass_summable ht ht1 b)

theorem closedWord_separateMass_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {a b n : ℕ} (e : Fin (a+1) ⊕ Fin (b+1) ≃ Fin n) :
    (∑' v : {v : Fin n → ℤ // wordTotal (leftWord e v) = 0 ∧ wordTotal (rightWord e v) = 0},
      wordMass t v.val) ≤ (t/2)^2 := by
  rw [closedWord_separateMass_eq ht ht1 e,sq]
  exact mul_le_mul (closedWord_mass_le ht ht1 a) (closedWord_mass_le ht ht1 b)
    (tsum_nonneg fun w => wordMass_nonneg ht.le ht1 w.val) (by positivity)


/-- One block can carry the offset, at a cost at most one quarter, while
the complementary closed block still supplies an independent atom. -/
theorem closedWord_separateOffsetMass_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {a b n : ℕ} (e : Fin (a+2) ⊕ Fin (b+1) ≃ Fin (n+1)) (he : e (.inl 0) = 0) :
    (∑' v : {v : Fin (n+1) → ℤ // wordTotal (leftWord e v) = 0 ∧ wordTotal (rightWord e v) = 0},
      ∑ _ : Fin (if 0 < v.val 0 then (v.val 0).natAbs else 0), wordMass t v.val) ≤ t/8 := by
  classical
  let W := {w : Fin (a+2) → ℤ // wordTotal w = 0}
  let Z := {z : Fin (b+1) → ℤ // wordTotal z = 0}
  let f := fun w : W => ((if 0 < w.val 0 then (w.val 0).natAbs else 0 : ℕ) : ℝ) * wordMass t w.val
  let g := fun z : Z => wordMass t z.val
  have hf₀ (w : W) : 0 ≤ f w := mul_nonneg (by positivity) (wordMass_nonneg ht.le ht1 _)
  have hf : Summable f := Summable.of_nonneg_of_le hf₀
    (fun w => by
      unfold f
      apply mul_le_mul_of_nonneg_right _ (wordMass_nonneg ht.le ht1 w.val)
      split <;> simp)
    ((wordMass_weightedFirst_summable ht ht1 (a+1)).subtype (wordTotal · = 0))
  have hsum :
      (∑' v : {v : Fin (n+1) → ℤ // wordTotal (leftWord e v) = 0 ∧ wordTotal (rightWord e v) = 0},
        ∑ _ : Fin (if 0 < v.val 0 then (v.val 0).natAbs else 0), wordMass t v.val) =
        (∑' w, f w) * ∑' z, g z := by
    rw [← (closedWordSplit e).symm.tsum_eq]
    calc
      _ = ∑' p : W × Z, f p.1 * g p.2 := by
        apply tsum_congr
        intro p
        have hz : e.symm 0 = .inl 0 := (e.symm_apply_eq).mpr he.symm
        have hpos : ((closedWordSplit e).symm p).val 0 = p.1.val 0 := by
          rw [closedWordSplit_symm_val,joinWord,hz]
          rfl
        rw [hpos,wordMass_split e]
        simp only [closedWordSplit_symm_val,leftWord_join,rightWord_join,f,g,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,mul_assoc]
      _ = _ := sum_pair_of_nonneg (f := f) (g := g) hf₀ (fun w => wordMass_nonneg ht.le ht1 w.val)
        hf (wordTotalMass_summable ht ht1 (b+1))
  rw [hsum]
  simpa only [f,g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    rootedBridgePair_le ht ht1 a b

end

end LorentzMirror.Escape.Coefficient
