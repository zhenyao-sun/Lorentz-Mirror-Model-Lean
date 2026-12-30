import LorentzMirror.Escape.Coefficient.Bridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

open Finset
open scoped BigOperators

namespace LorentzMirror.Escape.Coefficient

noncomputable section

/-- Product weight of the independent signed run lengths of a word. -/
def wordMass (t : ℝ) {n : ℕ} (v : Fin n → ℤ) : ℝ := ∏ i, signedMass t (v i)

def wordTotal {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ i, v i

theorem wordMass_nonneg {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ}
    (v : Fin n → ℤ) : 0 ≤ wordMass t v :=
  prod_nonneg fun _ _ => signedMass_nonneg ht ht1 _

@[simp] theorem wordMass_cons (t : ℝ) (a : ℤ) {n : ℕ} (w : Fin n → ℤ) :
    wordMass t (Fin.cons a w) = signedMass t a * wordMass t w := by
  simp [wordMass,Fin.prod_univ_succ]

@[simp] theorem wordTotal_cons (a : ℤ) {n : ℕ} (w : Fin n → ℤ) :
    wordTotal (Fin.cons a w) = a + wordTotal w := by
  simp [wordTotal,Fin.sum_univ_succ]

@[simp] theorem wordMass_snoc (t : ℝ) (a : ℤ) {n : ℕ} (w : Fin n → ℤ) :
    wordMass t (Fin.snoc w a) = wordMass t w * signedMass t a := by
  simp [wordMass,Fin.prod_univ_castSucc]

@[simp] theorem wordTotal_snoc (a : ℤ) {n : ℕ} (w : Fin n → ℤ) :
    wordTotal (Fin.snoc w a) = wordTotal w + a := by
  simp [wordTotal,Fin.sum_univ_castSucc]

theorem productMass_hasSum {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : α × β => f p.1 * g p.2) (a * b) := by
  let F := fun p : α × β => f p.1 * g p.2
  have h : Summable F := (summable_prod_of_nonneg (fun p => mul_nonneg (hf₀ p.1) (hg₀ p.2))).mpr
    ⟨fun x => (hg.mul_left (f x)).summable,
      by simpa only [F,(hg.mul_left (f _)).tsum_eq] using (hf.mul_right b).summable⟩
  convert h.hasSum using 1
  rw [h.tsum_prod]
  simpa only [F,(hg.mul_left (f _)).tsum_eq] using (hf.mul_right b).tsum_eq.symm

private theorem productMass_summable {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β => f p.1 * g p.2) :=
  (productMass_hasSum hf₀ hg₀ hf.hasSum hg.hasSum).summable

theorem wordMass_hasSum {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    HasSum (wordMass t (n := n)) 1 := by
  induction n with
  | zero =>
    convert hasSum_fintype (wordMass t (n := 0)) using 1
    simp [wordMass]
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).hasSum_iff.mp
    change HasSum (fun p : ℤ × (Fin n → ℤ) => wordMass t (Fin.cons p.1 p.2)) 1
    simpa only [wordMass_cons,one_mul] using
      productMass_hasSum (signedMass_nonneg ht.le ht1) (wordMass_nonneg ht.le ht1)
        (signedMass_hasSum ht ht1) ih

/-- Mass of signed words with a fixed total. -/
def wordTotalMass (t : ℝ) (n : ℕ) (x : ℤ) : ℝ :=
  ∑' w : {w : Fin n → ℤ // wordTotal w = x}, wordMass t w.val

private theorem wordMass_groupByTotal {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) {g : ℤ → ℝ} {M : ℝ} (hg₀ : 0 ≤ g) (hgM : ∀ x, g x ≤ M) :
    (∑' w : Fin n → ℤ, wordMass t w * g (wordTotal w)) =
      ∑' y : ℤ, wordTotalMass t n y * g y := by
  have h : Summable (fun w : Fin n → ℤ => wordMass t w * g (wordTotal w)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (wordMass_nonneg ht.le ht1 _) (hg₀ _))
      (fun _ => mul_le_mul_of_nonneg_left (hgM _) (wordMass_nonneg ht.le ht1 _))
      ((wordMass_hasSum ht ht1 n).mul_right M).summable
  rw [← (Equiv.sigmaFiberEquiv (@wordTotal n)).tsum_eq _]
  rw [Summable.tsum_sigma']
  · apply tsum_congr
    intro y
    simp only [wordTotalMass, ← tsum_mul_right]
    apply tsum_congr
    intro w
    change wordMass t w.val * g (wordTotal w.val) = _
    rw [w.property]
  · intro y
    convert ((wordMass_hasSum ht ht1 n).summable.subtype (wordTotal · = y)).mul_right (g y) using 1
    ext w
    change wordMass t w.val * g (wordTotal w.val) = _
    rw [w.property]
    rfl
  · exact (Equiv.sigmaFiberEquiv (@wordTotal n)).summable_iff.mpr h

theorem wordTotalMass_eq_signedSum {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) (x : ℤ) : wordTotalMass t (n+1) x = signedSum t n x := by
  classical
  induction n generalizing x with
  | zero =>
    let e : Unit ≃ {w : Fin 1 → ℤ // wordTotal w = x} :=
      { toFun := fun _ => ⟨fun _ => x, by simp [wordTotal]⟩
        invFun := fun _ => ()
        left_inv := fun u => Subsingleton.elim _ _
        right_inv := fun w => Subtype.ext (funext fun i => by
          have h := w.property
          fin_cases i
          simpa [wordTotal] using h.symm) }
    rw [wordTotalMass, ← e.tsum_eq]
    simp [e,wordMass,signedSum]
  | succ n ih =>
    let e := (Equiv.prodComm (Fin (n+1) → ℤ) ℤ).trans (Fin.snocEquiv (fun _ : Fin (n+2) => ℤ))
    let F : (Fin (n+1) → ℤ) × ℤ → ℝ := fun p =>
      if wordTotal p.1 + p.2 = x then wordMass t p.1 * signedMass t p.2 else 0
    have hF : Summable F := Summable.of_nonneg_of_le
      (fun p => by dsimp [F]; split; exact mul_nonneg (wordMass_nonneg ht.le ht1 _) (signedMass_nonneg ht.le ht1 _); exact le_rfl)
      (fun p => by dsimp [F]; split; · exact le_rfl
                   exact mul_nonneg (wordMass_nonneg ht.le ht1 _) (signedMass_nonneg ht.le ht1 _))
      (productMass_summable (wordMass_nonneg ht.le ht1) (signedMass_nonneg ht.le ht1)
        (wordMass_hasSum ht ht1 (n+1)).summable (signedMass_hasSum ht ht1).summable)
    calc
      wordTotalMass t (n+1+1) x =
          ∑' w, Set.indicator {w : Fin (n+1+1) → ℤ | wordTotal w = x} (wordMass t) w :=
        tsum_subtype _ _
      _ = ∑' p, F p := by
        rw [← e.tsum_eq]
        apply tsum_congr
        intro p
        simp [e,F,Set.indicator,Fin.snocEquiv]
      _ = ∑' w : Fin (n+1) → ℤ, wordMass t w * signedMass t (x - wordTotal w) := by
        rw [hF.tsum_prod]
        apply tsum_congr
        intro w
        rw [tsum_eq_single (x - wordTotal w)]
        · simp [F]
        · intro a ha
          have hh : wordTotal w + a ≠ x := by omega
          simp [F,hh]
      _ = signedSum t (n+1) x := by
        rw [wordMass_groupByTotal ht ht1 _ (fun _ => signedMass_nonneg ht.le ht1 _)
          (fun _ => signedMass_le ht.le ht1 _)]
        simp only [ih, signedSum, convolve]


/-- A closed signed word splits into its first length and a tail summing to
its negative. This equivalence preserves the marked first length. -/
def closedWordConsEquiv (n : ℕ) :
    (Σ a : ℤ, {w : Fin n → ℤ // wordTotal w = -a}) ≃
      {v : Fin (n+1) → ℤ // wordTotal v = 0} where
  toFun p := ⟨Fin.cons p.1 p.2.val, by rw [wordTotal_cons,p.2.property,add_neg_cancel]⟩
  invFun v := ⟨v.val 0,Fin.tail v.val,by
    have he := v.property
    rw [← Fin.cons_self_tail v.val,wordTotal_cons] at he
    omega⟩
  left_inv := by
    rintro ⟨a,w,hw⟩
    simp only [Fin.cons_zero,Fin.tail_cons]
    congr
  right_inv v := Subtype.ext (Fin.cons_self_tail v.val)

theorem wordMass_weightedFirst_summable {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    Summable (fun v : Fin (n+1) → ℤ => ((v 0).natAbs : ℝ) * wordMass t v) := by
  apply (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).summable_iff.mp
  change Summable (fun p : ℤ × (Fin n → ℤ) => ((p.1).natAbs : ℝ) * wordMass t (Fin.cons p.1 p.2))
  simpa only [wordMass_cons,mul_assoc] using
    productMass_summable (fun a => mul_nonneg (by positivity) (signedMass_nonneg ht.le ht1 a))
      (wordMass_nonneg ht.le ht1) (signedMass_weighted_hasSum ht ht1).summable
      (wordMass_hasSum ht ht1 n).summable

theorem closedWord_weightedFirst_eq_bridgeMoment {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) :
    (∑' v : {v : Fin (n+2) → ℤ // wordTotal v = 0},
      ((v.val 0).natAbs : ℝ) * wordMass t v.val) = bridgeMoment t n := by
  let F := fun v : {v : Fin (n+2) → ℤ // wordTotal v = 0} =>
    ((v.val 0).natAbs : ℝ) * wordMass t v.val
  let e := closedWordConsEquiv (n+1)
  have hs : Summable F := (wordMass_weightedFirst_summable ht ht1 (n+1)).subtype (wordTotal · = 0)
  change (∑' v, F v) = _
  rw [← e.tsum_eq]
  rw [Summable.tsum_sigma']
  · apply tsum_congr
    intro a
    simp only [e, F, closedWordConsEquiv, Equiv.coe_fn_mk, Fin.cons_zero, wordMass_cons, ← mul_assoc]
    rw [tsum_mul_left, ← wordTotalMass, wordTotalMass_eq_signedSum ht ht1]
  · intro a
    simpa only [e, F, closedWordConsEquiv, Equiv.coe_fn_mk, Fin.cons_zero, wordMass_cons, ← mul_assoc, Function.comp_apply] using
      (((wordMass_hasSum ht ht1 (n+1)).summable.subtype (wordTotal · = -a)).mul_left
        ((a.natAbs : ℝ) * signedMass t a))
  · change Summable (F ∘ e)
    exact e.summable_iff.mpr hs


@[simp] theorem wordMass_neg (t : ℝ) {n : ℕ} (w : Fin n → ℤ) :
    wordMass t (-w) = wordMass t w := by
  exact prod_congr rfl (fun i _ => signedMass_even t (w i))

@[simp] theorem wordTotal_neg {n : ℕ} (w : Fin n → ℤ) : wordTotal (-w) = -wordTotal w := by
  simp [wordTotal,sum_neg_distrib]

def closedWordReflect (n : ℕ) : {w : Fin n → ℤ // wordTotal w = 0} ≃
    {w : Fin n → ℤ // wordTotal w = 0} where
  toFun w := ⟨-w.val,by simp [w.property]⟩
  invFun w := ⟨-w.val,by simp [w.property]⟩
  left_inv w := Subtype.ext (neg_neg w.val)
  right_inv w := Subtype.ext (neg_neg w.val)

/-- The exact length-weighted mass of closed words with a positive first
run is half the unrestricted bridge moment. -/
theorem closedWord_positiveFirst_eq_half_bridgeMoment {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) :
    (∑' v : {v : Fin (n+2) → ℤ // wordTotal v = 0},
      if 0 < v.val 0 then ((v.val 0).natAbs : ℝ) * wordMass t v.val else 0) =
      bridgeMoment t n / 2 := by
  let C := {v : Fin (n+2) → ℤ // wordTotal v = 0}
  let F := fun v : C => ((v.val 0).natAbs : ℝ) * wordMass t v.val
  let P := fun v : C => if 0 < v.val 0 then F v else 0
  let Q := fun v : C => if v.val 0 < 0 then F v else 0
  let e := closedWordReflect (n+2)
  have hs : Summable F := (wordMass_weightedFirst_summable ht ht1 (n+1)).subtype (wordTotal · = 0)
  have h₀ (v : C) : 0 ≤ F v := mul_nonneg (by positivity) (wordMass_nonneg ht.le ht1 _)
  have hp : Summable P := Summable.of_nonneg_of_le
    (fun v => by dsimp [P]; split; exact h₀ v; exact le_rfl)
    (fun v => by dsimp [P]; split; exact le_rfl; exact h₀ v) hs
  have hq : Summable Q := Summable.of_nonneg_of_le
    (fun v => by dsimp [Q]; split; exact h₀ v; exact le_rfl)
    (fun v => by dsimp [Q]; split; exact le_rfl; exact h₀ v) hs
  have he : (∑' v, Q v) = ∑' v, P v := by
    rw [← e.tsum_eq P]
    apply tsum_congr
    intro v
    change (if v.val 0 < 0 then F v else 0) = if 0 < (-v.val) 0 then F (e v) else 0
    have hf : F (e v) = F v := by simp [F,e,closedWordReflect,Int.natAbs_neg]
    simp [hf]
  have hsum : (∑' v, F v) = (∑' v, P v) + ∑' v, Q v := by
    rw [← hp.tsum_add hq]
    apply tsum_congr
    intro v
    rcases lt_trichotomy (v.val 0) 0 with h | h | h <;> simp [F,P,Q,h]
    · omega
    · omega
  change (∑' v, P v) = _
  have hM : (∑' v, F v) = bridgeMoment t n := closedWord_weightedFirst_eq_bridgeMoment ht ht1 n
  linarith


theorem wordMass_perm (t : ℝ) {n : ℕ} (e : Equiv.Perm (Fin n)) (w : Fin n → ℤ) :
    wordMass t (w ∘ e) = wordMass t w :=
  Equiv.prod_comp e (signedMass t ∘ w)

theorem wordTotal_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (w : Fin n → ℤ) :
    wordTotal (w ∘ e) = wordTotal w :=
  Equiv.sum_comp e w

def closedWordPerm {n : ℕ} (e : Equiv.Perm (Fin n)) :
    {w : Fin n → ℤ // wordTotal w = 0} ≃ {w : Fin n → ℤ // wordTotal w = 0} where
  toFun w := ⟨w.val ∘ e,(wordTotal_perm e w.val).trans w.property⟩
  invFun w := ⟨w.val ∘ e.symm,(wordTotal_perm e.symm w.val).trans w.property⟩
  left_inv w := Subtype.ext (by ext i; simp [Function.comp_def])
  right_inv w := Subtype.ext (by ext i; simp [Function.comp_def])

/-- Exchangeability identifies the weighted first length with the mean
unsigned length of the entire closed run word. -/
theorem closedWord_meanLength_hasSum {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) :
    HasSum (fun v : {v : Fin (n+2) → ℤ // wordTotal v = 0} =>
      ((∑ i, (v.val i).natAbs : ℕ) : ℝ) / ((n : ℝ) + 2) * wordMass t v.val)
      (bridgeMoment t n) := by
  classical
  let C := {v : Fin (n+2) → ℤ // wordTotal v = 0}
  let F := fun (i : Fin (n+2)) (v : C) => ((v.val i).natAbs : ℝ) * wordMass t v.val
  let e := fun i : Fin (n+2) => closedWordPerm (Equiv.swap 0 i)
  have hperm (i : Fin (n+2)) (v : C) : F 0 (e i v) = F i v := by
    change (((v.val ∘ Equiv.swap 0 i) 0).natAbs : ℝ) *
      wordMass t (v.val ∘ Equiv.swap 0 i) = _
    rw [wordMass_perm]
    simp [Function.comp_def,F]
  have hsum (i : Fin (n+2)) : HasSum (F i) (bridgeMoment t n) := by
    have hs : Summable (F 0) :=
      (wordMass_weightedFirst_summable ht ht1 (n+1)).subtype (wordTotal · = 0)
    have h₀ : HasSum (F 0) (bridgeMoment t n) :=
      (closedWord_weightedFirst_eq_bridgeMoment ht ht1 n) ▸ hs.hasSum
    have hep : F i = F 0 ∘ e i := funext fun v => (hperm i v).symm
    rw [hep]
    exact (e i).hasSum_iff.mpr h₀
  have hEq (v : C) :
      (((∑ i, (v.val i).natAbs : ℕ) : ℝ) / ((n : ℝ) + 2) * wordMass t v.val) =
        ((n : ℝ) + 2)⁻¹ * ∑ i, F i v := by
    rw [Nat.cast_sum, div_eq_mul_inv, mul_comm _ ((n : ℝ) + 2)⁻¹, mul_assoc, sum_mul]
  have h := (hasSum_sum (s := (univ : Finset (Fin (n+2)))) (fun i _ => hsum i)).mul_left
    (((n : ℝ) + 2)⁻¹)
  simp_rw [hEq]
  convert h using 1
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
  field_simp <;> norm_num

theorem closedWord_meanLength_eq_bridgeMoment {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) :
    (∑' v : {v : Fin (n+2) → ℤ // wordTotal v = 0},
      ((∑ i, (v.val i).natAbs : ℕ) : ℝ) / ((n : ℝ) + 2) * wordMass t v.val) =
      bridgeMoment t n := (closedWord_meanLength_hasSum ht ht1 n).tsum_eq

/-- A positive distinguished run of length L admits L half-open offsets for
a rooted outgoing bond. Summing those offsets gives the half bridge moment. -/
theorem closedWord_rootOffsets_eq_half_bridgeMoment {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) :
    (∑' v : {v : Fin (n+2) → ℤ // wordTotal v = 0},
      ∑ _ : Fin (if 0 < v.val 0 then (v.val 0).natAbs else 0), wordMass t v.val) =
      bridgeMoment t n / 2 := by
  rw [← closedWord_positiveFirst_eq_half_bridgeMoment ht ht1 n]
  apply tsum_congr
  intro v
  split <;> simp_all

end

end LorentzMirror.Escape.Coefficient
