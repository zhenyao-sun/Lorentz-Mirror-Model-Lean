import LorentzMirror.Escape.Coefficient.WordSplit
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort

open Finset

namespace LorentzMirror.Escape.Coefficient

noncomputable section

/-- An ordinary, nonwrapping block of indexes of a signed run word. Its
complement is the other cyclic block. -/
def runInterval (n a b : ℕ) : Finset (Fin n) :=
  univ.filter fun i => a ≤ i.val ∧ i.val < b

def runCoordinate {n : ℕ} (v : Fin n → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range j, if hi : i < n then v ⟨i,hi⟩ else 0

theorem runCoordinate_sub {n a b : ℕ} (v : Fin n → ℤ) (hab : a ≤ b) (hb : b ≤ n) :
    runCoordinate v b - runCoordinate v a = ∑ i ∈ runInterval n a b, v i := by
  unfold runCoordinate
  rw [← sum_Ico_eq_sub _ hab]
  symm
  apply sum_bij (fun i _ => i.val)
  · intro i hi
    exact mem_Ico.mpr (mem_filter.mp hi).2
  · intro i _ j _ he
    exact Fin.ext he
  · intro i hi
    obtain ⟨hai,hib⟩ := mem_Ico.mp hi
    have hn := hib.trans_le hb
    exact ⟨⟨i,hn⟩,mem_filter.mpr ⟨mem_univ _,hai,hib⟩,rfl⟩
  · intro i hi
    simp [i.isLt]

/-- The value of the mask equivalence is the same original index on both
sides. The enumerations inside each block are increasing. -/
def maskIndexEquiv {n : ℕ} (P : Finset (Fin n)) : Fin P.card ⊕ Fin Pᶜ.card ≃ Fin n :=
  (Equiv.sumCongr
    (P.orderIsoOfFin rfl).toEquiv
    ((Pᶜ.orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight (fun i => mem_compl)))).trans (Equiv.sumCompl (· ∈ P))

theorem maskIndex_left {n : ℕ} (P : Finset (Fin n)) (i : Fin P.card) :
    maskIndexEquiv P (.inl i) = (P.orderIsoOfFin rfl i).val := by
  simp [maskIndexEquiv]

theorem maskIndex_left_mem {n : ℕ} (P : Finset (Fin n)) (i : Fin P.card) :
    maskIndexEquiv P (.inl i) ∈ P := by
  rw [maskIndex_left]
  exact (P.orderIsoOfFin rfl i).property

theorem maskIndex_right_notMem {n : ℕ} (P : Finset (Fin n)) (i : Fin Pᶜ.card) :
    maskIndexEquiv P (.inr i) ∉ P := by
  exact mem_compl.mp (Pᶜ.orderIsoOfFin rfl i).property

theorem leftWord_mask_total {n : ℕ} (P : Finset (Fin n)) (v : Fin n → ℤ) :
    wordTotal (leftWord (maskIndexEquiv P) v) = ∑ i ∈ P, v i := by
  unfold wordTotal leftWord
  simp only [maskIndex_left]
  calc
    _ = ∑ i : P, v i := Equiv.sum_comp (P.orderIsoOfFin rfl).toEquiv (fun i : P => v i)
    _ = _ := Finset.sum_attach P v

/-- Equal coordinates at two proper parallel-run indexes force both
complementary cyclic subsums to vanish. -/
theorem collinearRuns_two_closing_blocks {n a b : ℕ} (v : Fin n → ℤ) (hab : a < b) (hb : b < n)
    (hclose : wordTotal v = 0) (hcol : runCoordinate v a = runCoordinate v b) :
    let P := runInterval n a b
    0 < P.card ∧ 0 < Pᶜ.card ∧
      wordTotal (leftWord (maskIndexEquiv P) v) = 0 ∧
      wordTotal (rightWord (maskIndexEquiv P) v) = 0 := by
  let P := runInterval n a b
  have hp : 0 < P.card := card_pos.mpr
    ⟨⟨a,hab.trans hb⟩,mem_filter.mpr ⟨mem_univ _,le_rfl,hab⟩⟩
  have hc : 0 < Pᶜ.card := card_pos.mpr
    ⟨⟨b,hb⟩,mem_compl.mpr (by simp [P,runInterval])⟩
  have hleft : wordTotal (leftWord (maskIndexEquiv P) v) = 0 := by
    rw [leftWord_mask_total,← runCoordinate_sub v hab.le hb.le,hcol,sub_self]
  have h := wordTotal_split (maskIndexEquiv P) v
  exact ⟨hp,hc,hleft,by rw [hclose,hleft,zero_add] at h; exact h.symm⟩

end

end LorentzMirror.Escape.Coefficient
