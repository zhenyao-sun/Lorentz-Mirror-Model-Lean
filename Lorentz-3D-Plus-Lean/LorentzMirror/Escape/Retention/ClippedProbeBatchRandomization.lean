import LorentzMirror.Escape.Retention.ClippedUniformOneProbe
import Mathlib.Logic.Equiv.Prod

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I]

/-- A seed stores an independent choice for each possible nonempty
available family, and a single independent plane site. For an empty
family the seed stores no box choice. -/
noncomputable def SeedChoice (A : Finset I) : Type _ :=
  if A.Nonempty then ↥A else PUnit

noncomputable instance ChoiceFintype (A : Finset I) : Fintype (SeedChoice A) := by
  unfold SeedChoice
  split <;> infer_instance

noncomputable instance ChoiceNonempty (A : Finset I) : Nonempty (SeedChoice A) := by
  unfold SeedChoice
  split
  · rename_i h
    obtain ⟨a,ha⟩ := h
    exact ⟨⟨a,ha⟩⟩
  · infer_instance

noncomputable def seedChoiceEquiv {A : Finset I} (h : A.Nonempty) : SeedChoice A ≃ ↥A :=
  Equiv.cast (by simp [SeedChoice,h])

abbrev ProbeSeed (I : Type*) (B : ℕ) :=
  (∀ A : Finset I, SeedChoice A) × (Fin B × Fin B)

noncomputable def ProbeSeed.action {B : ℕ} (seed : ProbeSeed I B) {A : Finset I}
    (h : A.Nonempty) : I × (Fin B × Fin B) :=
  ((seedChoiceEquiv h (seed.1 A)).val,seed.2)

private noncomputable def seedSplit {B : ℕ} {A : Finset I} (ha : A.Nonempty) :
    ProbeSeed I B ≃ (↥A × (Fin B × Fin B)) × (∀ S : {S : Finset I // S ≠ A}, SeedChoice S.val) :=
  let e := Equiv.piSplitAt A SeedChoice
  let c := seedChoiceEquiv ha
  { toFun := fun s => ⟨⟨c (s.1 A),s.2⟩,fun S => s.1 S.val⟩
    invFun := fun y => ⟨e.symm (c.symm y.1.1,y.2),y.1.2⟩
    left_inv := by
      rintro ⟨f,u⟩
      simp only [Equiv.symm_apply_apply,Prod.mk.injEq,and_true]
      exact e.symm_apply_apply f
    right_inv := by
      rintro ⟨⟨j,u⟩,r⟩
      have he : e (e.symm (c.symm j,r)) = (c.symm j,r) := e.apply_symm_apply _
      have h1 : (e.symm (c.symm j,r)) A = c.symm j := congrArg Prod.fst he
      have h2 : (fun S : {S : Finset I // S ≠ A} => (e.symm (c.symm j,r)) S.val) = r := congrArg Prod.snd he
      simp only [h1,h2,Equiv.apply_symm_apply] }

/-- A fresh independent uniform seed realizes the exact normalized
available-box and starting-plane distribution. -/
theorem seed_average_eq_availablePlaneAverage {B : ℕ} (hB : 0 < B) {A : Finset I}
    (ha : A.Nonempty) (f : I → Fin B × Fin B → ℝ) :
    (∑ s : ProbeSeed I B, f (s.action ha).1 (s.action ha).2) /
        (Fintype.card (ProbeSeed I B):ℝ) =
      availablePlaneAverage A f := by
  let Rest := ∀ S : {S : Finset I // S ≠ A}, SeedChoice S.val
  let e := seedSplit (B := B) ha
  let g (a : (↥A × (Fin B × Fin B)) × Rest) := f a.1.1.val a.1.2
  have hsum : (∑ s : ProbeSeed I B, f (s.action ha).1 (s.action ha).2) = ∑ a, g a := by
    exact e.sum_comp g
  have hcard : (Fintype.card (ProbeSeed I B):ℝ) = (A.card:ℝ)*(B:ℝ)^2*(Fintype.card Rest:ℝ) := by
    calc
      _ = (Fintype.card ((↥A × (Fin B × Fin B)) × Rest):ℝ) := by exact_mod_cast Fintype.card_congr e
      _ = _ := by simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]; push_cast; ring
  have hR : (Fintype.card Rest:ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hA : (A.card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr ha
  have hB' : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [hsum,hcard,Fintype.sum_prod_type]
  simp only [g,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  change ((Fintype.card Rest:ℝ)*(∑ j : ↥A, ∑ u : Fin B × Fin B, f j.val u)) /
    ((A.card:ℝ)*(B:ℝ)^2*(Fintype.card Rest:ℝ)) = _
  rw [Finset.sum_coe_sort A (fun j => ∑ u : Fin B × Fin B, f j u)]
  unfold availablePlaneAverage
  simp_rw [← Finset.mul_sum]
  field_simp

end LorentzMirror.Retention.ClippedUnionExterior
