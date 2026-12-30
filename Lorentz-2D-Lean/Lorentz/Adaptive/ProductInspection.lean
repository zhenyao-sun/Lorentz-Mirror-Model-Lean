module

public import Lorentz.Adaptive.Inspection

@[expose] public section

namespace Lorentz.Adaptive

open scoped BigOperators
open Classical

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-- Independent finite coordinates with the indicated one-site laws. -/
noncomputable def FiniteLaw.product (u : ∀ i, FiniteLaw (A i)) : FiniteLaw (∀ i, A i) where
  mass := productMass fun i => (u i).mass
  nonneg x := Finset.prod_nonneg fun _ _ => (u _).nonneg _
  sum_mass := by
    simpa only [productMass, Fintype.piFinset_univ, FiniteLaw.sum_mass,
      Finset.prod_const_one] using
      (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (A i))) (fun i => (u i).mass)).symm

theorem FiniteLaw.eq_of_mass_eq {Ω : Type*} [Fintype Ω] {p q : FiniteLaw Ω}
    (h : ∀ x, p.mass x = q.mass x) : p = q := by
  cases p
  cases q
  congr
  exact funext h

theorem FiniteLaw.component_mass_pos (u : ∀ i, FiniteLaw (A i)) {x : ∀ i, A i}
    (h : 0 < (FiniteLaw.product u).mass x) (i : ι) : 0 < (u i).mass (x i) := by
  by_contra! hbad
  have hzero := hbad.antisymm ((u i).nonneg (x i))
  change 0 < ∏ j, (u j).mass (x j) at h
  have hz : ∏ j, (u j).mass (x j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  rw [hz] at h
  exact lt_irrefl _ h

namespace StoppedSet

theorem observed_mass_pos (S : StoppedSet A) {p : FiniteLaw (∀ i, A i)} {x : ∀ i, A i}
    (hx : 0 < p.mass x) : 0 < (p.map S.observe).mass (S.observe x) := by
  rw [observed_mass_eq_fiber]
  exact hx.trans_le (Finset.single_le_sum (fun y _ => p.nonneg y)
    (mem_fiber.mpr (AgreeOn.refl _ x)))

/-- The product reference law gives the original coordinate mass on every uninspected site. -/
theorem conditional_product_mass (S : StoppedSet A) (u : ∀ i, FiniteLaw (A i))
    (x : ∀ i, A i) (i : ι) (hi : i ∉ S.sites x) (a : A i)
    (hx : 0 < ((FiniteLaw.product u).map S.observe).mass (S.observe x)) :
    ((FiniteLaw.product u).conditional S.observe (fun y => y i) (S.observe x)).mass a =
      (u i).mass a := by
  let C (j : ι) : Finset (A j) := if h : i = j then {h ▸ a} else Finset.univ
  have hC (y : ∀ i, A i) :
      (∀ j ∉ S.sites x, y j ∈ C j) ↔ y i = a := by
    constructor
    · intro h
      simpa [C] using h i hi
    · intro hy j _
      by_cases h : i = j
      · subst j
        simpa [C] using hy
      · simp [C, h]
  have hJ : ((FiniteLaw.product u).map (fun y => (S.observe y, y i))).mass (S.observe x, a) =
      eventMass (productMass fun j => (u j).mass) (S.restrictedFiber x C) := by
    rw [FiniteLaw.map_mass]
    exact Finset.sum_congr (by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, observe_eq_iff,
        mem_restrictedFiber, hC]
      exact and_congr ⟨S.observation_equivalence.symm, S.observation_equivalence.symm⟩ Iff.rfl)
      fun _ _ => rfl
  rw [FiniteLaw.conditional_mass_of_pos _ _ _ _ _ hx, hJ, observed_mass_eq_fiber]
  have hs : ∀ j, ∑ b, (u j).mass b = 1 := fun j => (u j).sum_mass
  have hpos : eventMass (productMass fun j => (u j).mass) (S.fiber x) ≠ 0 := by
    rw [observed_mass_eq_fiber] at hx
    exact hx.ne'
  change eventMass (productMass fun j => (u j).mass) (S.restrictedFiber x C) /
    eventMass (productMass fun j => (u j).mass) (S.fiber x) = _
  rw [conditionalMass_restrictedFiber _ _ hs _ _ hpos]
  have him : i ∈ (S.sites x)ᶜ := Finset.mem_compl.mpr hi
  rw [← Finset.mul_prod_erase _ _ him]
  have hrest : ∏ j ∈ (S.sites x)ᶜ.erase i, eventMass (u j).mass (C j) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [C, Ne.symm (Finset.mem_erase.mp hj).1, eventMass, FiniteLaw.sum_mass]
  rw [hrest, mul_one]
  simp [C, eventMass]

theorem conditional_known_mass (S : StoppedSet A) (p : FiniteLaw (∀ i, A i)) (x : ∀ i, A i)
    (i : ι) (hi : i ∈ S.sites x) (a : A i)
    (hx : 0 < (p.map S.observe).mass (S.observe x)) :
    (p.conditional S.observe (fun y => y i) (S.observe x)).mass a =
      if x i = a then 1 else 0 := by
  rw [FiniteLaw.conditional_mass_of_pos _ _ _ _ _ hx]
  have hF (y : ∀ j, A j) (hy : S.observe y = S.observe x) : y i = x i :=
    ((S.observation_equivalence.symm ((S.observe_eq_iff y x).mp hy)) i hi).symm
  by_cases h : x i = a
  · subst a
    have heq : (p.map (fun y => (S.observe y, y i))).mass (S.observe x, x i) =
        (p.map S.observe).mass (S.observe x) := by
      simp only [FiniteLaw.map_mass, Prod.mk.injEq]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.left, fun hy => ⟨hy, hF y hy⟩⟩
    simp [heq, hx.ne']
  · have heq : (p.map (fun y => (S.observe y, y i))).mass (S.observe x, a) = 0 := by
      rw [FiniteLaw.map_mass]
      have hnone : (Finset.univ.filter fun y => (S.observe y, y i) = (S.observe x, a)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy₁, hy₂⟩ := Prod.mk.inj (Finset.mem_filter.mp hy).2
        exact h ((hF y hy₁).symm.trans hy₂)
      rw [hnone, Finset.sum_empty]
    simp [heq, h]

end StoppedSet

end Lorentz.Adaptive
