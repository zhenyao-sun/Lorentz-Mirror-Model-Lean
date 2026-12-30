import LorentzMirror.Homogenization.RareRoot.SuperlevelPacking
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators Topology

namespace LorentzMirror.Homogenization
namespace LocallyFiniteArrows

/-- Splitting an undirected comparison edge into two source halves
cannot leave a component without a source. Remaining edges may be reoriented. -/
theorem reaches_source_of_single_split {V E F : Type*}
    (original : LocallyFiniteArrows V E) (split : LocallyFiniteArrows (V ⊕ Bool) F)
    (root : E) (hconn : ∀ v, Relation.ReflTransGen original.Undirected (original.tail root) v)
    (sourceEnd : Bool → V)
    (hends : sourceEnd false = original.tail root ∧ sourceEnd true = original.head root)
    (hhalf : ∀ s, split.Undirected (.inl (sourceEnd s)) (.inr s))
    (hsource : ∀ s, split.source (.inr s))
    (hkeep : ∀ e ≠ root, split.Undirected (.inl (original.tail e)) (.inl (original.head e))) :
    ∀ v, ∃ s, split.source s ∧ Relation.ReflTransGen split.Undirected v s := by
  have hrev {x y : V ⊕ Bool} (h : split.Undirected x y) : split.Undirected y x := by
    obtain ⟨e, he | he⟩ := h
    · exact ⟨e, Or.inr he⟩
    · exact ⟨e, Or.inl he⟩
  have hleft (s : Bool) :
      ∃ x, split.source x ∧ Relation.ReflTransGen split.Undirected (.inl (sourceEnd s)) x :=
    ⟨.inr s, hsource s, .single (hhalf s)⟩
  intro v
  cases v with
  | inr s => exact ⟨.inr s, hsource s, .refl⟩
  | inl v =>
      have hv := hconn v
      induction hv with
      | refl => simpa only [hends.1] using hleft false
      | @tail x y _ h ih =>
          obtain ⟨e, he | he⟩ := h
          · by_cases heq : e = root
            · subst e
              simpa only [hends.2, he.2] using hleft true
            · obtain ⟨s, hs, hp⟩ := ih
              refine ⟨s, hs, hp.head ?_⟩
              simpa only [he.1, he.2] using hrev (hkeep e heq)
          · by_cases heq : e = root
            · subst e
              simpa only [hends.1, he.1] using hleft false
            · obtain ⟨s, hs, hp⟩ := ih
              refine ⟨s, hs, hp.head ?_⟩
              simpa only [he.1, he.2] using hkeep e heq

/-- Finite strict superlevels for the two signs of both components
give the complex exclusion through the existing finite maximum principle. -/
theorem complex_eq_zero_of_finite_high_components {V E : Type*}
    (G : LocallyFiniteArrows V E) (u : V → ℂ)
    (hbalance : ∀ v, (G.inArrows v).card ≤ (G.outArrows v).card)
    (hreach : ∀ v, ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected v s)
    (hharm : ∀ v, ∑ a ∈ G.outArrows v, (u v - u (G.head a)) = 0)
    (hfinite : ∀ (coord : ℂ →+ ℝ), (coord = Complex.reAddGroupHom ∨ coord = Complex.imAddGroupHom) →
      ∀ (sign : ℝ) (_ : sign = 1 ∨ sign = -1) r (_ : 0 < r) v,
        (G.highComponent (fun x => sign * coord (u x)) r v).Finite) :
    u = 0 := by
  have hreal (coord : ℂ →+ ℝ) (hc : coord = Complex.reAddGroupHom ∨ coord = Complex.imAddGroupHom)
      (sign : ℝ) (hs : sign = 1 ∨ sign = -1) (v : V) : sign * coord (u v) ≤ 0 := by
    apply G.nonpos_of_finite_high_components (fun x => sign * coord (u x)) hbalance hreach _ _
    · intro x
      simp only [← mul_sub, ← map_sub, ← Finset.mul_sum, ← map_sum, hharm, map_zero, mul_zero]
    · exact hfinite coord hc sign hs
  funext v
  apply Complex.ext
  · have hp := hreal _ (Or.inl rfl) 1 (Or.inl rfl) v
    have hn := hreal _ (Or.inl rfl) (-1) (Or.inr rfl) v
    change 1 * (u v).re ≤ 0 at hp
    change (-1) * (u v).re ≤ 0 at hn
    change (u v).re = 0
    linarith
  · have hp := hreal _ (Or.inr rfl) 1 (Or.inl rfl) v
    have hn := hreal _ (Or.inr rfl) (-1) (Or.inr rfl) v
    change 1 * (u v).im ≤ 0 at hp
    change (-1) * (u v).im ≤ 0 at hn
    change (u v).im = 0
    linarith

/-- The radial exclusion interface takes a common local charge for a large
complex value. Initial annuli can be chosen beyond the two artificial sources. -/
theorem complex_eq_zero_of_annularCharge {V E A : Type*}
    (G : LocallyFiniteArrows V E) (u : V → ℂ)
    (hbalance : ∀ v, (G.inArrows v).card ≤ (G.outArrows v).card)
    (hreach : ∀ v, ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected v s)
    (hharm : ∀ v, ∑ a ∈ G.outArrows v, (u v - u (G.head a)) = 0)
    (radius : V → ℕ) (hproper : ∀ r, {x | radius x < r}.Finite)
    (base ℓ N : ℕ → ℕ) (ambient : ℕ → Finset A)
    (window : ℕ → V → Finset A) (charge : A → ℝ)
    (hscale : ∀ v, ∀ᶠ k in Filter.atTop, radius v < base k ∧ 0 < ℓ k ∧ 0 < N k)
    (hjump : ∀ᶠ k in Filter.atTop, ∀ x y, G.Undirected x y →
      radius x < base k + 4 * ℓ k * N k → radius y ≤ radius x + ℓ k)
    (hwindow : ∀ a > 0, ∃ c > 0, ∀ᶠ k in Filter.atTop, ∀ x, a < ‖u x‖ →
      base k ≤ radius x → radius x < base k + 4 * ℓ k * N k →
      window k x ⊆ ambient k ∧ c ≤ ∑ e ∈ window k x, charge e)
    (hdisj : ∀ᶠ k in Filter.atTop, ∀ x y,
      radius x + 2 * ℓ k < radius y → Disjoint (window k x) (window k y))
    (hnonneg : ∀ e, 0 ≤ charge e)
    (hbudget : Filter.Tendsto (fun k => (∑ e ∈ ambient k, charge e) / (N k : ℝ))
      Filter.atTop (nhds 0)) :
    u = 0 := by
  apply G.complex_eq_zero_of_finite_high_components u hbalance hreach hharm
  intro coord hc sign hs a ha v
  obtain ⟨c, hcpos, hw⟩ := hwindow a ha
  apply G.finite_highComponent_of_annularCharge _ _ _ radius hproper base ℓ N ambient window
    charge c hcpos (hscale v) hjump _ hdisj hnonneg hbudget
  filter_upwards [hw] with k hk x hx hlow hhigh
  apply hk x _ hlow hhigh
  refine hx.1.trans_le ?_
  have hcoord : |coord (u x)| ≤ ‖u x‖ := by
    rcases hc with rfl | rfl
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  rcases hs with rfl | rfl
  · simpa only [one_mul] using (le_abs_self (coord (u x))).trans hcoord
  · simpa only [neg_mul, one_mul] using (neg_le_abs (coord (u x))).trans hcoord

/-- Restoring the one undirected comparison jump costs even for
arbitrary boundary data, with a uniform bound from boundedness. -/
theorem gluedJump_square_le {V : Type*} (u : V → ℂ) (C : ℝ)
    (hb : ∀ x, ‖u x‖ ≤ C) (x y : V) :
    ‖u x - u y‖^2 ≤ 4*C^2 := by
  have h := (norm_sub_le (u x) (u y)).trans (add_le_add (hb x) (hb y))
  have h₂ := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).2 h
  nlinarith

end LocallyFiniteArrows
end LorentzMirror.Homogenization
