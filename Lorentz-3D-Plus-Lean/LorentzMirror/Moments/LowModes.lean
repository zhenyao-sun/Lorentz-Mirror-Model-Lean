import LorentzMirror.Moments.Covariance

open scoped BigOperators

namespace LorentzMirror.Moments

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

theorem sqMass_pos {u : I → ℝ} (hu : u ≠ 0) : 0 < sqMass u := by
  have h : ∃ x, u x ≠ 0 := by
    by_contra! h
    apply hu
    exact funext h
  obtain ⟨x, hx⟩ := h
  have hs : 0 < (u x) ^ 2 := sq_pos_of_ne_zero hx
  exact hs.trans_le (Finset.single_le_sum (fun x _ => sq_nonneg (u x)) (Finset.mem_univ x))

/-- Dimension bound behind the heat-trace eigenvalue count. A coercive
energy estimate on the kernel of the imposed constraints forces the
low-energy subspace to inject into the space of constraint values. -/
theorem lowModes_finrank_le {n : ℕ} (test : (I → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (U : Submodule ℝ (I → ℝ)) {a C : ℝ} (hC : 0 ≤ C) (hsmall : C * a < 1)
    (hground : ∀ u, test u = 0 → sqMass u ≤ C * G.energy u)
    (hlow : ∀ u ∈ U, G.energy u ≤ a * sqMass u) :
    Module.finrank ℝ U ≤ n := by
  let testU := test.comp U.subtype
  have hi : Function.Injective testU := by
    refine (injective_iff_map_eq_zero testU).2 fun u hu => ?_
    by_contra hn
    have hp : 0 < sqMass u.val := sqMass_pos (fun h => hn (Subtype.ext h))
    have h1 := hground u.val hu
    have h2 := mul_le_mul_of_nonneg_left (hlow u.val u.property) hC
    have h3 := mul_lt_mul_of_pos_right hsmall hp
    rw [one_mul] at h3
    apply (not_lt_of_ge (h1.trans h2))
    simpa only [mul_assoc] using h3
  simpa using testU.finrank_le_finrank_of_injective hi

end LorentzMirror.Moments
