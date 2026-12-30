import LorentzMirror.Escape.Retention.HierarchyCurrent
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Ring.GeomSum

namespace LorentzMirror.Retention

open scoped Classical BigOperators

private theorem current_cross_le {E : Type*} [Fintype E] (J K : E → ℝ) :
    (∑ e, J e * K e) ≤ Real.sqrt (∑ e, (J e)^2) * Real.sqrt (∑ e, (K e)^2) := by
  have hj : 0 ≤ ∑ e, (J e)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk : 0 ≤ ∑ e, (K e)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ Real.sqrt (∑ e, (J e)^2) * Real.sqrt (∑ e, (K e)^2) := by positivity
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E) J K
  by_contra! hh
  have hsq := mul_lt_mul_of_pos_right hh (lt_of_le_of_lt hp hh)
  have hsq' := mul_le_mul_of_nonneg_left hh.le hp
  have he : (Real.sqrt (∑ e, (J e)^2) * Real.sqrt (∑ e, (K e)^2))^2 =
      (∑ e, (J e)^2) * ∑ e, (K e)^2 := by rw [mul_pow,Real.sq_sqrt hj,Real.sq_sqrt hk]
  nlinarith

/-- The energy of a superposition is bounded by the square of the sum of
the individual energy norms. No disjointness between levels is needed. -/
theorem current_energy_sum_le {E I : Type*} [Fintype E] [Fintype I] (J : I → E → ℝ) :
    (∑ e, (∑ i, J i e)^2) ≤ (∑ i, Real.sqrt (∑ e, (J i e)^2))^2 := by
  simp only [pow_two,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => by simpa only [pow_two] using current_cross_le (J i) (J j)

variable (L : CurrentLevel)

/-- Currents carrying successive ancestor mass differences telescope to
the desired descendant mass. Their energy norms can be summed even
when the physical face edges overlap between levels. -/
theorem telescoping_face_current (N : ℕ)
    (m : ℕ → L.Vertex → ℝ) (J : Fin N → L.Edge → ℝ) (top : L.Edge → ℝ)
    (hdiv : ∀ (i : Fin N) x, L.divergence (J i) x = m i.val x - m (i.val+1) x)
    (htop : ∀ x, L.divergence top x = m N x) :
    ∃ F : L.Edge → ℝ, (∀ x, L.divergence F x = m 0 x) ∧
      L.energy F ≤ (Real.sqrt (L.energy top) + ∑ i, Real.sqrt (L.energy (J i)))^2 := by
  let S (k : Option (Fin N)) := k.elim top J
  let F : L.Edge → ℝ := fun e => ∑ k, S k e
  refine ⟨F, ?_, ?_⟩
  · intro x
    change currentDivergence L.tail L.head F x = _
    unfold F
    rw [currentDivergence_sum,Fintype.sum_option]
    change L.divergence top x + ∑ i : Fin N, L.divergence (J i) x = _
    simp only [htop,hdiv]
    rw [Fin.sum_univ_eq_sum_range (fun k => m k x - m (k+1) x),
      Finset.sum_range_sub']
    ring
  · have h := current_energy_sum_le S
    rw [Fintype.sum_option] at h
    exact h


private theorem sum_geom_nonneg_le (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) (N : ℕ) :
    (∑ i ∈ Finset.range N, q^i) ≤ 1 / (1-q) := by
  apply (le_div_iff₀ (sub_pos.mpr h1)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg h0 _)

/-- Assemble the ancestor currents with their geometric norm decay.
This packages the telescoping and summation steps of the retained-face
estimate, with the top transfer assigned to the last level. -/
theorem geometric_face_current (N j : ℕ)
    (m : ℕ → L.Vertex → ℝ) (J : Fin N → L.Edge → ℝ) (top : L.Edge → ℝ)
    (hdiv : ∀ (i : Fin N) x, L.divergence (J i) x = m i.val x - m (i.val+1) x)
    (htop : ∀ x, L.divergence top x = m N x)
    (A q : ℝ) (hA : 0 ≤ A) (h0 : 0 ≤ q) (h1 : q < 1)
    (hJ : ∀ i, Real.sqrt (L.energy (J i)) ≤ A * q^(j+i.val))
    (hTop : Real.sqrt (L.energy top) ≤ A * q^(j+N)) :
    ∃ F : L.Edge → ℝ, (∀ x, L.divergence F x = m 0 x) ∧
      L.energy F ≤ (A * q^j / (1-q))^2 := by
  obtain ⟨F,hF,hE⟩ := telescoping_face_current L N m J top hdiv htop
  refine ⟨F,hF,hE.trans ?_⟩
  have hsum : Real.sqrt (L.energy top) + ∑ i : Fin N, Real.sqrt (L.energy (J i)) ≤
      A * q^j / (1-q) := by
    calc
      _ ≤ A * q^(j+N) + ∑ i : Fin N, A * q^(j+i.val) :=
        add_le_add hTop (Finset.sum_le_sum fun i _ => hJ i)
      _ = (A*q^j) * ∑ i ∈ Finset.range (N+1), q^i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => A * q^(j+i)),Finset.sum_range_succ,mul_add,add_comm]
        simp only [pow_add,← mul_assoc,Finset.mul_sum]
      _ ≤ _ := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left (sum_geom_nonneg_le q h0 h1 (N+1)) (by positivity)
  exact pow_le_pow_left₀ (by positivity) hsum 2

/-- Squared dual bound for simultaneously testing the face masses. The
first term is obtained by testing the cell current against cell means.
The second term comes from the complete-face comparison in each cell. -/
theorem faceMass_dual_le {C E : Type*} [Fintype C] [Fintype E]
    (m avg err : C → ℝ) (J drop : E → ℝ) (A B Ecell Egraph : ℝ)
    (hmean : ∑ c, m c * avg c = ∑ e, J e * drop e)
    (hcurrent : ∑ e, (J e)^2 ≤ A) (hdrop : ∑ e, (drop e)^2 ≤ Egraph)
    (hmass : ∑ c, (m c)^2 ≤ B) (herror : ∑ c, (err c)^2 ≤ Ecell)
    (hgraph : Egraph ≤ Ecell) :
    (∑ c, m c * (avg c + err c))^2 ≤ 2*(A+B)*Ecell := by
  have h1 : (∑ c, m c * avg c)^2 ≤ A * Ecell := by
    rw [hmean]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    exact mul_le_mul hcurrent (hdrop.trans hgraph)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hcurrent)
  have h2 : (∑ c, m c * err c)^2 ≤ B * Ecell :=
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul hmass herror
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hmass))
  simp only [mul_add,Finset.sum_add_distrib]
  nlinarith [sq_nonneg ((∑ c,m c*avg c) - (∑ c,m c*err c))]

end LorentzMirror.Retention
