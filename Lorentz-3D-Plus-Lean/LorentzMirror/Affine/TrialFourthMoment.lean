import LorentzMirror.Affine.ProjectedResidual

open scoped Classical BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

private theorem fourth_sum_le {I : Type*} (s : Finset I) (f : I → ℝ) :
    (∑ i ∈ s, f i)^4 ≤ (s.card : ℝ)^3 * ∑ i ∈ s, (f i)^4 := by
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (f i)^2)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,← pow_mul] at h₁ h₂
  have h₃ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  simp only [← pow_mul, mul_pow] at h₃
  refine h₃.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg (s.card : ℝ))).trans_eq ?_)
  ring

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

private theorem degree_mul_mean_fourth (hs : G.ReachesSink) (a : E → ℝ) (x : I) :
    G.outDegree x * (G.outMean a x)^4 ≤ G.outFlux (fun e => (a e)^4) x := by
  let s := Finset.univ.filter (fun e => G.tail e = .inl x)
  have hflux (v : E → ℝ) : G.outFlux v x = ∑ e ∈ s, v e := by
    unfold outFlux
    rw [← Finset.sum_filter]
  have hd : G.outDegree x = s.card := by
    rw [outDegree,hflux]
    simp
  have hpos : 0 < (s.card : ℝ) := hd ▸ G.positive_outDegree hs x
  rw [outMean, hflux, hd, hflux, div_pow]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hpos 4)).2
  have h := mul_le_mul_of_nonneg_left (fourth_sum_le s a) hpos.le
  exact h.trans_eq (by ring)

theorem drift_fourth_le (hs : G.ReachesSink) (a : E → ℝ) :
    (∑ x, G.outDegree x * (drift G a x)^4) ≤ ∑ e, (a e)^4 := by
  calc
    _ ≤ ∑ x, G.outFlux (fun e => (a e)^4) x := Finset.sum_le_sum fun x _ =>
      degree_mul_mean_fourth G hs a x
    _ ≤ _ := by
      have h := G.sum_mul_outFlux (fun _ => 1) (fun e => (a e)^4)
      simp only [one_mul] at h
      rw [h]
      apply Finset.sum_le_sum
      intro e _
      cases he : G.tail e <;> simp [he]
      rw [show (4 : ℕ) = 2*2 by decide,pow_mul]
      exact sq_nonneg _

/-- Degree-weighted fourth moments contract under the killed transition.
The missing mass at terminal tails only improves the estimate. -/
theorem killed_fourth_le (hs : G.ReachesSink) (hb : G.Balanced) (u : I → ℝ) :
    (∑ x, G.outDegree x * (killed G u x)^4) ≤ ∑ x, G.outDegree x * (u x)^4 := by
  let z (v : I ⊕ T) := (zeroExtend u v)^4
  let a (e : E) := z (G.head e)
  have hn (v : I ⊕ T) : 0 ≤ z v := by
    change 0 ≤ (zeroExtend u v)^(2*2)
    rw [pow_mul]
    exact sq_nonneg _
  have hh := G.sum_mul_outFlux (fun _ => 1) a
  have hi := G.sum_mul_inFlux (fun x => (u x)^4) (fun _ => 1)
  simp only [one_mul,mul_one] at hh hi
  calc
    _ ≤ ∑ x, G.outFlux a x := Finset.sum_le_sum fun x _ =>
      degree_mul_mean_fourth G hs (fun e => zeroExtend u (G.head e)) x
    _ = ∑ e, zeroExtend (fun _ => 1) (G.tail e) * a e := hh
    _ ≤ ∑ e, a e := Finset.sum_le_sum fun e _ => by
      cases h : G.tail e <;> simp [h,a,hn]
    _ = ∑ x, (u x)^4 * G.inDegree x := by
      change _ = ∑ x, (u x)^4 * G.inFlux (fun _ => 1) x
      rw [hi]
      apply Finset.sum_congr rfl
      intro e _
      cases h : G.head e <;> simp [a,z,h]
    _ = _ := Finset.sum_congr rfl fun x _ => by rw [hb x,mul_comm]

private theorem trial_eq_sum_iterates (a : E → ℝ) (K : ℕ) :
    trial G a K = ∑ j ∈ Finset.range K, (killed G)^[j] (drift G a) := by
  induction K with
  | zero => simp [trial]
  | succ k ih =>
    rw [Finset.sum_range_succ,← ih,← trial_succ_sub G a k]
    abel

/-- The actual finite affine trial has fourth moment at most depth to the
fourth power times the full increment fourth moment. No maximum jump
length, spectral gap, or cut-rate-dependent factor is used. -/
theorem trial_fourth_le (hs : G.ReachesSink) (hb : G.Balanced) (a : E → ℝ) (K : ℕ) :
    (∑ x, G.outDegree x * (trial G a K x)^4) ≤ (K : ℝ)^4 * ∑ e, (a e)^4 := by
  have hiter (j : ℕ) :
      ∑ x, G.outDegree x * (((killed G)^[j] (drift G a)) x)^4 ≤ ∑ e, (a e)^4 := by
    induction j with
    | zero => simpa only [Function.iterate_zero,id_eq] using drift_fourth_le G hs a
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (killed_fourth_le G hs hb _).trans ih
  rw [trial_eq_sum_iterates]
  simp only [Finset.sum_apply]
  calc
    _ ≤ ∑ x, G.outDegree x * ((K : ℝ)^3 *
        ∑ j ∈ Finset.range K, (((killed G)^[j] (drift G a)) x)^4) := by
      apply Finset.sum_le_sum
      intro x _
      have h := fourth_sum_le (Finset.range K) (fun j => ((killed G)^[j] (drift G a)) x)
      rw [Finset.card_range] at h
      exact mul_le_mul_of_nonneg_left h (G.positive_outDegree hs x).le
    _ = (K : ℝ)^3 * ∑ j ∈ Finset.range K, ∑ x,
        G.outDegree x * (((killed G)^[j] (drift G a)) x)^4 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ (K : ℝ)^3 * ∑ _j ∈ Finset.range K, ∑ e, (a e)^4 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hiter j)) (by positivity)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range]; ring

private theorem add_fourth_le (a b : ℝ) : (a+b)^4 ≤ 8 * (a^4+b^4) := by
  have hs : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a-b)]
  have h₁ := pow_le_pow_left₀ (sq_nonneg _) hs 2
  have h₂ : (a^2+b^2)^2 ≤ 2*(a^4+b^4) := by nlinarith only [sq_nonneg (a^2-b^2)]
  calc
    _ = ((a+b)^2)^2 := by ring
    _ ≤ (2*(a^2+b^2))^2 := h₁
    _ ≤ _ := by nlinarith only [h₂]

/-- The weights entering the physical face and terminal residuals inherit
the increment fourth moment with a fixed-depth polynomial cost. -/
theorem trial_fluxWeight_fourth_le (hs : G.ReachesSink) (hb : G.Balanced) (a : E → ℝ) (K : ℕ) :
    (∑ e, (G.fluxWeight a (trial G a K) e)^4) ≤
      (1/2 + 8 * (K : ℝ)^4) * ∑ e, (a e)^4 := by
  let u := trial G a K
  have hhead : ∑ e, (zeroExtend u (G.head e))^4 = ∑ x, G.outDegree x * (u x)^4 := by
    have h := G.sum_mul_inFlux (fun x => (u x)^4) (fun _ => 1)
    calc
      _ = ∑ e, zeroExtend (fun x => (u x)^4) (G.head e) * 1 := by
        apply Finset.sum_congr rfl
        intro e _
        cases he : G.head e <;> simp [he]
      _ = ∑ x, (u x)^4 * G.inDegree x := h.symm
      _ = _ := Finset.sum_congr rfl fun x _ => by rw [hb x,mul_comm]
  calc
    _ ≤ ∑ e, 8 * ((a e / 2)^4 + (zeroExtend u (G.head e))^4) :=
      Finset.sum_le_sum fun e _ => add_fourth_le _ _
    _ = (1/2 : ℝ) * (∑ e, (a e)^4) + 8 * ∑ x, G.outDegree x * (u x)^4 := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,hhead]
      simp only [div_pow,← Finset.sum_div]
      ring
    _ ≤ _ := by
      have h := trial_fourth_le G hs hb a K
      change (∑ x, G.outDegree x * (u x)^4) ≤ _ at h
      nlinarith only [h]

/-- Fourth moment of the actual trial energy amplitude, with a constant
uniform in the size and cut rate of the directed graph. -/
theorem trial_corrected_fourth_le (hs : G.ReachesSink) (hb : G.Balanced) (a : E → ℝ) (K : ℕ) :
    (∑ e, (corrected G a (trial G a K) e)^4) ≤
      (8 + 128 * (K : ℝ)^4) * ∑ e, (a e)^4 := by
  let u := trial G a K
  let t (e : E) := zeroExtend u (G.tail e)
  let h (e : E) := zeroExtend u (G.head e)
  have htail : (∑ e, (t e)^4) = ∑ x, G.outDegree x * (u x)^4 := by
    have hf := G.sum_mul_outFlux (fun x => (u x)^4) (fun _ => 1)
    simp only [outDegree,mul_comm (G.outFlux _ _)]
    rw [hf]
    apply Finset.sum_congr rfl
    intro e _
    cases he : G.tail e <;> simp [he,t]
  have hhead : (∑ e, (h e)^4) = ∑ x, G.outDegree x * (u x)^4 := by
    have hf := G.sum_mul_inFlux (fun x => (u x)^4) (fun _ => 1)
    have heq : (∑ e, (h e)^4) = ∑ x, G.inDegree x * (u x)^4 := by
      simp only [inDegree,mul_comm (G.inFlux _ _)]
      rw [hf]
      apply Finset.sum_congr rfl
      intro e _
      cases he : G.head e <;> simp [he,h]
    rw [heq]
    exact Finset.sum_congr rfl (fun x _ => by rw [hb x])
  have hterm (e : E) : (corrected G a u e)^4 ≤ 8 * (a e)^4 + 64 * ((t e)^4 + (h e)^4) := by
    change (a e + (h e - t e))^4 ≤ _
    have h₁ := add_fourth_le (a e) (h e - t e)
    have h₂ : (h e - t e)^4 ≤ 8 * ((h e)^4 + (t e)^4) := by
      simpa [sub_eq_add_neg,show Even (4 : ℕ) from ⟨2,rfl⟩]
        using add_fourth_le (h e) (-t e)
    linarith only [h₁,h₂]
  have ht := trial_fourth_le G hs hb a K
  calc
    _ ≤ ∑ e, (8 * (a e)^4 + 64 * ((t e)^4 + (h e)^4)) :=
      Finset.sum_le_sum (fun e _ => hterm e)
    _ = 8 * (∑ e, (a e)^4) + 128 * ∑ x, G.outDegree x * (u x)^4 := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,htail,hhead]
      ring
    _ ≤ _ := by
      unfold u
      linarith only [ht]

end LorentzMirror.Affine
