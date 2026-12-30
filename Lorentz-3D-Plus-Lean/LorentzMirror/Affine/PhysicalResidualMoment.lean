import LorentzMirror.Affine.TrialFourthMoment
import LorentzMirror.Affine.DepthComparison
import LorentzMirror.Moments.DirectedReach

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (s : V.PathSigns ω)

private theorem difference_fourth_le (a b : ℝ) : (a-b)^4 ≤ 8*(a^4+b^4) := by
  have h : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a+b)]
  have h₁ := pow_le_pow_left₀ (sq_nonneg _) h 2
  have h₂ : (a^2+b^2)^2 ≤ 2*(a^4+b^4) := by nlinarith only [sq_nonneg (a^2-b^2)]
  nlinarith only [h₁,h₂]

/-- The actual bulk residual inherits fourth moments from the physical
coordinate increments, using the balanced directed graph and the
degree bound at physical ports. The estimate applies on failed
coupling samples because it only uses the actual graph. -/
theorem physical_remaining_fourth_le (a : V.Arrow ω core (V.orientationFromSigns ω core s) → ℝ)
    (K : ℕ) :
    let G := V.directed ω core (V.orientationFromSigns ω core s)
    (∑ x, (remaining G a K x)^4) ≤
      (8*(d : ℝ)^3 * (((K : ℝ)+1)^4+(K : ℝ)^4)) * ∑ e, (a e)^4 := by
  intro G
  let u := trial G a (K+1)
  let v := trial G a K
  have hb : G.Balanced := V.orientationFromSigns_balanced ω core s
  have hs : G.ReachesSink := V.physicalOrientation_reachesSink ω core s
  have he (x) : remaining G a K x = G.outDegree x * (u x-v x) := by
    have h := congrFun (trial_succ_sub G a K) x
    change u x-v x = _ at h
    rw [remaining,h]
  have hd (x) : (G.outDegree x)^4 ≤ (d : ℝ)^3 * G.outDegree x := by
    have hg := (G.positive_outDegree hs x).le
    have hh := pow_le_pow_left₀ hg (V.orientationFromSigns_outDegree_le ω core s x) 3
    calc
      _ = (G.outDegree x)^3 * G.outDegree x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh hg
  calc
    _ ≤ ∑ x, (d : ℝ)^3 * (G.outDegree x * (8*((u x)^4+(v x)^4))) := by
      apply Finset.sum_le_sum
      intro x _
      rw [he,mul_pow]
      have h := mul_le_mul (hd x) (difference_fourth_le (u x) (v x)) (by positivity)
        (mul_nonneg (by positivity) (G.positive_outDegree hs x).le)
      exact h.trans_eq (by ring)
    _ = (8*(d : ℝ)^3) * ((∑ x, G.outDegree x*(u x)^4) + ∑ x, G.outDegree x*(v x)^4) := by
      simp only [mul_add, Finset.sum_add_distrib,Finset.mul_sum]
      ring
    _ ≤ (8*(d : ℝ)^3) *
        (((((K+1 : ℕ) : ℝ)^4) * ∑ e, (a e)^4) + (K : ℝ)^4 * ∑ e, (a e)^4) :=
      mul_le_mul_of_nonneg_left (add_le_add (trial_fourth_le G hs hb a (K+1))
        (trial_fourth_le G hs hb a K)) (by positivity)
    _ = _ := by push_cast; ring

set_option maxHeartbeats 600000 in
/-- The squared actual bulk energy score is charged to the fourth
moment of corrected arrows, with no coupling-success restriction. -/
theorem physical_bulkTrialAt_sq_le (axis : Fin d) (p : ℝ) (K : ℕ) :
    let G := V.directed ω core (V.orientationFromSigns ω core s)
    let a := increment V ω core s axis p
    (∑ x : V.sites, (bulkTrialAt V ω core s axis p K x)^2) ≤
      (d : ℝ)*(8+128*(K : ℝ)^4)*∑ e, (a e)^4 := by
  intro G a
  let v e := corrected G a (trial G a K) e
  let w e := if e ∈ G.regularEdges then (v e)^2 else 0
  let f x := G.outFlux w x
  have hsite (x : V.sites) : (bulkTrialAt V ω core s axis p K x)^2 =
      ∑ i : V.Interior ω core, if i.val = x then (f i)^2 else 0 := by
    change (∑ i : V.Interior ω core, if i.val = x then f i else 0)^2 = _
    by_cases hx : ∃ i : V.Interior ω core, i.val = x
    · obtain ⟨i,rfl⟩ := hx
      have h (j : V.Interior ω core) : j.val = i.val ↔ j = i :=
        ⟨Subtype.ext,congrArg Subtype.val⟩
      simp_rw [h]
      simp
    · have he (i : V.Interior ω core) : i.val ≠ x := fun h => hx ⟨i,h⟩
      simp [he]
  have hsum : (∑ x : V.sites, (bulkTrialAt V ω core s axis p K x)^2) = ∑ i, (f i)^2 := by
    simp_rw [hsite]
    rw [Finset.sum_comm]
    simp
  have hrow (i : V.Interior ω core) : (f i)^2 ≤ (d : ℝ) * G.outFlux (fun e => (v e)^4) i := by
    let S := Finset.univ.filter (fun e => G.tail e = .inl i)
    have hout (g : V.Arrow ω core (V.orientationFromSigns ω core s) → ℝ) :
        G.outFlux g i = ∑ e ∈ S, g e := by
      unfold outFlux
      rw [show S = Finset.univ.filter (fun e => G.tail e = .inl i) from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : G.tail e = .inl i
      · simp only [if_pos he]
      · simp only [if_neg he]
    have hh := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w
    have hc : G.outDegree i = (S.card : ℝ) := by
      change G.outFlux (fun _ => 1) i = _
      rw [hout]
      simp
    have hd : (S.card : ℝ) ≤ d := by
      rw [← hc]
      exact V.orientationFromSigns_outDegree_le ω core s i
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    change (G.outFlux w i)^2 ≤ _
    rw [hout,hout]
    have hterm e : (w e)^2 ≤ (v e)^4 := by
      dsimp only [w]
      split
      · rw [← pow_mul]
      · rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact Even.pow_nonneg (by decide : Even 4) _
    exact hh.trans (mul_le_mul hd (Finset.sum_le_sum fun e _ => hterm e)
      (Finset.sum_nonneg fun e _ => sq_nonneg (w e)) (Nat.cast_nonneg d))
  have hv : (∑ i, G.outFlux (fun e => (v e)^4) i) ≤ ∑ e, (v e)^4 := by
    have h := G.sum_mul_outFlux (fun _ => 1) (fun e => (v e)^4)
    simp only [one_mul] at h
    rw [h]
    apply Finset.sum_le_sum
    intro e _
    cases ht : G.tail e <;> simp only [zeroExtend,ht,one_mul,zero_mul,le_refl]
    positivity
  rw [hsum]
  calc
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hrow i)
    _ = (d : ℝ) * ∑ i, G.outFlux (fun e => (v e)^4) i := (Finset.mul_sum ..).symm
    _ ≤ (d : ℝ) * ∑ e, (v e)^4 := mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (trial_corrected_fourth_le G
        (V.physicalOrientation_reachesSink ω core s) (V.orientationFromSigns_balanced ω core s) a K) (by positivity)

end LorentzMirror.Affine.CutVolume
