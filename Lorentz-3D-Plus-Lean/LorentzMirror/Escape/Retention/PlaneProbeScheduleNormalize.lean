import LorentzMirror.Escape.Retention.PlaneProbeScheduleMixture
import LorentzMirror.Escape.Retention.PlaneProbeSelectionTail

namespace LorentzMirror.Retention.PlaneProbeSchedule

open ExteriorLinks
open scoped Classical BigOperators

variable {d N R : ℕ}

noncomputable def geometricWeight (t : ℝ) (n : ℕ) : ℝ := t*(1-t)^n

noncomputable def directionTailWeight (p : ℝ) (a : Port d)
    (depart : Fin N → Port d) (next : Port d) (pad : ProbeWords d R) : ℝ :=
  transverseWordWeight a ((List.ofFn depart) ++ [next]) *
    freeWordWeight p pad.ports next

theorem weight_eq_product (p : ℝ) (a : Port d) (s : PlaneProbeSchedule d N R) :
    s.weight p a = directionTailWeight p a s.2.1 s.2.2.2.1 s.2.2.2.2 *
      geometricWeight (freshTransverseProb d p) s.1.val *
      ∏ i, geometricWeight (freshTransverseProb d p) (s.2.2.1 i).val := by
  unfold weight directionTailWeight geometricWeight
  dsimp only
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum,pow_succ,pow_add]
  ring

theorem geometricWeight_sum_le (M : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (∑ i : Fin M, geometricWeight t i.val) ≤ 1 := by
  unfold geometricWeight
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range,mul_comm]
  have h := geom_sum_mul_of_le_one (show 1-t ≤ (1 : ℝ) by linarith [ht.1]) M
  rw [show 1-(1-t)=t by ring] at h
  exact h.le.trans (sub_le_self _ (pow_nonneg (sub_nonneg.mpr ht.2) _))

theorem geometricWeight_product_sum_le {J : Type*} [Fintype J] [DecidableEq J]
    (M : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (∑ len : J → Fin M, ∏ i, geometricWeight t (len i).val) ≤ 1 := by
  have ht0 := ht.1
  have hq := sub_nonneg.mpr ht.2
  rw [← Fintype.prod_sum (fun (_ : J) (j : Fin M) => geometricWeight t j.val)]
  exact (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by unfold geometricWeight; positivity)
    (fun _ _ => geometricWeight_sum_le M ht)).trans_eq (by simp)

theorem directionTailWeight_nonneg {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (a : Port d) (depart : Fin N → Port d) (next : Port d) (pad : ProbeWords d R) :
    0 ≤ directionTailWeight p a depart next pad := by
  have hz : ∀ (w : List (Port d)) (b : Port d), 0 ≤ freeWordWeight p w b := by
    intro w
    induction w with
    | nil => intro b; exact zero_le_one
    | cons v w ih => intro b; exact mul_nonneg (freshScatter_nonneg hp _ _) (ih _)
  exact mul_nonneg (transverseWordWeight_nonneg hd a _) (hz _ _)

private theorem transverseDirections_snoc_sum (hd : 2 ≤ d) (a : Port d) (N : ℕ) :
    (∑ depart : Fin N → Port d, ∑ next : Port d,
      transverseWordWeight a ((List.ofFn depart) ++ [next])) = 1 := by
  induction N generalizing a with
  | zero =>
    let x : Fin 0 → Port d := Fin.elim0
    have hx (depart : Fin 0 → Port d) : depart = x := Subsingleton.elim _ _
    have hone : (∑ _ : Fin 0 → Port d, (1 : ℝ)) = 1 := by
      rw [Finset.sum_eq_single x]
      · intro f _ h
        exact (h (hx f)).elim
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
    have hf (depart : Fin 0 → Port d) :
        (∑ next : Port d, transverseWordWeight a (List.ofFn depart ++ [next])) = 1 := by
      simpa [transverseWordWeight] using transverseDirection_sum hd a
    simp_rw [hf]
    exact hone
  | succ N ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+1) => Port d))]
    rw [Fintype.sum_prod_type]
    change (∑ b : Port d, ∑ w : Fin N → Port d, ∑ next : Port d,
      transverseWordWeight a ((List.ofFn (Fin.cons b w)) ++ [next])) = 1
    simp only [List.ofFn_cons,List.cons_append,transverseWordWeight,← Finset.mul_sum,ih,mul_one]
    exact transverseDirection_sum hd a

/-- The combined direction and padded-suffix law is normalized over
all direction words and every final following turn. -/
theorem directionTailWeight_sum (hd : 2 ≤ d) (p : ℝ) (a : Port d) :
    (∑ depart : Fin N → Port d, ∑ next : Port d, ∑ pad : ProbeWords d R,
      directionTailWeight p a depart next pad) = 1 := by
  simp only [directionTailWeight,← Finset.mul_sum,freeWordWeight_sum,mul_one]
  exact transverseDirections_snoc_sum hd a N

/-- Total mass of the padded schedule sampler, before imposing the
observed-clock and desired-axis selection tests. -/
theorem weight_sum_le (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a : Port d) :
    (∑ s : PlaneProbeSchedule d N R, s.weight p a) ≤ 1 := by
  let t := freshTransverseProb d p
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := transverseProb_mem hd hp
  let g := fun len : Fin N → Fin (R+1) => ∏ i, geometricWeight t (len i).val
  let F := fun (first : Fin (R+1)) (depart : Fin N → Port d)
      (len : Fin N → Fin (R+1)) (next : Port d) (pad : ProbeWords d R) =>
    directionTailWeight p a depart next pad * (geometricWeight t first.val * g len)
  have he :
      (∑ s : PlaneProbeSchedule d N R, s.weight p a) =
      ∑ first, ∑ depart, ∑ len, ∑ next, ∑ pad, F first depart len next pad := by
    have he' (s : PlaneProbeSchedule d N R) :
        s.weight p a = F s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
      rw [weight_eq_product,mul_assoc]
    simp_rw [he']
    simp only [PlaneProbeSchedule,Fintype.sum_prod_type]
  rw [he]
  have horder (first : Fin (R+1)) (depart : Fin N → Port d) :
      (∑ len, ∑ next, ∑ pad, F first depart len next pad) =
        ∑ next, ∑ pad, ∑ len, F first depart len next pad := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro next _
    exact Finset.sum_comm
  simp_rw [horder]
  have hlen (first : Fin (R+1)) (depart : Fin N → Port d) (next : Port d) (pad : ProbeWords d R) :
      (∑ len, F first depart len next pad) ≤
      directionTailWeight p a depart next pad * geometricWeight t first.val := by
    have hg := geometricWeight_product_sum_le (J := Fin N) (R+1) ht
    change (∑ len, g len) ≤ 1 at hg
    have hcoeff : 0 ≤ directionTailWeight p a depart next pad * geometricWeight t first.val :=
      mul_nonneg (directionTailWeight_nonneg hd hp _ _ _ _)
        (mul_nonneg ht.1 (pow_nonneg (sub_nonneg.mpr ht.2) _))
    unfold F
    simp only [← mul_assoc,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hg hcoeff).trans_eq (mul_one _)
  refine (Finset.sum_le_sum fun first _ => Finset.sum_le_sum fun depart _ =>
    Finset.sum_le_sum fun next _ => Finset.sum_le_sum fun pad _ =>
      hlen first depart next pad).trans ?_
  simp only [← Finset.sum_mul,directionTailWeight_sum hd,one_mul]
  exact geometricWeight_sum_le (R+1) ht

end LorentzMirror.Retention.PlaneProbeSchedule
