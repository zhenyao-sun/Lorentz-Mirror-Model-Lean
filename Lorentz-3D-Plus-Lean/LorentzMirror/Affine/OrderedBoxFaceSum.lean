import LorentzMirror.Affine.FullBoxFaceFourth
import LorentzMirror.Affine.OrderedLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

/-- Average over the actual complete row indexing. The normalization
is the number of cells, and the surface error vanishes first at any
fixed cut rate. -/
theorem ordered_boxFaceSum {d b : ℕ} (hb : 1 < b) (hd : 0 < d) (radius : ℕ)
    {Λ : Type} (cuts : Filter Λ) (rate : Λ → I)
    (hr : Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0))
    (pay : ∀ top, BoxFaceIndex d (b^top) → Λ → ℝ) (U : ℝ → ℝ) (hU : Continuous U)
    (hU₀ : ∀ i, 0 ≤ U (rate i : ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hgood : ∀ top i (j : BoxFaceIndex d (b^top)), 0 < top →
      j ∉ boxBoundaryFaces d (b^top) radius → pay top j i ≤ U (rate i : ℝ))
    (hbad : ∀ top i (j : BoxFaceIndex d (b^top)), 0 < top →
      j ∈ boxBoundaryFaces d (b^top) radius → pay top j i ≤ C) :
    OrderedUpper cuts (fun top i => (∑ j, pay top j i) / ((b^top : ℕ) : ℝ)^d)
      ((2*(d : ℝ))*U 0) := by
  intro eps heps
  let count : ℝ := 2*(d : ℝ)
  have hcount : 0 < count := by dsimp [count]; positivity
  have hcut : Tendsto (fun i => count*U (rate i : ℝ)) cuts (𝓝 (count*U 0)) := by
    have h : Continuous (fun r => count*U r) := hU.const_mul count
    exact (h.continuousAt (x := 0)).tendsto.comp hr
  have hsurf := (boxBoundaryFaces_fraction_tendsto (d := d) radius b hb).mul_const C
  rw [zero_mul] at hsurf
  filter_upwards [(tendsto_order.mp hcut).2 (count*U 0+eps/2) (by linarith)] with i hi
  filter_upwards [(tendsto_order.mp hsurf).2 (eps/2) (by linarith),Filter.eventually_gt_atTop (0 : ℕ)]
    with top hsurf' htop
  let S := b^top
  let bad := boxBoundaryFaces d S radius
  have hS : 0 < S := Nat.pow_pos (by omega)
  letI : NeZero S := ⟨hS.ne'⟩
  have hS₁ : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hN : (0 : ℝ) < (S : ℝ)^d := pow_pos (by positivity) _
  have hcard : (Fintype.card (BoxFaceIndex d S) : ℝ) ≤ count*(S : ℝ)^d := by
    rw [card_boxFaceIndex]
    push_cast
    have hpow : (S : ℝ)^d = (S : ℝ)^(d-1)*S := by
      rw [← pow_succ,show d-1+1 = d by omega]
    rw [hpow]
    dsimp only [count]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hS₁)
      (show 0 ≤ (d : ℝ)*(S : ℝ)^(d-1) by positivity)]
  have hbound : (∑ j : BoxFaceIndex d S, pay top j i) ≤
      (Fintype.card (BoxFaceIndex d S) : ℝ)*U (rate i : ℝ) + (bad.card : ℝ)*C := by
    have hsum : (∑ j : BoxFaceIndex d S, pay top j i) ≤
        ∑ j : BoxFaceIndex d S, (U (rate i : ℝ) + if j ∈ bad then C else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j ∈ bad
      · rw [if_pos hj]
        exact (hbad top i j htop hj).trans (le_add_of_nonneg_left (hU₀ i))
      · simpa only [if_neg hj,add_zero] using hgood top i j htop hj
    apply hsum.trans_eq
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have he : (Finset.univ.filter fun j => j ∈ bad) = bad := by
      ext j
      simp
    rw [he]
  have hpay : (∑ j : BoxFaceIndex d S, pay top j i) / (S : ℝ)^d ≤
      count*U (rate i : ℝ) + ((bad.card : ℝ) / (S : ℝ)^d)*C := by
    apply (div_le_iff₀ hN).mpr
    refine hbound.trans ?_
    have h := mul_le_mul_of_nonneg_right hcard (hU₀ i)
    field_simp
    nlinarith only [h]
  exact hpay.trans (by dsimp only [bad,S] at hsurf' ⊢; linarith only [hi,hsurf'])

end
end LorentzMirror.Affine.Raw
