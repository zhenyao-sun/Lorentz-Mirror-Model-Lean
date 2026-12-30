import LorentzMirror.Escape.RootLate.RootTime

open Filter
open scoped BigOperators Topology Classical

namespace LorentzMirror.Escape.RootLate

open Retention

/-- Quantitative fresh-marginal survival for the actual root time window,
after averaging the successful displacement law. The bound is stated
on the surviving mass, so it never conditions on survival. -/
theorem postSeed_fresh_bound {d B : ℕ} (hd : 2 ≤ d) (hB : 0 < B)
    (L : ExteriorLinks (Grid d B) d) (R : RoutedRows L hB)
    (j : Fin d) (arms : Finset (Row hB j))
    (hkill : ∀ r ∈ arms, L.move
      (rowPoint hB j (R.order j) r ⟨B-1,by omega⟩,(R.port j).opposite) = none)
    {p α κ S H : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α)
    (hκ : 0 < κ) (hS : 0 ≤ S) (hH : 1024*rootResolventConstant d κ+2 ≤ H)
    (hm : 1 ≤ p*B) (hm' : p*B ≤ 2*H^4) (hcoverage : κ/(p*B) ≤ α)
    (hground : α * Fintype.card (Grid d B) ≤ (RoutedRows.groundSites hB j arms).card)
    (mass : Grid d B × Port d → ℝ) (hmass : ∀ x, 0 ≤ mass x ∧ mass x ≤ S*p^d)
    (htotal : ∑ x, mass x ≤ 1) :
    (∑ y, (propagateMass (L.kernel p))^[⌈H^14/p⌉₊] mass y) ≤
      (1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d)) := by
  let C := rootResolventConstant d κ
  let K := C*(p*B)^3/p
  let m := ⌈8*K⌉₊
  have hC : 0 ≤ C := by
    dsimp [C,rootResolventConstant,gridCoercivityConstant]
    positivity
  have hp₀ := hp.1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp' : p ∈ Set.Icc 0 1 := ⟨hp.1.le,hp.2⟩
  have hres (f : Grid d B × Port d → ℝ) :
      latticeNorm f ≤ K*latticeNorm (fun a => f a - freshPull L p f a) := by
    have h := grid_resolvent_bound L hd hB R j arms hα hp hkill hground f
    exact h.trans (mul_le_mul_of_nonneg_right
      (rootResolvent_scale (d := d) (B := B) hp hκ hα hm hcoverage) (latticeNorm_nonneg _))
  have hml : 8*K ≤ (m:ℝ)+1 := (Nat.le_ceil _).trans (by linarith)
  have ht : ⌊H⌋₊*(2*m) ≤ ⌈H^14/p⌉₊ := by
    have he : 8*K = 8*C*(p*B)^3/p := by dsimp [K]; ring
    simpa only [m,he] using continuation_block_budget C hC hp hH B hm'
  have hfresh := fresh_survival_after_blocks L hd hp' hK hres mass (S*p^d) (by positivity)
    hmass htotal m ⌊H⌋₊ hml
  have hanti := fresh_survival_antitone L hp' mass (fun x => (hmass x).1)
  refine (hanti ht).trans (hfresh.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcard : Fintype.card (Grid d B × Port d) = B^d*(2*d) := by
    simp [Grid,Port,Fintype.card_prod,Fintype.card_fun,Nat.mul_comm]
  have he : S*p^d*(Fintype.card (Grid d B × Port d):ℝ) = (S*(2*d))*(p*B)^d := by
    rw [hcard,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_pow]
    push_cast
    ring
  have hh : (1:ℝ) ≤ (p*B)^d := one_le_pow₀ hm
  have hbound : (p*B)^d ≤ 2^d*H^(4*d) := by
    have h := pow_le_pow_left₀ (show 0 ≤ p*(B:ℝ) by positivity) hm' d
    simpa only [mul_pow,pow_mul] using h
  rw [he, Real.sqrt_mul (by positivity : 0 ≤ S*(2*d))]
  have h₀ : 0 ≤ Real.sqrt (S*(2*d)) := Real.sqrt_nonneg _
  have hSQ : Real.sqrt ((p*B)^d) ≤ (p*B)^d := Real.sqrt_le_self_iff.mpr (Or.inr hh)
  exact (mul_le_mul_of_nonneg_left (hSQ.trans hbound) h₀).trans_eq (by ring)

/-- The verified bound on the fresh post-seed mass vanishes at the
logarithmic root scales. -/
theorem postSeed_fresh_bound_tendsto_zero (d : ℕ) (S : ℝ) :
    Tendsto (fun p : ℝ => (1/2:ℝ)^⌊-Real.log p⌋₊ *
      (Real.sqrt (S*(2*d))*2^d*(-Real.log p)^(4*d))) (𝓝[>] 0) (𝓝 0) := by
  have h := (log_block_error_tends_zero (4*d)).const_mul (Real.sqrt (S*(2*d))*2^d)
  rw [mul_zero] at h
  exact h.congr fun _ => by ring

end LorentzMirror.Escape.RootLate
