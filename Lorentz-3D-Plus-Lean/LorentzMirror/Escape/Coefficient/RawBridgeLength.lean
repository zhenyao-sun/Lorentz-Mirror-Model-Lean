import LorentzMirror.Escape.Coefficient.RawBridgeLaw
import LorentzMirror.Escape.Coefficient.WordCutoff

open Filter Set Finset
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

noncomputable section

def RawBridgeWord.totalLength {d n : ℕ} {hd : 0 < d} (b : RawBridgeWord hd n) : ℕ :=
  (∑ j, (b.2.1.1.val j).natAbs) + ∑ j, (b.2.2.val j).natAbs

theorem PhysicalWord.toRaw_totalLength {d n : ℕ} {hd : 0 < d} (b : PhysicalWord hd n) :
    b.toRaw.totalLength = b.schedule.period :=
  (alternating_period b.first b.second _ _ _ _).symm

private theorem wordExcess_bound {k : ℕ} (u : Fin k → ℤ) :
    (∑ j, (u j).natAbs) ≤ (∑ j, ((u j).natAbs-1)) + k := by
  have h := sum_le_sum (s := (univ : Finset (Fin k)))
    (fun j _ => show (u j).natAbs ≤ (u j).natAbs-1+1 by omega)
  simpa [sum_add_distrib] using h

theorem RawBridgeWord.long_mass_le {d n M : ℕ} {hd : 0 < d} {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (b : RawBridgeWord hd n)
    (hM : M+2*(n+2) ≤ b.totalLength) :
    b.mass t ≤ (2:ℝ)^(2*(n+2)) * b.mass (t/2) * Real.exp (-(t/2)*M) := by
  let u : Fin (n+2) → ℤ := b.2.1.1.val
  let v : Fin (n+2) → ℤ := b.2.2.val
  let A := ∑ j, ((u j).natAbs-1)
  let B := ∑ j, ((v j).natAbs-1)
  have ha : (∑ j, (u j).natAbs) ≤ A+(n+2) := by simpa [A,Nat.add_assoc] using wordExcess_bound u
  have hb : (∑ j, (v j).natAbs) ≤ B+(n+2) := by simpa [B,Nat.add_assoc] using wordExcess_bound v
  change M+2*(n+2) ≤ (∑ j, (u j).natAbs) + ∑ j, (v j).natAbs at hM
  have hm : M ≤ A+B := by omega
  have ht' : 0 ≤ t/2 := by positivity
  have hh' : t/2 ≤ 1 := by linarith
  have he := mul_le_mul (wordMass_halfRate_le ht ht1 u) (wordMass_halfRate_le ht ht1 v)
    (wordMass_nonneg ht ht1 v)
    (mul_nonneg (mul_nonneg (by positivity) (wordMass_nonneg ht' hh' u)) (Real.exp_nonneg _))
  change b.mass t ≤ (2^(n+2) * wordMass (t/2) u * Real.exp (-(t/2)*(A:ℝ))) *
    (2^(n+2) * wordMass (t/2) v * Real.exp (-(t/2)*(B:ℝ))) at he
  have heq : (2^(n+2) * wordMass (t/2) u * Real.exp (-(t/2)*(A:ℝ))) *
      (2^(n+2) * wordMass (t/2) v * Real.exp (-(t/2)*(B:ℝ))) =
      (2:ℝ)^(2*(n+2)) * b.mass (t/2) * Real.exp (-(t/2)*((A+B:ℕ):ℝ)) := by
    rw [show -(t/2)*((A+B:ℕ):ℝ) = -(t/2)*(A:ℝ) + -(t/2)*(B:ℝ) by push_cast; ring,
      Real.exp_add,show 2*(n+2)=(n+2)+(n+2) by omega,pow_add]
    simp only [RawBridgeWord.mass,pow_add,u,v]
    ring
  rw [heq] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hm) (by linarith)))
    (mul_nonneg (by positivity) (mul_nonneg (wordMass_nonneg ht' hh' _) (wordMass_nonneg ht' hh' _))))

def longBridgeMass {d : ℕ} (hd : 0 < d) (n R : ℕ) (t : ℝ) : ℝ :=
  ∑' b : RawBridgeWord hd n, if R < b.totalLength then b.mass t else 0

theorem longBridgeMass_le {d : ℕ} (hd : 0 < d) {n R : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hR : 2*(n+2) ≤ R) :
    longBridgeMass hd n R t ≤ 2^(2*(n+2)) * Real.exp (-(t/2)*((R-2*(n+2):ℕ):ℝ)) *
      (((d : ℝ)-1)*(t/16)) := by
  let C := (2:ℝ)^(2*(n+2)) * Real.exp (-(t/2)*((R-2*(n+2):ℕ):ℝ))
  let f := fun b : RawBridgeWord hd n => if R < b.totalLength then b.mass t else 0
  let g := fun b : RawBridgeWord hd n => C * b.mass (t/2)
  have ht' : 0 < t/2 := by positivity
  have hth : t/2 ≤ 1 := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmass {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (b : RawBridgeWord hd n) : 0 ≤ b.mass q :=
    mul_nonneg (wordMass_nonneg hq hq' _) (wordMass_nonneg hq hq' _)
  have hg₀ (b : RawBridgeWord hd n) : 0 ≤ g b := mul_nonneg hC (hmass ht'.le hth b)
  have hsum := rawBridgeWord_mass_hasSum hd ht' hth n
  have hg : Summable g := hsum.summable.mul_left C
  have hdom (b : RawBridgeWord hd n) : f b ≤ g b := by
    dsimp only [f]
    split
    · rename_i h
      have he := b.long_mass_le ht.le ht1 (M := R-2*(n+2)) (by omega)
      simpa only [g,C,mul_right_comm] using he
    · exact hg₀ b
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun b => by dsimp only [f]; split; exact hmass ht.le ht1 b; exact le_rfl) hdom hg
  have he := hf.tsum_le_tsum hdom hg
  simp only [g,tsum_mul_left,hsum.tsum_eq] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hb₀ : 0 ≤ bridgeMass (t/2) n := signedSum_nonneg ht'.le hth _ _
  have hh := mul_le_mul (show bridgeMoment (t/2) n/2 ≤ 1/4 by linarith [bridgeMoment_le ht' hth n])
    (signedSum_le ht' hth (n+1) 0) hb₀ (by norm_num : 0 ≤ (1/4 : ℝ))
  change bridgeMoment (t/2) n/2 * bridgeMass (t/2) n ≤ _ at hh
  linarith

end

end LorentzMirror.Escape.Coefficient
