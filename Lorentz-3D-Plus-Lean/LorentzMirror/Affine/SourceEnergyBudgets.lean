import LorentzMirror.Affine.OrderedSourceTrial
import LorentzMirror.Affine.IdealRootEnergy

open MeasureTheory Filter Set
open scoped Classical Topology BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

def sourceReplayBudget (d K : ℕ) (p : ℝ) : ℝ :=
  let D : ℝ := d
  ((((D+1)*(1+2*D)^2+(1+2*D)+1) + (2*D+1)^(K+1)*(2*D+2)) +
    ((2*D-1)^3*(2*D+1)*(2*D+2))*((2*D-1)^2*(2*D+1))^K) * p^(1/20 : ℝ)

def sourceFourthBudget (d B b : ℕ) (p : ℝ) : ℝ :=
  let D : ℝ := d
  let A : ℝ := 4 + (2*3^d : ℕ)*2
  let C := 2*b*B
  let short := (p*(((C*b : ℕ) : ℝ)+2))^4
  let long := (2*p)^4 * (4*D*(((C*b : ℕ) : ℝ)^4*(2*A*(b : ℝ)^4*(p^2)^2)))
  (short*(2*D*p)+long)/p

def sourceTrialError (d B b K : ℕ) (p : ℝ) : ℝ :=
  let D : ℝ := d
  let I₄ := (Fintype.card (Port d) : ℝ)^2*(3 : ℝ)^4*((K : ℝ)^4+1)*5^5
  √(sourceReplayBudget d K p) * √(2*(D*(8+128*(K : ℝ)^4)*sourceFourthBudget d B b p+I₄))

def sourceResidualError (d B b K : ℕ) (p : ℝ) : ℝ :=
  let D : ℝ := d
  let ρ : ℝ := 1/(2*D-1)
  let Iᵣ := D^2*((2+1/(1-D*ρ^2))/D^K)
  let Mᵣ := 8*D^3*(((K : ℝ)+1)^4+(K : ℝ)^4)
  Iᵣ + √(sourceReplayBudget d K p)*√(Mᵣ*sourceFourthBudget d B b p)

def sourceIdealBias (d K : ℕ) (p : ℝ) : ℝ :=
  let D : ℝ := d
  let ρ : ℝ := 1/(2*D-1)
  let q := (√D)⁻¹
  let C := 2+1/(1-D*ρ^2)
  (1/(D-1)+2*D*(C/(1-q)))*q^K+p

theorem sourceResidualError_nonneg (d B b K : ℕ) (hd : 3 ≤ d) (p : ℝ) :
    0 ≤ sourceResidualError d B b K p := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h : (d : ℝ)*(1/(2*(d : ℝ)-1))^2 < 1 := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_lt_iff₀ (sq_pos_of_pos (by linarith)),one_mul]
    nlinarith only [hd',sq_nonneg ((d : ℝ)-2)]
  unfold sourceResidualError
  dsimp only
  have h' := sub_pos.mpr h
  positivity

/-- The simultaneous replay estimate grows by at most the cubic
branching factor to the depth. -/
theorem sourceReplayBudget_le (d K : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp : 0 ≤ p) :
    let D : ℝ := d
    let A := (D+1)*(1+2*D)^2+(1+2*D)+1
    let B := (2*D+1)*(2*D+2)
    let C := (2*D-1)^3*(2*D+1)*(2*D+2)
    sourceReplayBudget d K p ≤ (A+B+C)*((2*D+1)^3)^K*p^(1/20 : ℝ) := by
  intro D A B C
  have hD : 1 ≤ D := by
    change (1 : ℝ) ≤ (d : ℝ)
    exact_mod_cast hd
  let G := (2*D+1)^3
  have hG : 1 ≤ G := by apply one_le_pow₀; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    have h : 0 ≤ 2*D-1 := by linarith
    positivity
  have hbase : (2*D-1)^2*(2*D+1) ≤ G := by
    calc
      _ ≤ (2*D+1)^2*(2*D+1) := by
        gcongr
        · linarith
        · linarith
      _ = _ := by dsimp [G]; ring
  have hpow : (2*D+1)^K ≤ G^K := by
    apply pow_le_pow_left₀ (by positivity) _ _
    dsimp [G]
    simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ 2*D+1 by linarith) (show 1 ≤ 3 by decide))
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have ht₁ := mul_le_mul_of_nonneg_left (one_le_pow₀ hG (n := K)) hA0
  have ht₂ := mul_le_mul_of_nonneg_left hpow hB
  have ht₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase K) hC
  unfold sourceReplayBudget
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp _)
  dsimp only [A,B,C,D,G] at ht₁ ht₂ ht₃ ⊢
  rw [pow_succ (2*(d : ℝ)+1) K]
  nlinarith only [ht₁,ht₂,ht₃]

/-- The reference fourth-moment budget is polynomial in the kinetic
length (pB), uniformly over small positive density. -/
theorem sourceFourthBudget_le (d B b : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    let m := p*(B : ℝ)
    let a : ℝ := 4 + (2*3^d : ℕ)*2
    let f := 2*(b : ℝ)^2
    sourceFourthBudget d B b p ≤
      (2*(d : ℝ)*(f+2)^4 + 128*(d : ℝ)*a*(b : ℝ)^4*f^4)*(m+1)^4 := by
  intro m a f
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hs : f*m+2*p ≤ (f+2)*(m+1) := by nlinarith only [hp1,hm,hf]
  have hl : f*m ≤ f*(m+1) := by nlinarith only [hf]
  have hp3 : p^3 ≤ 1 := by simpa using pow_le_pow_left₀ hp.le hp1 3
  have hEq : sourceFourthBudget d B b p =
      2*(d : ℝ)*(f*m+2*p)^4 + (128*(d : ℝ)*a*(b : ℝ)^4)*((f*m)^4*p^3) := by
    dsimp [sourceFourthBudget,m,a,f]
    push_cast
    field_simp [hp.ne']
    ring
  rw [hEq]
  calc
    _ ≤ 2*(d : ℝ)*((f+2)*(m+1))^4 +
        (128*(d : ℝ)*a*(b : ℝ)^4)*((f*(m+1))^4*1) := by
      gcongr
    _ = _ := by ring


end
end LorentzMirror.Affine.Raw
