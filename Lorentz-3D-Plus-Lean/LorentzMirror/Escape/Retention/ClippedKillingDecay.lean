import LorentzMirror.Escape.Retention.FreshKillingDecay
import LorentzMirror.Escape.Retention.ClippedArmCoercivity

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {d : ℕ} {width : Fin d → ℕ} (box : ExteriorLinks (ClippedGrid width) d)

/-- Fixed-exterior exponential survival in an actual clipped rectangle.
The cost uses only the longest side and the ratio of the full volume
to the volume of the rows with killing arms. -/
theorem clippedFresh_block_decay (W : ℕ) (hwidth : ∀ i, 0 < width i)
    (hW : ∀ i, width i ≤ W) (hd : 2 ≤ d) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hb : 1 ≤ (W : ℝ)*p) (hstep : box.ClippedInteriorSteps)
    (i : Fin d) (z : Fin (width i)) (rows : Finset (ClippedGrid width)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = z)
    (hkill : ∀ x ∈ rows, ∀ j : Fin (width i), j.val+1 = width i →
      box.move (Function.update x i j,(i,true)) = none)
    (m k : ℕ) (f : ClippedGrid width × Port d → ℝ) :
    let θ := (Fintype.card (ClippedGrid width) : ℝ) / ((armedClippedSites i rows).card : ℝ)
    let C := 2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ
    440*C*(W : ℝ)^2*p ≤ ((m+1 : ℕ) : ℝ) →
    countNorm ((box.forwardApply p)^[2*m*k] f) ≤ (1/2 : ℝ)^k * countNorm f := by
  intro θ C hm
  let R := 220*C*(W : ℝ)^2*p
  have hθ : 0 ≤ θ := by positivity
  have hC : 0 ≤ C := by positivity
  have hR' : 0 ≤ 110*C*(W : ℝ)^2*p := by have hp0 := hp.1; positivity
  have hR : 0 ≤ R := by dsimp [R]; have hp0 := hp.1; positivity
  refine box.fresh_block_decay_of_potential hp R hR ?_ m k (by linarith only [hm]) f
  intro N f
  have H := box.freshPotential_norm_le_of_resolvent p hp _ hR'
    (fun g => box.clipped_arm_resolvent W hwidth hW hd p hp hb hstep i z rows hne hrows hkill g) f N
  exact H.trans_eq (by unfold countNorm R; ring)

end LorentzMirror.Retention.ExteriorLinks

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {d : ℕ} {width : Fin d → ℕ} (box : ExteriorLinks (ClippedGrid width) d)

/-- The volume ratio is the transverse face size divided by the
number of armed rows. In a clipped triple box this is at most
`3^(d-1)*m/κ` when there are `κ*B^(d-1)/m` armed rows. -/
theorem clippedArmRatio_le (B : ℕ) (hwidth : ∀ i, 0 < width i)
    (hclip : ∀ i, width i ≤ 3*B) (i : Fin d) (z : Fin (width i))
    (rows : Finset (ClippedGrid width)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = z) (κ m : ℝ) (hκ : 0 < κ) (hm : 0 < m)
    (hB : 0 < B) (harms : κ*(B : ℝ)^(d-1)/m ≤ rows.card) :
    (Fintype.card (ClippedGrid width) : ℝ) / ((armedClippedSites i rows).card : ℝ) ≤
      (3 : ℝ)^(d-1)*m/κ := by
  let S := (Finset.univ : Finset (Fin d)).erase i
  have hV : Fintype.card (ClippedGrid width) = (∏ j ∈ S, width j) * width i := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have hS : S.card = d-1 := by simp [S]
  have hvol : ∏ j ∈ S, width j ≤ (3*B)^(d-1) := by
    calc
      _ ≤ ∏ _ ∈ S, (3*B) := Finset.prod_le_prod' (fun j _ => hclip j)
      _ = _ := by rw [Finset.prod_const,hS]
  have hrow : (0 : ℝ) < rows.card := by exact_mod_cast hne.card_pos
  have hw : (width i : ℝ) ≠ 0 := by exact_mod_cast (hwidth i).ne'
  rw [hV,armedClippedSites_card i z rows hrows,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ hw]
  have hbound : (∏ j ∈ S, width j : ℕ) / (rows.card : ℝ) ≤
      (3*B : ℝ)^(d-1)/(rows.card : ℝ) := by
    apply div_le_div_of_nonneg_right _ hrow.le
    exact_mod_cast hvol
  refine hbound.trans ?_
  rw [mul_pow]
  have hp : (0 : ℝ) < (B : ℝ)^(d-1) := by
    have : (0 : ℝ) < B := by exact_mod_cast hB
    positivity
  have hz := (div_le_iff₀ hm).mp harms
  apply (div_le_div_iff₀ hrow hκ).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hz (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (d-1))]

/-- Survival mass after any number of complete half-life blocks, for a
possibly unnormalized starting distribution. -/
theorem clippedFresh_survival_mass (W : ℕ) (hwidth : ∀ i, 0 < width i)
    (hW : ∀ i, width i ≤ W) (hd : 2 ≤ d) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hb : 1 ≤ (W : ℝ)*p) (hstep : box.ClippedInteriorSteps)
    (i : Fin d) (z : Fin (width i)) (rows : Finset (ClippedGrid width)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = z)
    (hkill : ∀ x ∈ rows, ∀ j : Fin (width i), j.val+1 = width i →
      box.move (Function.update x i j,(i,true)) = none)
    (m k : ℕ) (mass : ClippedGrid width × Port d → ℝ) :
    let θ := (Fintype.card (ClippedGrid width) : ℝ) / ((armedClippedSites i rows).card : ℝ)
    let C := 2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ
    440*C*(W : ℝ)^2*p ≤ ((m+1 : ℕ) : ℝ) →
    (∑ x, mass x * (box.forwardApply p)^[2*m*k] (fun _ => 1) x) ≤
      countNorm mass * ((1/2 : ℝ)^k * Real.sqrt (Fintype.card (ClippedGrid width × Port d) : ℝ)) := by
  intro θ C hm
  have h := box.clippedFresh_block_decay W hwidth hW hd p hp hb hstep i z rows hne hrows hkill m k
    (fun _ => 1) hm
  have he : countNorm (fun _ : ClippedGrid width × Port d => (1 : ℝ)) =
      Real.sqrt (Fintype.card (ClippedGrid width × Port d) : ℝ) := by
    simp [countNorm]
  rw [he] at h
  exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ mass
    ((box.forwardApply p)^[2*m*k] (fun _ => 1))).trans
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

end LorentzMirror.Retention.ExteriorLinks
