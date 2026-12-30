import LorentzMirror.Homogenization.PhysicalFluxTestedLimit

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

theorem rootedFluxLeading_expectation_eq (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (ε : ℝ) (k : Space d) (W : Finset (Site d))
    (ψ : Fin d → Space d → ℝ) (J : Fin d → State d → RootedSignedSample b d → ℝ)
    (Z : RootedSignedSample b d → ℂ) :
    let μ := rootedSignedLaw b d p rate
    let f := midpointFourierPayoff k ε
    (∀ i a, Integrable (fun z => Z z * (rootedLeadingAffineCoefficient (B := B) L M K h rank (J i) i a z : ℂ) *
      (rootedGroundedWalkGradient (B := B) L M K h rank f a z / (ε : ℂ))) μ) →
    star (∫ z, Z z * rootedFluxLeadingSum (B := B) L M K h rank W ε f ψ J z ∂μ) =
      ∑ i, physicalFluxLeadingExpectation (B := B) L M K h p rank rate ε k i W (J i) Z
        (fun x => (ψ i x : ℂ)) := by
  intro μ f hI
  let A (i : Fin d) (a : PhysicalDart d) (z : RootedSignedSample b d) :=
    Z z * (rootedLeadingAffineCoefficient (B := B) L M K h rank (J i) i a z : ℂ) *
      (rootedGroundedWalkGradient (B := B) L M K h rank f a z / (ε : ℂ))
  let c (i : Fin d) (a : PhysicalDart d) := (ψ i (ε • rootedDartPosition a) : ℂ)
  have hE (z : RootedSignedSample b d) :
      Z z * rootedFluxLeadingSum (B := B) L M K h rank W ε f ψ J z =
        (ε^d : ℝ) • ∑ i, ∑ a ∈ fluxDartWindow W, c i a * A i a z := by
    simp only [rootedFluxLeadingSum,Complex.real_smul,← mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    unfold A c
    ring
  simp_rw [hE]
  rw [integral_smul,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun a _ =>
      (hI i a).const_mul (c i a))]
  simp_rw [integral_finsetSum _ (fun a _ => (hI _ a).const_mul _),integral_const_mul]
  simp only [star_smul,star_trivial,star_sum,star_mul,Finset.smul_sum,
    physicalFluxLeadingExpectation,c,f]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  have hc : star (ψ i (ε • rootedDartPosition a) : ℂ) = (ψ i (ε • rootedDartPosition a) : ℂ) :=
    Complex.conj_ofReal _
  rw [hc,mul_comm]

theorem rootedHessianHead_expectation_eq (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (ε : ℝ) (k : Space d) (W : Finset (Site d))
    (ψ : Fin d → Space d → ℝ) (J : Fin d → State d → RootedSignedSample b d → ℝ)
    (Z : RootedSignedSample b d → ℂ) :
    let μ := rootedSignedLaw b d p rate
    let f := midpointFourierPayoff k ε
    let S := W ×ˢ (Finset.univ : Finset (Port d))
    let c (i l : Fin d) (a : PhysicalDart d) :=
      (fderiv ℝ (ψ i) (ε • rootedDartPosition a) (PiLp.single 2 l 1) : ℂ)
    let A (i l : Fin d) (a : PhysicalDart d) := rootedHeadProduct (B := B) L M K h rank f (J i) l a
    (∀ i l a, Integrable (fun z => Z z * A i l a z) μ) →
    (∫ z, Z z * rootedHessianHeadSum (B := B) L M K h rank W ε f ψ J z ∂μ) =
      ∑ i, ∑ l, (
        ((ε^d : ℝ) • ∫ z, Z z * ∑ a ∈ S, c i l (.inl a) * A i l (.inl a) z ∂μ) +
        ((ε^d : ℝ) • ∫ z, Z z * ∑ a ∈ S, c i l (.inr a) * A i l (.inr a) z ∂μ)) := by
  intro μ f S c A hI
  let F₁ (i l : Fin d) (z : RootedSignedSample b d) := Z z * ∑ a ∈ S, c i l (.inl a) * A i l (.inl a) z
  let F₂ (i l : Fin d) (z : RootedSignedSample b d) := Z z * ∑ a ∈ S, c i l (.inr a) * A i l (.inr a) z
  have hi (i l : Fin d) (s : State d → PhysicalDart d) :
      Integrable (fun z => Z z * ∑ a ∈ S, c i l (s a) * A i l (s a) z) μ := by
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => by
      simpa only [mul_left_comm] using (hI i l (s a)).const_mul (c i l (s a))
  have hi₁ (i l : Fin d) : Integrable (F₁ i l) μ := hi i l Sum.inl
  have hi₂ (i l : Fin d) : Integrable (F₂ i l) μ := hi i l Sum.inr
  have hE (z : RootedSignedSample b d) :
      Z z * rootedHessianHeadSum (B := B) L M K h rank W ε f ψ J z =
        (ε^d : ℝ) • ∑ i, ∑ l, (F₁ i l + F₂ i l) z := by
    simp only [rootedHessianHeadSum,fluxDartWindow,Finset.sum_disjSum,Complex.real_smul,
      ← mul_assoc,Finset.mul_sum,Pi.add_apply,F₁,F₂,S,c,A,mul_add,
      mul_comm (Z z) (↑(ε^d) : ℂ)]
  simp_rw [hE]
  rw [integral_smul,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ =>
    (hi₁ i l).add (hi₂ i l)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun l _ => (hi₁ i l).add (hi₂ i l)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  erw [integral_add (hi₁ i l) (hi₂ i l),smul_add]

end LorentzMirror.Homogenization
