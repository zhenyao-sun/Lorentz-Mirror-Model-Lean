import LorentzMirror.Homogenization.AnchoredCocycleOscillation
import Mathlib.Analysis.Complex.Basic

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Real coordinate slopes on the physical basis. -/
abbrev PhysicalSlope (d : ℕ) := Fin d → ℝ

def physicalSlopeUnit (i : Fin d) : PhysicalSlope d := Pi.single i 1

/-- The scalar Fourier symbol of a real limiting flux map. -/
def physicalFluxSymbol (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d) (k : PhysicalSlope d) : ℝ :=
  ∑ i, k i * Q k i

/-- The common flux map on slopes obtained from uniqueness and
realization of every real slope on the same signed law. -/
noncomputable def commonSlopeFlux {H : Type*} [AddCommGroup H] [Module ℝ H]
    (slope flux : H →ₗ[ℝ] PhysicalSlope d) (hs : Function.Bijective slope) :
    PhysicalSlope d →ₗ[ℝ] PhysicalSlope d :=
  flux.comp (LinearEquiv.ofBijective slope hs).symm.toLinearMap

theorem commonSlopeFlux_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (slope flux : H →ₗ[ℝ] PhysicalSlope d) (hs : Function.Bijective slope) (w : H) :
    commonSlopeFlux slope flux hs (slope w) = flux w := by
  simp [commonSlopeFlux]

/-- At a fixed wave vector a nonzero complex amplitude and the two
real parts of its harmonic gradient already realize the real slope k.
The parameter z includes the common spatial phase. -/
theorem physicalSlope_realized_of_wave {H : Type*} [AddCommGroup H] [Module ℝ H]
    (slope : H →ₗ[ℝ] PhysicalSlope d) (k : PhysicalSlope d) (z : ℂ) (hz : z ≠ 0)
    (u v : H) (hu : slope u = z.re • k) (hv : slope v = z.im • k) :
    k ∈ Set.range slope := by
  by_cases hr : z.re = 0
  · have hi : z.im ≠ 0 := by
      intro hi
      apply hz
      apply Complex.ext <;> simp [hr,hi]
    refine ⟨z.im⁻¹ • v,?_⟩
    simp [hv,smul_smul,hi]
  · refine ⟨z.re⁻¹ • u,?_⟩
    simp [hu,smul_smul,hr]

private theorem physicalFluxSymbol_unit (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d) (i : Fin d) :
    physicalFluxSymbol Q (physicalSlopeUnit i) = Q (physicalSlopeUnit i) i := by
  unfold physicalFluxSymbol
  rw [Finset.sum_eq_single i]
  · simp [physicalSlopeUnit]
  · intro j _ hji
    simp [physicalSlopeUnit,Pi.single_eq_of_ne hji]
  · simp

private theorem physicalFluxSymbol_add (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d)
    (u v : PhysicalSlope d) :
    physicalFluxSymbol Q (u+v) = physicalFluxSymbol Q u + physicalFluxSymbol Q v +
      ∑ i, (u i * Q v i + v i * Q u i) := by
  unfold physicalFluxSymbol
  rw [map_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  ring

private theorem physicalFluxSymbol_neg (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d)
    (u : PhysicalSlope d) : physicalFluxSymbol Q (-u) = physicalFluxSymbol Q u := by
  simp [physicalFluxSymbol,Pi.neg_apply]

private theorem physicalSlopeUnit_pair (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d)
    (i j : Fin d) :
    (∑ l, physicalSlopeUnit i l * Q (physicalSlopeUnit j) l) = Q (physicalSlopeUnit j) i := by
  rw [Finset.sum_eq_single i]
  · simp [physicalSlopeUnit]
  · intro l _ h
    simp [physicalSlopeUnit,Pi.single_eq_of_ne h]
  · simp

/-- The two comparisons needed from signed permutations: all coordinate
wave vectors agree, and opposite signs on one coordinate of a two-mode
wave agree. They force the symmetric part of the flux map to be scalar. -/
theorem physicalFluxSymbol_eq_scalar (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d) (i₀ : Fin d)
    (hdiag : ∀ i, physicalFluxSymbol Q (physicalSlopeUnit i) =
      physicalFluxSymbol Q (physicalSlopeUnit i₀))
    (hflip : ∀ i j : Fin d, i ≠ j →
      physicalFluxSymbol Q (physicalSlopeUnit i + physicalSlopeUnit j) =
        physicalFluxSymbol Q (physicalSlopeUnit i - physicalSlopeUnit j)) :
    ∀ k, physicalFluxSymbol Q k = physicalFluxSymbol Q (physicalSlopeUnit i₀) * ∑ i, (k i)^2 := by
  let D := physicalFluxSymbol Q (physicalSlopeUnit i₀)
  have hD i : Q (physicalSlopeUnit i) i = D := (physicalFluxSymbol_unit Q i).symm.trans (hdiag i)
  have hoff i j (h : i ≠ j) : Q (physicalSlopeUnit i) j + Q (physicalSlopeUnit j) i = 0 := by
    have he := hflip i j h
    rw [sub_eq_add_neg,physicalFluxSymbol_add,physicalFluxSymbol_add,physicalFluxSymbol_neg] at he
    simp only [map_neg,Pi.neg_apply,mul_neg,neg_mul,← neg_add,Finset.sum_neg_distrib] at he
    rw [Finset.sum_add_distrib,physicalSlopeUnit_pair,physicalSlopeUnit_pair] at he
    linarith
  intro k
  have hk : (∑ i, k i • physicalSlopeUnit i) = k := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [physicalSlopeUnit]
    · intro i _ hij
      simp [physicalSlopeUnit,Pi.single_eq_of_ne hij.symm]
    · simp
  have hx (i : Fin d) : Q k i = ∑ j, k j * Q (physicalSlopeUnit j) i := by
    conv_lhs => rw [← hk]
    simp [map_sum,Finset.sum_apply,Pi.smul_apply]
  have hswap :
      (∑ i : Fin d, ∑ j : Fin d, k i*k j*Q (physicalSlopeUnit j) i) =
        ∑ i : Fin d, ∑ j : Fin d, k i*k j*Q (physicalSlopeUnit i) j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdouble : 2 * physicalFluxSymbol Q k = ∑ i : Fin d, ∑ j : Fin d,
      k i*k j*(Q (physicalSlopeUnit j) i + Q (physicalSlopeUnit i) j) := by
    rw [two_mul,physicalFluxSymbol]
    simp_rw [hx,Finset.mul_sum,← mul_assoc]
    conv_lhs => arg 2; rw [hswap]
    simp_rw [mul_add,Finset.sum_add_distrib]
  calc
    physicalFluxSymbol Q k = (2 * physicalFluxSymbol Q k) / 2 := by ring
    _ = (∑ i : Fin d, (k i)^2 * (2*D)) / 2 := by
      rw [hdouble]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [hD]
        ring
      · intro j _ h
        rw [add_comm,hoff i j h.symm,mul_zero]
      · simp
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Positivity and exact value of the common coefficient from the
limiting bounded response, once the physical flux and mass identities
supply the scalar symbol equation for each nonzero k. -/
theorem physicalScalarAmplitude (i₀ : Fin d) (m D : ℝ) (hm : 0 < m)
    (c : PhysicalSlope d → ℂ) (hbound : ∀ k ≠ 0, ‖c k‖ ≤ 1)
    (heq : ∀ k ≠ 0, ((m + D*∑ i, (k i)^2 : ℝ) : ℂ)*c k = m) :
    0 ≤ D ∧ ∀ k ≠ 0, c k = (m : ℂ) / (m + D*∑ i, (k i)^2 : ℝ) := by
  have hcoef (k : PhysicalSlope d) (hk : k ≠ 0) : m ≤ |m + D*∑ i, (k i)^2| := by
    have h := congrArg norm (heq k hk)
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hm.le] at h
    exact h.symm.trans_le ((mul_le_mul_of_nonneg_left (hbound k hk) (norm_nonneg _)).trans_eq (mul_one _))
  have hD : 0 ≤ D := by
    by_contra hn
    have hneg : D < 0 := lt_of_not_ge hn
    let a := Real.sqrt (m / (-2*D))
    have ha : 0 < a := Real.sqrt_pos.2 (div_pos hm (by linarith))
    let k := a • physicalSlopeUnit i₀
    have hk : k ≠ 0 := by
      intro h
      have ht := congrFun h i₀
      have hz : a = 0 := by simpa [k,physicalSlopeUnit] using ht
      exact ha.ne' hz
    have hsum : (∑ i, (k i)^2) = a^2 := by
      rw [Finset.sum_eq_single i₀]
      · simp [k,physicalSlopeUnit]
      · intro i _ hi
        simp [k,physicalSlopeUnit,Pi.single_eq_of_ne hi]
      · simp
    have hval : m+D*a^2 = m/2 := by
      have hd : 0 < -2*D := by linarith
      rw [Real.sq_sqrt (div_nonneg hm.le hd.le)]
      field_simp [hd.ne', hneg.ne]
      <;> ring
    have h := hcoef k hk
    rw [hsum,hval,abs_of_pos (by positivity)] at h
    linarith
  refine ⟨hD,fun k hk => (eq_div_iff ?_).mpr (by rw [mul_comm]; exact heq k hk)⟩
  exact_mod_cast (show 0 < m + D*∑ i, (k i)^2 by positivity).ne'


/-- After cancelling the common spatial phase and the Fourier factor
i, the tested wave identities give a nonzero response for every
nonzero wave vector, hence one realized flux map for all slopes. -/
theorem commonSlopeFlux_of_testedWaves {H : Type*} [AddCommGroup H] [Module ℝ H]
    (slope flux : H →ₗ[ℝ] PhysicalSlope d) (hinj : Function.Injective slope)
    (m : ℝ) (hm : 0 < m)
    (h : ∀ k ≠ 0, ∃ c : ℂ, ∃ u v : H,
      slope u = c.re • k ∧ slope v = c.im • k ∧
      (m : ℂ)*c + ∑ i, (k i : ℂ)*((flux u i : ℂ) + Complex.I*(flux v i : ℂ)) = m) :
    ∃ Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d,
      (∀ w, Q (slope w) = flux w) ∧
      ∀ k ≠ 0, ∀ (c : ℂ) (u v : H), slope u = c.re • k → slope v = c.im • k →
        (m : ℂ)*c + (∑ i, (k i : ℂ)*((flux u i : ℂ) + Complex.I*(flux v i : ℂ))) = m →
        c ≠ 0 ∧ (m + physicalFluxSymbol Q k : ℝ) ≠ 0 ∧
          c = (m : ℂ)/(m + physicalFluxSymbol Q k : ℝ) := by
  have hnonzero (k : PhysicalSlope d) (c : ℂ) (u v : H)
      (hu : slope u = c.re • k) (hv : slope v = c.im • k)
      (he : (m : ℂ)*c + (∑ i, (k i : ℂ)*((flux u i : ℂ) + Complex.I*(flux v i : ℂ))) = m) :
      c ≠ 0 := by
    intro hc
    have hu₀ : u = 0 := hinj (by simp [hu,hc])
    have hv₀ : v = 0 := hinj (by simp [hv,hc])
    have hzero : (m : ℂ) = 0 := by simpa [hu₀,hv₀,hc] using he.symm
    exact hm.ne' (by exact_mod_cast hzero)
  have hsurj : Function.Surjective slope := by
    intro k
    by_cases hk : k = 0
    · exact ⟨0,by simp [hk]⟩
    obtain ⟨c,u,v,hu,hv,he⟩ := h k hk
    exact physicalSlope_realized_of_wave slope k c (hnonzero k c u v hu hv he) u v hu hv
  let Q := commonSlopeFlux slope flux ⟨hinj,hsurj⟩
  have hQ : ∀ w, Q (slope w) = flux w := commonSlopeFlux_eq slope flux ⟨hinj,hsurj⟩
  refine ⟨Q,hQ,fun k hk c u v hu hv he => ⟨hnonzero k c u v hu hv he,?_⟩⟩
  rw [← hQ u,← hQ v,hu,hv,map_smul,map_smul] at he
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul] at he
  have hx : (∑ i : Fin d, (k i : ℂ)*((c.re : ℂ)*(Q k i : ℂ) +
      Complex.I*((c.im : ℂ)*(Q k i : ℂ)))) = (physicalFluxSymbol Q k : ℂ)*c := by
    rw [physicalFluxSymbol,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    conv_rhs => arg 2; rw [← Complex.re_add_im c]
    ring
  have he' : (m + physicalFluxSymbol Q k : ℝ) * (c : ℂ) = m := by
    rw [hx] at he
    push_cast
    rw [add_mul]
    exact he
  have hn : (m + physicalFluxSymbol Q k : ℝ) ≠ 0 := by
    intro hz
    have hz' : (m + physicalFluxSymbol Q k : ℝ) * (c : ℂ) = 0 := by
      rw [hz,Complex.ofReal_zero,zero_mul]
    exact hm.ne' (by exact_mod_cast he'.symm.trans hz')
  exact ⟨hn,(eq_div_iff (by exact_mod_cast hn)).mpr (by rw [mul_comm]; exact he')⟩

end LorentzMirror.Homogenization
