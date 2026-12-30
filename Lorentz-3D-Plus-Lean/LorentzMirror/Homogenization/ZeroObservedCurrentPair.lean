import LorentzMirror.Homogenization.StationaryZeroCurrent
import LorentzMirror.Homogenization.ZeroObservedBalance
import LorentzMirror.Homogenization.FiniteIncidenceError

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

variable {b d B : ℕ} [NeZero b] [NeZero B]

local instance : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

/-- Both endpoint evaluations of the same polynomial current carry
opposite incidence signs. -/
theorem observedZeroPolynomial_reciprocal (L M K slope : ℝ) (a t : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (z : RootedZeroSignedSample b d)
    (ha : a.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2)
      (zeroSampleCore (B := B) L M K slope z.1) a.1)
    (ht : t.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2)
      (zeroSampleCore (B := B) L M K slope z.1) t.1)
    (he : observedZeroEndpoint (B := B) L M K slope a z = some (.inl t))
    (he' : observedZeroEndpoint (B := B) L M K slope t z = some (.inl a)) :
    observedZeroPolynomial (B := B) L M K slope a i N coeff z =
      -observedZeroPolynomial (B := B) L M K slope t i N coeff z := by
  simp only [observedZeroEndpoint] at he he'
  simp only [observedZeroPolynomial,rootedZeroReadWindow,zeroNamedWindow,Bool.false_eq_true,ite_false,
    zeroPolynomialCurrent,ha,ht,ite_true,he,he',
    Option.map_some,Option.getD_some,rootedGroundedPotential,Sum.elim_inl]
  exact (neg_sub _ _).symm

/-- The actual stationary current is a single oriented value on each
retained physical route, expressed at the two reciprocal incidence
labels by opposite signs. -/
theorem ae_zeroObservedCurrent_reciprocal (L M K slope : ℝ)
    (p : ℝ) (rank : State d → ℕ) (a t : State d) (i : Fin d)
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (J : State d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hJ : ∀ a, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
      observedZeroPolynomial (B := B) L M K slope a i (order j) (coeff j)) - (J a : _ → ℝ))
        2 (zeroObservedLaw b d p rank)) atTop (𝓝 0)) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank,
      let ω : Environment d := fun y => (z.1.2 y).2
      let core := zeroSampleCore (B := B) L M K slope z.1
      (a.2 ∈ zeroCurrentPorts ω core a.1 ∧ t.2 ∈ zeroCurrentPorts ω core t.1 ∧
        observedZeroEndpoint (B := B) L M K slope a z = some (.inl t) ∧
        observedZeroEndpoint (B := B) L M K slope t z = some (.inl a)) →
        J a z = -J t z := by
  let ν := zeroObservedLaw b d p rank
  let Ω := RootedZeroSignedSample b d
  let E : Set Ω := {z |
    let ω : Environment d := fun y => (z.1.2 y).2
    let core := zeroSampleCore (B := B) L M K slope z.1
    a.2 ∈ zeroCurrentPorts ω core a.1 ∧ t.2 ∈ zeroCurrentPorts ω core t.1 ∧
      observedZeroEndpoint (B := B) L M K slope a z = some (.inl t) ∧
      observedZeroEndpoint (B := B) L M K slope t z = some (.inl a)}
  have hE : MeasurableSet E :=
    (measurableSet_zeroStarMem (B := B) (b := b) L M K slope a).inter
      ((measurableSet_zeroStarMem (B := B) (b := b) L M K slope t).inter
      ((measurableSet_eq_fun (measurable_observedZeroEndpoint (B := B) L M K slope a) measurable_const).inter
      (measurableSet_eq_fun (measurable_observedZeroEndpoint (B := B) L M K slope t) measurable_const)))
  change ∀ᵐ z ∂ν, z ∈ E → _
  rw [← ae_restrict_iff' hE]
  let F j q := clipIncidenceCurrent (clip j) ∘
    observedZeroPolynomial (B := B) (b := b) L M K slope q i (order j) (coeff j)
  have hF (j : ℕ) : ∀ᵐ z ∂ν.restrict E, F j a z + F j t z = 0 := by
    filter_upwards [ae_restrict_mem hE] with z hz
    obtain ⟨ha,ht,he,he'⟩ := hz
    simp only [F,Function.comp_apply,observedZeroPolynomial_reciprocal L M K slope a t i
      (order j) (coeff j) z ha ht he he',clipIncidenceCurrent_neg (hclip j),neg_add_cancel]
  have hle j : eLpNorm ((J a : Ω → ℝ) + (J t : Ω → ℝ)) 2 (ν.restrict E) ≤
      eLpNorm (F j a - (J a : Ω → ℝ)) 2 ν + eLpNorm (F j t - (J t : Ω → ℝ)) 2 ν := by
    have heq : (J a : Ω → ℝ) + (J t : Ω → ℝ) =ᵐ[ν.restrict E]
        -((F j a - (J a : Ω → ℝ)) + (F j t - (J t : Ω → ℝ))) := by
      filter_upwards [hF j] with z hz
      simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
      linarith
    rw [eLpNorm_congr_ae heq,eLpNorm_neg]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add
      (eLpNorm_mono_measure _ Measure.restrict_le_self) (eLpNorm_mono_measure _ Measure.restrict_le_self))
  have hlim : Tendsto (fun j =>
      eLpNorm (F j a - (J a : Ω → ℝ)) 2 ν + eLpNorm (F j t - (J t : Ω → ℝ)) 2 ν) atTop (𝓝 0) := by
    simpa only [add_zero] using (hJ a).add (hJ t)
  have hz : eLpNorm ((J a : Ω → ℝ) + (J t : Ω → ℝ)) 2 (ν.restrict E) = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hle)) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).mp hz] with z hz
  exact eq_neg_of_add_eq_zero_left hz

end LorentzMirror.Homogenization
