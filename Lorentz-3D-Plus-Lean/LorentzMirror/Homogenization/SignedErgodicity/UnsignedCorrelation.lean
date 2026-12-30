import LorentzMirror.Homogenization.SignedErgodicity.SeparatedCylinders

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open Moments Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The unsigned marginal of the exact common zero-cut law. -/
noncomputable def unsignedZeroLaw (b d : ℕ) (p : ℝ) : Measure (RootedZeroCutSample b d) :=
  (gridDigitLaw b d).prod (markedEnvironmentLaw d p)

instance unsignedZeroLaw_isProbability (p : ℝ) :
    IsProbabilityMeasure (unsignedZeroLaw b d p) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  unfold unsignedZeroLaw
  infer_instance

private theorem gridAtom_real (n : ℕ) (c : AmbientCell d (b^n)) :
    (gridDigitLaw b d).real {z | digitAmbientRoot (fun j k => z (j,k)) n = c} =
      (Fintype.card (AmbientCell d (b^n)) : ℝ)⁻¹ := by
  change ((gridDigitLaw b d) ((fun z : GridDigits b d => digitAmbientRoot (fun j k => z (j,k)) n) ⁻¹' {c})).toReal = _
  rw [← Measure.map_apply (measurable_digitAmbientRoot n) (measurableSet_singleton c),
    digitAmbientRoot_map,uniformOn_univ,Measure.count_singleton]
  simp

/-- Exact separated-cylinder correlations for the physical marked law.
The translation through a fixed residue permutes the digit sections;
all fields read in the translated second window are disjoint from the
first window. -/
theorem unsignedCylinder_shift_correlation (p : ℝ) (n : ℕ) (S : Finset (Site d))
    (U : Set (AmbientCell d (b^n) × (S → Bool × Matching d))) (q : Site d)
    (hsep : Disjoint S (shiftedReadSites (B := B) q S)) :
    let μ := unsignedZeroLaw b d p
    let A := unsignedRead n S ⁻¹' U
    let mass (c : AmbientCell d (b^n)) :=
      (markedEnvironmentLaw d p).real ((fun ω : Site d → Bool × Matching d => S.restrict ω) ⁻¹' ((fun w : ↥S → Bool × Matching d => (c,w)) ⁻¹' U))
    μ.real (A ∩ translateZeroGeometry (B := B) q ⁻¹' A) =
      (Fintype.card (AmbientCell d (b^n)) : ℝ)⁻¹ *
        ∑ c : AmbientCell d (b^n), mass c * mass (translateAmbientResidue q n c) := by
  intro μ A mass
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let G (c : AmbientCell d (b^n)) := {z : GridDigits b d | digitAmbientRoot (fun j k => z (j,k)) n = c}
  let C (c : AmbientCell d (b^n)) := (fun ω : Site d → Bool × Matching d => S.restrict ω) ⁻¹' ((fun w : ↥S → Bool × Matching d => (c,w)) ⁻¹' U)
  let C' (c : AmbientCell d (b^n)) :=
    (fun ω => S.restrict (shiftMarkedSites (B := B) q ω)) ⁻¹' ((fun w : ↥S → Bool × Matching d => (c,w)) ⁻¹' U)
  let f := translateAmbientResidue (b := b) q n
  let F (c : AmbientCell d (b^n)) := G c ×ˢ (C c ∩ C' (f c))
  have hmG (c : AmbientCell d (b^n)) : MeasurableSet (G c) :=
    measurable_digitAmbientRoot n (measurableSet_singleton _)
  have hmU (c : AmbientCell d (b^n)) : MeasurableSet (((fun w : ↥S → Bool × Matching d => (c,w)) ⁻¹' U)) :=
    ((((fun w : ↥S → Bool × Matching d => (c,w)) ⁻¹' U)).to_countable).measurableSet
  have hmC (c : AmbientCell d (b^n)) : MeasurableSet (C c) := S.measurable_restrict (hmU c)
  have hp : MeasurePreserving (shiftMarkedSites (B := B) q)
      (markedEnvironmentLaw d p) (markedEnvironmentLaw d p) :=
    translateMarkedEnvironment_preserves p (cellOffset B q)
  have hmC' (c : AmbientCell d (b^n)) : MeasurableSet (C' c) := hp.measurable (hmC c)
  have he : A ∩ translateZeroGeometry (B := B) q ⁻¹' A = ⋃ c, F c := by
    ext z
    simp only [mem_iUnion]
    have hr : unsignedResidue n (translateZeroGeometry (B := B) q z) = f (unsignedResidue n z) :=
      ambientRoot_translate_eq q z.1 n
    constructor
    · intro hz
      refine ⟨unsignedResidue n z,rfl,hz.1,?_⟩
      have h := hz.2
      change (unsignedResidue n (translateZeroGeometry (B := B) q z),
        S.restrict (shiftMarkedSites (B := B) q z.2)) ∈ U at h
      rw [hr] at h
      exact h
    · rintro ⟨c,hc,h₁,h₂⟩
      change unsignedResidue n z = c at hc
      constructor
      · change (unsignedResidue n z,S.restrict z.2) ∈ U
        rw [hc]
        exact h₁
      · change (unsignedResidue n (translateZeroGeometry (B := B) q z),
          S.restrict (shiftMarkedSites (B := B) q z.2)) ∈ U
        rw [hr,hc]
        exact h₂
  have hdis : Pairwise (Disjoint on F) := by
    intro c e hce
    refine Set.disjoint_left.mpr (fun z hz hw => ?_)
    exact hce (hz.1.symm.trans hw.1)
  rw [he,measureReal_iUnion_fintype hdis (fun c => (hmG c).prod ((hmC c).inter (hmC' (f c))))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hi := (markedRead_indep_shifted p S S q hsep).measure_inter_preimage_eq_mul _ _ (hmU c) (hmU (f c))
  change markedEnvironmentLaw d p (C c ∩ C' (f c)) =
    markedEnvironmentLaw d p (C c) * markedEnvironmentLaw d p (C' (f c)) at hi
  change ((gridDigitLaw b d).prod (markedEnvironmentLaw d p)).real
    (G c ×ˢ (C c ∩ C' (f c))) = _
  rw [measureReal_prod_prod,gridAtom_real,measureReal_def,hi,ENNReal.toReal_mul]
  have hshift : (markedEnvironmentLaw d p).real (C' (f c)) = mass (f c) :=
    hp.measureReal_preimage (hmC (f c)).nullMeasurableSet
  rw [← measureReal_def,← measureReal_def,hshift]

theorem unsignedCylinder_mass (p : ℝ) (n : ℕ) (S : Finset (Site d))
    (U : Set (AmbientCell d (b^n) × (S → Bool × Matching d))) :
    (unsignedZeroLaw b d p).real (unsignedRead n S ⁻¹' U) =
      (Fintype.card (AmbientCell d (b^n)) : ℝ)⁻¹ *
        ∑ c : AmbientCell d (b^n),
          (markedEnvironmentLaw d p).real ((fun ω : Site d → Bool × Matching d => S.restrict ω) ⁻¹' ((fun w : ↥S → Bool × Matching d => (c,w)) ⁻¹' U)) := by
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let G (c : AmbientCell d (b^n)) := {z : GridDigits b d | digitAmbientRoot (fun j k => z (j,k)) n = c}
  let C (c : AmbientCell d (b^n)) := (fun ω : Site d → Bool × Matching d => S.restrict ω) ⁻¹' ((fun w : ↥S → Bool × Matching d => (c,w)) ⁻¹' U)
  let F (c : AmbientCell d (b^n)) := G c ×ˢ C c
  have he : unsignedRead n S ⁻¹' U = ⋃ c, F c := by
    ext z
    simp only [mem_iUnion]
    constructor
    · intro hz
      exact ⟨unsignedResidue n z,rfl,hz⟩
    · rintro ⟨c,hc,hu⟩
      change (unsignedResidue n z,S.restrict z.2) ∈ U
      change unsignedResidue n z = c at hc
      rw [hc]
      exact hu
  have hdis : Pairwise (Disjoint on F) := by
    intro c e hce
    exact Set.disjoint_left.mpr (fun z hz hw => hce (hz.1.symm.trans hw.1))
  have hF (c : AmbientCell d (b^n)) : MeasurableSet (F c) :=
    (measurable_digitAmbientRoot n (measurableSet_singleton c)).prod
      (S.measurable_restrict ((((fun w : ↥S → Bool × Matching d => (c,w)) ⁻¹' U)).to_countable.measurableSet))
  rw [he,measureReal_iUnion_fintype hdis hF,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ => by
    change ((gridDigitLaw b d).prod (markedEnvironmentLaw d p)).real (G c ×ˢ C c) = _
    rw [measureReal_prod_prod,gridAtom_real])

/-- Averaging remote representatives of all residues makes the exact
finite cylinder self-correlation the square of its probability. -/
theorem exists_unsignedCylinder_square_average (p : ℝ) (hd : 0 < d)
    (n : ℕ) (S : Finset (Site d))
    (U : Set (AmbientCell d (b^n) × (S → Bool × Matching d))) :
    let μ := unsignedZeroLaw b d p
    let A := unsignedRead n S ⁻¹' U
    ∃ q : AmbientCell d (b^n) → Site d,
      (∑ t, μ.real (A ∩ translateZeroGeometry (B := B) (q t) ⁻¹' A)) /
        (Fintype.card (AmbientCell d (b^n)) : ℝ) = (μ.real A)^2 := by
  intro μ A
  choose q hsep hres using fun r : AmbientCell d (b^n) =>
    exists_separated_residue_shift (B := B) hd n r S S
  refine ⟨q,?_⟩
  let mass (c : AmbientCell d (b^n)) :=
    (markedEnvironmentLaw d p).real ((fun ω : Site d → Bool × Matching d => S.restrict ω) ⁻¹' ((fun w : ↥S → Bool × Matching d => (c,w)) ⁻¹' U))
  let R := AmbientCell d (b^n)
  let k : ℝ := Fintype.card R
  have hk : 0 < k := by dsimp [k,R]; positivity
  have hq (t : R) : μ.real (A ∩ translateZeroGeometry (B := B) (q t) ⁻¹' A) =
      k⁻¹*∑ c : R, mass c*mass (translateAmbientResidue (fun j => (t j).val) n c) := by
    have hh := unsignedCylinder_shift_correlation p n S U (q t) (hsep t)
    dsimp only at hh
    simp_rw [hres t] at hh
    exact hh
  have hm : μ.real A = k⁻¹*∑ c : R, mass c := unsignedCylinder_mass p n S U
  simp_rw [hq]
  rw [hm,← Finset.mul_sum,Finset.sum_comm]
  simp_rw [← Finset.mul_sum,ambientResidue_sum_translate,← Finset.sum_mul]
  change k⁻¹ * ((∑ r : R, mass r) * ∑ r : R, mass r) / k = _
  field_simp

end LorentzMirror.Homogenization
