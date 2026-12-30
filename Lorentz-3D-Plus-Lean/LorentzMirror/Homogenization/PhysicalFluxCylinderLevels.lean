import LorentzMirror.Homogenization.PhysicalFluxCommonTest
import LorentzMirror.Homogenization.SignedErgodicity.ObservedCylinders

open Set MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

variable {b d : ℕ} [NeZero b]

/-- Quantized coefficients keep the actual finite sign readout and
the original geometry. Their fibers are admissible extra tests
for the same weak extraction. -/
theorem exists_finite_cylinder_levels (S : Finset (State d))
    (f : RootedZeroCutSample b d × (S → Bool) → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ z, |f z| ≤ M) (η : ℝ) (hη : 0 < η) :
    ∃ (L : Finset ℤ) (g : RootedZeroCutSample b d × (S → Bool) → ℤ),
      Measurable g ∧ (∀ z, g z ∈ L) ∧
      (∀ z, |f z - η * (g z : ℝ)| ≤ η) ∧
      (∀ v : ℤ, (fun z : RootedZeroSignedSample b d => g (z.1,S.restrict z.2)) ⁻¹' {v}
        ∈ observedSignCylinders (b := b) (d := d)) := by
  let g z := ⌊f z / η⌋
  let L := Finset.Icc ⌊-M / η⌋ ⌊M / η⌋
  have hg : Measurable g := Int.measurable_floor.comp (hf.div_const η)
  refine ⟨L,g,hg,?_,?_,?_⟩
  · intro z
    have hz := abs_le.mp (hM z)
    apply Finset.mem_Icc.mpr
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hz.1 hη.le),
      Int.floor_mono (div_le_div_of_nonneg_right hz.2 hη.le)⟩
  · intro z
    have hlo := (le_div_iff₀ hη).mp (Int.floor_le (f z / η))
    have hhi := (div_lt_iff₀ hη).mp (Int.lt_floor_add_one (f z / η))
    change |f z - η * (⌊f z / η⌋ : ℝ)| ≤ η
    rw [abs_of_nonneg (by linarith only [hlo] : 0 ≤ f z - η * (⌊f z / η⌋ : ℝ))]
    linarith only [hhi]
  · intro v
    exact ⟨S,g ⁻¹' {v},hg (measurableSet_singleton v),rfl⟩

/-- One countable family of coefficients yields one countable family
of admissible tests. The same extraction can therefore be used for
all coordinate and local-rule approximations. -/
theorem cylinder_level_tests_countable {I : Type*} [Countable I]
    (S : I → Finset (State d))
    (g : ∀ i, RootedZeroCutSample b d × (S i → Bool) → ℤ)
    (hg : ∀ i, Measurable (g i)) :
    let E := Set.range (fun iv : I × ℤ =>
      (fun z : RootedZeroSignedSample b d => g iv.1 (z.1, (S iv.1).restrict z.2)) ⁻¹' {iv.2})
    E.Countable ∧ E ⊆ observedSignCylinders (b := b) (d := d) := by
  intro E
  refine ⟨Set.countable_range _,?_⟩
  rintro _ ⟨⟨i,v⟩,rfl⟩
  exact ⟨S i,(g i) ⁻¹' {v},hg i (measurableSet_singleton v),rfl⟩

/-- Once the finite coefficient fibers are among the common
observations, a single coarse atom reads their rounded score from
the two chart evaluations by the same bounded function. -/
theorem exists_coarse_cylinder_coefficient {X : Type*} (g : X → ℤ) (L : Finset ℤ)
    (hg : ∀ x, g x ∈ L) (E : ℕ → Set X)
    (hE : ∀ v ∈ L, {x | g x = v} ∈ Set.range E) (η : ℝ) :
    ∃ (j : ℕ) (c : (Fin j → Bool) → ℂ),
      (∀ x, c (fun l => decide (x ∈ E l)) = ((η * (g x : ℝ) : ℝ) : ℂ)) ∧
      (∀ u, ‖c u‖ ≤ ∑ v ∈ L, |η * (v : ℝ)|) := by
  classical
  let I (v : ℤ) := if hv : v ∈ L then Classical.choose (hE v hv) else 0
  have hI (v : ℤ) (hv : v ∈ L) : E (I v) = {x | g x = v} := by
    simpa only [I,dif_pos hv] using Classical.choose_spec (hE v hv)
  let j := L.sup I + 1
  have hj (v : ℤ) (hv : v ∈ L) : I v < j := Nat.lt_succ_of_le (Finset.le_sup hv)
  let c (u : Fin j → Bool) := ∑ v ∈ L.attach,
    if u ⟨I v.val,hj v.val v.property⟩ then ((η * (v.val : ℝ) : ℝ) : ℂ) else 0
  refine ⟨j,c,?_,?_⟩
  · intro x
    let w : L := ⟨g x,hg x⟩
    unfold c
    rw [Finset.sum_eq_single w]
    · have hw : x ∈ E (I w.val) := by rw [hI _ w.property]; rfl
      simp [hw,w]
    · intro v _ hv
      have hv' : g x ≠ v.val := fun h => hv (Subtype.ext h.symm)
      have he : x ∉ E (I v.val) := by rw [hI _ v.property]; exact hv'
      simp [he]
    · exact fun h => (h (Finset.mem_attach _ _)).elim
  · intro u
    unfold c
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_attach L (fun v : ℤ => |η * (v : ℝ)|)]
    apply Finset.sum_le_sum
    intro v _
    split
    · simp only [Complex.norm_real,Real.norm_eq_abs,le_refl]
    · exact (norm_zero (E := ℂ)).le.trans (abs_nonneg _)


end LorentzMirror.Homogenization
