import LorentzMirror.Homogenization.GridRootCoupling
import LorentzMirror.Escape.Retention.MarkedLaw

open Filter MeasureTheory ProbabilityTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

abbrev MarkedCutSample (d : ℕ) := (Site d → Bool × Matching d) × (PhysicalBond d → Bool)

noncomputable def markedCutSampleLaw (d : ℕ) (p : ℝ) (rate : I) : Measure (MarkedCutSample d) :=
  (markedEnvironmentLaw d p).prod (latticeCutLaw d rate)

instance markedCutSampleLaw_probability (p : ℝ) (rate : I) :
    IsProbabilityMeasure (markedCutSampleLaw d p rate) := by
  unfold markedCutSampleLaw markedEnvironmentLaw
  infer_instance

def translateMarkedCutSample (x : Site d) (z : MarkedCutSample d) : MarkedCutSample d :=
  (fun y => z.1 (x+y), z.2 ∘ shiftBond x)

private theorem iid_indexTranslate_preserves {ι A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (e : ι ≃ ι) :
    MeasurePreserving (fun f : ι → A => f ∘ e)
      (Measure.infinitePi (fun _ : ι => μ)) (Measure.infinitePi (fun _ : ι => μ)) := by
  refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i)),?_⟩
  have he : (fun f : ι → A => f ∘ e) =
      (MeasurableEquiv.piCongrLeft (fun _ : ι => A) e.symm : (ι → A) ≃ᵐ (ι → A)) := by
    funext f i
    symm
    change (MeasurableEquiv.piCongrLeft (fun _ : ι => A) e.symm) f i = f (e i)
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => A) f (e i))
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ι => μ) e.symm

/-- Translating the original marked field preserves its law, including
flags at sites whose matching is straight. -/
theorem translateMarkedEnvironment_preserves (p : ℝ) (x : Site d) :
    MeasurePreserving (fun f : Site d → Bool × Matching d => fun y => f (x+y))
      (markedEnvironmentLaw d p) (markedEnvironmentLaw d p) := by
  let e : Site d ≃ Site d :=
    ⟨fun y => x+y,fun y => y-x,fun y => by simp [add_comm x y],
      fun y => by simp [add_comm x (y-x)]⟩
  exact iid_indexTranslate_preserves (markedSiteLaw d p) e

/-- Recentring preserves the original joint law of marks, matchings
and physical cut flags. -/
theorem translateMarkedCutSample_preserves (p : ℝ) (rate : I) (x : Site d) :
    MeasurePreserving (translateMarkedCutSample x)
      (markedCutSampleLaw d p rate) (markedCutSampleLaw d p rate) := by
  letI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  exact (translateMarkedEnvironment_preserves p x).prod
    (iid_indexTranslate_preserves (bernoulliMeasure true false rate) (shiftBond x))

/-- The zero-cut chart has an independent uniform ambient root
and original marked field after reversing the recentering. -/
theorem uncenterMarkedEnvironment_preserves {b : ℕ} [NeZero b]
    (B n : ℕ) (p : ℝ) :
    MeasurePreserving (fun z : (Fin d × ℕ → Fin b) × (Site d → Bool × Matching d) =>
      let root := digitAmbientRoot (fun j k => z.1 (j,k)) n
      (root,fun y => z.2 (-ambientCellCorner B root+y)))
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      ((uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod (markedEnvironmentLaw d p)) := by
  let root (z : Fin d × ℕ → Fin b) := digitAmbientRoot (fun j k => z (j,k)) n
  have hr : MeasurePreserving root (gridDigitLaw b d)
      (uniformOn (Set.univ : Set (AmbientCell d (b^n)))) :=
    ⟨measurable_digitAmbientRoot n,digitAmbientRoot_map n⟩
  have htranslate : Measurable (fun z : AmbientCell d (b^n) × (Site d → Bool × Matching d) =>
      fun y => z.2 (-ambientCellCorner B z.1+y)) :=
    measurable_from_prod_countable_right fun c =>
      (translateMarkedEnvironment_preserves p (-ambientCellCorner B c)).measurable
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  exact hr.skew_product (g := fun z (f : Site d → Bool × Matching d) y => f (-ambientCellCorner B (root z)+y))
    (htranslate.comp ((hr.measurable.comp measurable_fst).prodMk measurable_snd))
    (ae_of_all _ fun z => (translateMarkedEnvironment_preserves p (-ambientCellCorner B (root z))).map_eq)

/-- The law used for the annealed rooting includes the actual mark
flags. Conditional on each finite ambient root, the translated marked
field and cuts retain their full original joint law. -/
theorem digitRoot_translateMarkedCutSample_preserves {b : ℕ} [NeZero b]
    (B n : ℕ) (p : ℝ) (rate : I) :
    MeasurePreserving (fun z : (Fin d × ℕ → Fin b) × MarkedCutSample d =>
      let root := digitAmbientRoot (fun j k => z.1 (j,k)) n
      (root,translateMarkedCutSample (ambientCellCorner B root) z.2))
      ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate))
      ((uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod (markedCutSampleLaw d p rate)) := by
  let root (z : Fin d × ℕ → Fin b) := digitAmbientRoot (fun j k => z (j,k)) n
  have hr : MeasurePreserving root (gridDigitLaw b d)
      (uniformOn (Set.univ : Set (AmbientCell d (b^n)))) :=
    ⟨measurable_digitAmbientRoot n,digitAmbientRoot_map n⟩
  have htranslate : Measurable (fun z : AmbientCell d (b^n) × MarkedCutSample d =>
      translateMarkedCutSample (ambientCellCorner B z.1) z.2) :=
    measurable_from_prod_countable_right fun c =>
      (translateMarkedCutSample_preserves p rate (ambientCellCorner B c)).measurable
  haveI : IsProbabilityMeasure (gridDigitLaw b d) := by
    unfold gridDigitLaw
    infer_instance
  exact hr.skew_product (g := fun z => translateMarkedCutSample (ambientCellCorner B (root z)))
    (htranslate.comp ((hr.measurable.comp measurable_fst).prodMk measurable_snd))
    (ae_of_all _ fun z => (translateMarkedCutSample_preserves p rate (ambientCellCorner B (root z))).map_eq)

end LorentzMirror.Homogenization
