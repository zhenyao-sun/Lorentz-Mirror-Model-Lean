import LorentzMirror.Homogenization.RootedCoreCellTranslation
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal symmDiff

namespace LorentzMirror.Homogenization

open Moments Retention

variable {b d : ℕ} [NeZero b]

/-- The actual first hierarchy residues in a rooted zero-rate sample. -/
def unsignedResidue (n : ℕ) (z : RootedZeroCutSample b d) : AmbientCell d (b^n) :=
  digitAmbientRoot (fun j k => z.1 (j,k)) n

/-- Read the original matching and flag at each site in a finite window,
together with the compatible hierarchy prefix. -/
def unsignedRead (n : ℕ) (S : Finset (Site d)) (z : RootedZeroCutSample b d) :=
  (unsignedResidue n z,S.restrict z.2)

theorem measurable_unsignedRead (n : ℕ) (S : Finset (Site d)) :
    Measurable (unsignedRead (b := b) n S) :=
  ((measurable_digitAmbientRoot n).comp measurable_fst).prodMk
    (S.measurable_restrict.comp measurable_snd)

theorem unsignedResidue_digit {n : ℕ} {z w : RootedZeroCutSample b d}
    (h : unsignedResidue n z = unsignedResidue n w) (j : Fin d) (k : ℕ) (hk : k < n) :
    z.1 (j,k) = w.1 (j,k) :=
  (gridDigitPrefix_eq_iff _ _ n).mp ((gridDigitEquiv b n).injective (congrFun h j)) k hk

theorem unsignedResidue_prefix {m n : ℕ} (hmn : m ≤ n) {z w : RootedZeroCutSample b d}
    (h : unsignedResidue n z = unsignedResidue n w) : unsignedResidue m z = unsignedResidue m w := by
  funext j
  apply Fin.ext
  unfold unsignedResidue
  rw [← digitAmbientRoot_mod (fun j k => z.1 (j,k)) hmn,
    ← digitAmbientRoot_mod (fun j k => w.1 (j,k)) hmn]
  exact congrArg (fun a : AmbientCell d (b^n) => (a j).val % (b^m)) h

/-- Cylinder events on the physical field and the hierarchy. A single
finite read may contain any event of its finite range. -/
def unsignedCylinders : Set (Set (RootedZeroCutSample b d)) :=
  {A | ∃ (n : ℕ) (S : Finset (Site d)) (U : Set (AmbientCell d (b^n) × (S → Bool × Matching d))),
    A = unsignedRead n S ⁻¹' U}

private theorem unsignedCylinders_of_read_congr {A : Set (RootedZeroCutSample b d)}
    (n : ℕ) (S : Finset (Site d))
    (h : ∀ z w, unsignedRead n S z = unsignedRead n S w → (z ∈ A ↔ w ∈ A)) :
    A ∈ unsignedCylinders := by
  refine ⟨n,S,unsignedRead n S '' A,?_⟩
  ext z
  constructor
  · intro hz
    exact ⟨z,hz,rfl⟩
  · rintro ⟨w,hw,he⟩
    exact (h w z he).mp hw

theorem unsignedRead_mono_congr {m n : ℕ} (hmn : m ≤ n) {S T : Finset (Site d)} (hST : S ⊆ T)
    {z w : RootedZeroCutSample b d} (he : unsignedRead n T z = unsignedRead n T w) :
    unsignedRead m S z = unsignedRead m S w := by
  apply Prod.ext
  · exact unsignedResidue_prefix hmn (congrArg Prod.fst he)
  · funext j
    exact congrFun (congrArg Prod.snd he) (⟨j.val,hST j.property⟩ : T)

theorem isSetRing_unsignedCylinders : IsSetRing (unsignedCylinders (b := b) (d := d)) := by
  refine ⟨⟨0,∅,∅,(Set.preimage_empty).symm⟩,?_,?_⟩
  · rintro _ _ ⟨n,S,U,rfl⟩ ⟨m,T,V,rfl⟩
    apply unsignedCylinders_of_read_congr (max n m) (S ∪ T)
    intro z w he
    have hn := unsignedRead_mono_congr (le_max_left n m) Finset.subset_union_left he
    have hm := unsignedRead_mono_congr (le_max_right n m) Finset.subset_union_right he
    simp only [mem_union,mem_preimage,hn,hm]
  · rintro _ _ ⟨n,S,U,rfl⟩ ⟨m,T,V,rfl⟩
    apply unsignedCylinders_of_read_congr (max n m) (S ∪ T)
    intro z w he
    have hn := unsignedRead_mono_congr (le_max_left n m) Finset.subset_union_left he
    have hm := unsignedRead_mono_congr (le_max_right n m) Finset.subset_union_right he
    simp only [mem_diff,mem_preimage,hn,hm]

theorem generateFrom_unsignedCylinders :
    MeasurableSpace.generateFrom (unsignedCylinders (b := b) (d := d)) =
      (inferInstance : MeasurableSpace (RootedZeroCutSample b d)) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨n,S,U,rfl⟩
    exact measurable_unsignedRead n S U.to_countable.measurableSet
  · let m := MeasurableSpace.generateFrom (unsignedCylinders (b := b) (d := d))
    have h₁ : Measurable[m, inferInstance] (Prod.fst : RootedZeroCutSample b d → GridDigits b d) := by
      apply measurable_pi_lambda
      intro j A _
      apply MeasurableSpace.measurableSet_generateFrom
      apply unsignedCylinders_of_read_congr (j.2+1) ∅
      intro z w he
      have hj := unsignedResidue_digit (congrArg Prod.fst he) j.1 j.2 (Nat.lt_succ_self _)
      simp only [mem_preimage,hj]
    have h₂ : Measurable[m, inferInstance] (Prod.snd : RootedZeroCutSample b d → Site d → Bool × Matching d) := by
      apply measurable_pi_lambda
      intro j A _
      apply MeasurableSpace.measurableSet_generateFrom
      apply unsignedCylinders_of_read_congr 0 {j}
      intro z w he
      have hj := congrFun (congrArg Prod.snd he) (⟨j,Finset.mem_singleton_self _⟩ : ↥({j} : Finset (Site d)))
      change z.2 j = w.2 j at hj
      simp only [mem_preimage,hj]
    have hh := (h₁.prodMk h₂).comap_le
    have heta : (fun a : RootedZeroCutSample b d => (a.1,a.2)) = id := funext Prod.eta
    rw [heta,MeasurableSpace.comap_id] at hh
    exact hh

theorem exists_unsignedCylinder_near (p : ℝ) {A : Set (RootedZeroCutSample b d)}
    (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C ∈ unsignedCylinders, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p)) (C ∆ A) < ε := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing isSetRing_unsignedCylinders _
    generateFrom_unsignedCylinders.symm hA hε
  refine ⟨{univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr ⟨0,∅,univ,(Set.preimage_univ).symm⟩,?_⟩
  simp

end LorentzMirror.Homogenization
