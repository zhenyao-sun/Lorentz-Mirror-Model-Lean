module

public import Lorentz.LocalCounts.WindowCounts
import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace Lorentz.LocalCounts

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open Classical

def restrictWindow (s : Finset Vertex) (ω : Config) (v : s) : Pairing :=
  ω v

private theorem measurable_restrictWindow (s : Finset Vertex) : Measurable (restrictWindow s) :=
  .of_eval fun v => measurable_pi_apply v.val

private theorem restrictWindow_atom (q : ℝ) (hq : 0 < q ∧ q < 1)
    (s : Finset Vertex) (x : s → Pairing) :
    ((iidLaw q hq).map (restrictWindow s)) {x} = ∏ v : s, pairingWeight q (x v) := by
  rw [Measure.map_apply (measurable_restrictWindow s) (measurableSet_singleton _)]
  have h : restrictWindow s ⁻¹' {x} = patternCylinder s (Adaptive.extendFilling s x) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, patternCylinder, Set.mem_pi, Finset.mem_coe]
    exact ⟨fun h v hv => by
      simpa [restrictWindow, Adaptive.extendFilling, hv] using congrFun h ⟨v, hv⟩,
      fun h => funext fun v => by simpa [restrictWindow] using h v v.property⟩
  rw [h, iidLaw_patternCylinder, ← Finset.prod_attach s, Finset.attach_eq_univ]
  simp

/-- Finite restrictions of the iid field to pairwise disjoint windows are mutually independent. -/
theorem iid_iIndep_windowRestrictions {W : Type*} [Fintype W]
    (inside : W → Finset Vertex) (hdisj : Pairwise fun j k => Disjoint (inside j) (inside k))
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    iIndepFun (fun j => restrictWindow (inside j)) (iidLaw q hq) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun j => (measurable_restrictWindow (inside j)).aemeasurable)).mpr
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (Measurable.of_eval fun j => measurable_restrictWindow (inside j))
    (measurableSet_singleton _), Measure.pi_singleton]
  simp_rw [restrictWindow_atom q hq]
  let U := Finset.univ.biUnion inside
  let glued (v : Vertex) : Pairing :=
    if h : ∃ j, v ∈ inside j then x (Classical.choose h) ⟨v, Classical.choose_spec h⟩
    else .straight
  have hg (j : W) (v : inside j) : glued v = x j v := by
    have hv : ∃ k, v.val ∈ inside k := ⟨j, v.property⟩
    have he : Classical.choose hv = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec hv) v.property
    have hEval (k l : W) (h : k = l) (hk : v.val ∈ inside k) (hl : v.val ∈ inside l) :
        x k ⟨v.val, hk⟩ = x l ⟨v.val, hl⟩ := by
      subst l
      rfl
    simp only [glued, dite_eq_left hv]
    exact hEval _ _ he _ _
  have hset :
      (fun (ω : Config) j => restrictWindow (inside j) ω) ⁻¹' {x} =
        patternCylinder U glued := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, patternCylinder, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h v hv
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      exact (congrFun (congrFun h j) ⟨v, hj⟩).trans (hg j ⟨v, hj⟩).symm
    · intro h
      funext j v
      exact (h v (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, v.property⟩)).trans (hg j v)
  rw [hset, iidLaw_patternCylinder, Finset.prod_biUnion (fun j _ k _ h => hdisj h)]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_attach (inside j), Finset.attach_eq_univ]
  exact Finset.prod_congr rfl fun v _ => congrArg (pairingWeight q) (hg j v)

/-- Any measurable statistics of disjoint finite fillings are mutually independent. -/
theorem iid_iIndep_localStatistics {W : Type*} [Fintype W] {B : W → Type*}
    [∀ j, MeasurableSpace (B j)]
    (inside : W → Finset Vertex) (hdisj : Pairwise fun j k => Disjoint (inside j) (inside k))
    (f : ∀ j, (inside j → Pairing) → B j) (hf : ∀ j, Measurable (f j))
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    iIndepFun (fun j (ω : Config) => f j (fun v => ω v)) (iidLaw q hq) :=
  (iid_iIndep_windowRestrictions inside hdisj q hq).comp f hf

/-- A long count factors through the finite window filling. -/
theorem longCount_extend (inside : Finset Vertex) (region : Set Point) (span : ℝ) (ω : Config) :
    longCount inside region span (Adaptive.extendFilling inside (fun v => ω v)) =
      longCount inside region span ω := by
  have he := windowCount_extend (sites := inside) (fun _ : CutStub inside => ())
    (fun _ => inside) id (fun _ => spanTest region span) (fun _ => Finset.Subset.rfl) ω
  change orientedWindowCount inside (spanTest region span) _ =
    orientedWindowCount inside (spanTest region span) _ at he
  rw [orientedLongCount_eq, orientedLongCount_eq] at he
  omega

/-- Physical long counts in pairwise disjoint windows are mutually independent. -/
theorem iid_iIndep_longCounts {W : Type*} [Fintype W]
    (inside : W → Finset Vertex) (region : W → Set Point) (span : W → ℝ)
    (hdisj : Pairwise fun j k => Disjoint (inside j) (inside k))
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    iIndepFun (fun j => longCount (inside j) (region j) (span j)) (iidLaw q hq) := by
  simpa only [longCount_extend] using iid_iIndep_localStatistics inside hdisj
    (fun j x => longCount (inside j) (region j) (span j) (Adaptive.extendFilling (inside j) x))
    (fun _ => measurable_of_finite _) q hq

/-- The probability that every window in a specified finite set fails its count test
is bounded by the product of the single-window failure bounds. -/
theorem iid_all_longCount_events_le {W : Type*} [Fintype W]
    (inside : W → Finset Vertex) (region : W → Set Point) (span : W → ℝ)
    (hdisj : Pairwise fun j k => Disjoint (inside j) (inside k))
    (q : ℝ) (hq : 0 < q ∧ q < 1) (windows : Finset W) (failure : W → Set ℕ)
    (p : W → ℝ≥0∞)
    (hbad : ∀ j ∈ windows,
      iidLaw q hq ((longCount (inside j) (region j) (span j)) ⁻¹' failure j) ≤ p j) :
    iidLaw q hq (⋂ j ∈ windows, (longCount (inside j) (region j) (span j)) ⁻¹' failure j) ≤
      ∏ j ∈ windows, p j := by
  have hi := iid_iIndep_longCounts inside region span hdisj q hq
  rw [hi.measure_inter_preimage_eq_mul windows (sets := failure)
    (fun _ _ => (Set.to_countable _).measurableSet)]
  gcongr with j hj
  exact hbad j hj

end Lorentz.LocalCounts
