import LorentzMirror.Escape.Coefficient.Marks
import LorentzMirror.Escape.Coefficient.MatchingWeights

open MeasureTheory
open scoped ENNReal

namespace LorentzMirror.Escape.RootLate

open Coefficient

/-- The marked observation used at a trial endpoint. The first endpoint (the
seed) is conditioned only on its flag until this observation is made. -/
def markedPair {d : ℕ} (x y : Port d) : Set (MarkedSite d) :=
  {v | v.1 = true ∧ v.2 x = y}

def blank (d : ℕ) : Set (MarkedSite d) := {v | v.1 = false}

theorem markedPair_measurable {d : ℕ} (x y : Port d) : MeasurableSet (markedPair x y) := by
  have hm : MeasurableSet {m : Matching d | m x = y} := trivial
  exact (measurable_fst (measurableSet_singleton true)).inter (measurable_snd hm)

theorem blank_measurable (d : ℕ) : MeasurableSet (blank d) :=
  measurable_fst (measurableSet_singleton false)

theorem markedSiteLaw_real_pair {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {x y : Port d} (hxy : y ≠ x) :
    (markedSiteLaw d p (markedPair x y)).toReal = p / (2 * (d : ℝ) - 1) := by
  have hm : Measurable (fun m : Matching d => (true, m)) := measurable_const.prodMk measurable_id
  rw [markedSiteLaw, density_of_mem hp, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (markedPair_measurable x y), Measure.map_apply hm (markedPair_measurable x y)]
  simp [markedPair, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.1, uniformMatching_real_single hxy,
    div_eq_mul_inv]

theorem markedSiteLaw_real_blank {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (markedSiteLaw d p (blank d)).toReal = 1 - p := by
  have hm : Measurable (fun m : Matching d => (true, m)) := measurable_const.prodMk measurable_id
  rw [markedSiteLaw, density_of_mem hp, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (blank_measurable d), Measure.map_apply hm (blank_measurable d)]
  simp [blank, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

/-- Cylinder products factor with the full fixed record retained. In
particular a uniformly chosen successful displacement may be averaged over
using its original mass, before any later trajectory is exposed. -/
theorem markedCylinder_inter {d : ℕ} (p : ℝ) (S T : Finset (Site d)) (hST : Disjoint S T)
    (A B : Site d → Set (MarkedSite d)) (hA : ∀ z, MeasurableSet (A z))
    (hB : ∀ z, MeasurableSet (B z)) :
    markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A ∩ Set.pi (T : Set (Site d)) B) =
    markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A) *
      markedEnvironmentLaw d p (Set.pi (T : Set (Site d)) B) := by
  classical
  let C := fun z => if z ∈ S then A z else B z
  have hm (z : Site d) : MeasurableSet (C z) := by
    unfold C
    split
    · exact hA z
    · exact hB z
  have he : Set.pi (S : Set (Site d)) A ∩ Set.pi (T : Set (Site d)) B =
      Set.pi (↑(S ∪ T) : Set (Site d)) C := by
    ext η
    constructor
    · rintro ⟨ha,hb⟩ z hz
      by_cases hs : z ∈ S
      · simpa [C,hs] using ha z hs
      · simpa [C,hs] using hb z ((Finset.mem_union.mp hz).resolve_left hs)
    · intro h
      constructor
      · intro z hz
        have hs : z ∈ S := hz
        have hc := h z (Finset.mem_union_left T hs)
        simpa only [C,ite_eq_left hs] using hc
      · intro z hz
        have ht : z ∈ T := hz
        have hs : z ∉ S := fun hzs => (Finset.disjoint_left.mp hST) hzs ht
        have hc := h z (Finset.mem_union_right S ht)
        simpa only [C,ite_eq_right hs] using hc
  rw [he, markedEnvironmentLaw, Measure.infinitePi_pi _ (fun z _ => hm z),
    Measure.infinitePi_pi _ (fun z _ => hA z), Measure.infinitePi_pi _ (fun z _ => hB z),
    Finset.prod_union hST]
  congr 1
  · exact Finset.prod_congr rfl (fun z hz => by simp [C,hz])
  · exact Finset.prod_congr rfl (fun z hz => by
      have hs : z ∉ S := fun hzs => (Finset.disjoint_left.mp hST) hzs hz
      simp [C,hs])

end LorentzMirror.Escape.RootLate
