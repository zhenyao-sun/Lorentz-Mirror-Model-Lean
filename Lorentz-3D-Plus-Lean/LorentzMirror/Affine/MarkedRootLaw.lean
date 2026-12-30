import LorentzMirror.Affine.MarkedRootExploration
import LorentzMirror.Escape.Coefficient.Marks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval ProbabilityTheory

namespace LorentzMirror.Affine.Raw

open Retention

/-- Conditioning on the tag's mark leaves every finite set of other
sites under its original marked product law, including their realized
matchings. -/
theorem markedRoot_cond_other_sites {d : ℕ} (p : I) (hp : 0 < (p : ℝ))
    (root : Site d) (sites : Finset (Site d)) (hroot : root ∉ sites) :
    (ProbabilityTheory.cond (markedEnvironmentLaw d (p : ℝ))
      {f : Site d → Bool × Matching d | (f root).1 = true}).map sites.restrict =
      Measure.pi (fun _ : sites => markedSiteLaw d (p : ℝ)) := by
  let seed : Finset (Site d) := {root}
  let v : seed := ⟨root, Finset.mem_singleton_self root⟩
  let report : Set (seed → Bool × Matching d) := {f | (f v).1 = true}
  have hr : MeasurableSet report :=
    (measurable_fst.comp (measurable_pi_apply v)) (measurableSet_singleton true)
  have hreport : seed.restrict ⁻¹' report = {f : Site d → Bool × Matching d | (f root).1 = true} := rfl
  have hdisj : Disjoint sites seed := Finset.disjoint_singleton_right.mpr hroot
  have ht : (markedEnvironmentLaw d (p : ℝ)) {f | (f root).1 = true} ≠ 0 := by
    have hm := Measure.infinitePi_map_eval
      (fun _ : Site d => markedSiteLaw d (p : ℝ)) root
    unfold markedEnvironmentLaw
    rw [show {f : Site d → Bool × Matching d | (f root).1 = true} =
        (fun f => f root) ⁻¹' {x : Bool × Matching d | x.1 = true} from rfl,
      ← Measure.map_apply (measurable_pi_apply root) (measurable_fst (measurableSet_singleton true)),hm]
    change Escape.Coefficient.markedSiteLaw d (p : ℝ) {x | x.1 = true} ≠ 0
    rw [Escape.Coefficient.markedSiteLaw_mark d p.property]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  rw [← hreport]
  exact markedEnvironmentLaw_cond_exterior d (p : ℝ) sites seed hdisj report hr (hreport.symm ▸ ht)

end LorentzMirror.Affine.Raw
