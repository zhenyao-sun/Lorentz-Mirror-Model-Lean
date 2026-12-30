import LorentzMirror.Escape.Retention.FreshKillingDecay
import LorentzMirror.Escape.Retention.ProbeMass

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- After a deterministic-time selection, an atom cap on the
unnormalized physical fresh mass bounds the total subsequent
visit mass to sites queried by earlier probes. Each site accounts
for all its incoming directions. -/
theorem fresh_previous_sites_visit_mass_le (L : ExteriorLinks ι d) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (sites : Finset ι) (T : ℕ)
    (mass : ι × Port d → ℝ) (c : ℝ) (hc : 0 ≤ c) (hm : ∀ x, mass x ≤ c) :
    (∑ t ∈ Finset.range T, ∑ x ∈ sites, ∑ v : Port d,
      (propagateMass (L.forwardMatrix p))^[t] mass (x,v))
      ≤ (T : ℝ)*(sites.card : ℝ)*(2*d : ℝ)*c := by
  calc
    _ ≤ ∑ _ ∈ Finset.range T, ∑ _ ∈ sites, ∑ _ : Port d, c := by
      refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun v _ => ?_
      exact averaged_atom_le_iterate (L.forwardMatrix p) (fun _ _ => L.kernel_nonneg hp _ _)
        L.forwardMatrix_col_le mass c hc hm t (x,v)
    _ = _ := by simp [Port,nsmul_eq_mul]; ring

end LorentzMirror.Retention.ExteriorLinks
