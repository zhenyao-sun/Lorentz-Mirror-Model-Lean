import LorentzMirror.Escape.RootLate.RoutedComparison
import LorentzMirror.Escape.RootLate.BlankRecord

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {ι : Type*}

/-- A finite tape counts the exceptional queries already made as a sum
over the strict prefixes of the observed port word. -/
noncomputable def spentQueries (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (h : List (Port d)) : ℕ :=
  ∑ j ∈ Finset.range h.length, repeatQuery site L start C (h.take j)

theorem spentQueries_append (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (h : List (Port d)) (b : Port d) :
    spentQueries site L start C (h ++ [b]) =
      spentQueries site L start C h + repeatQuery site L start C h := by
  unfold spentQueries
  rw [List.length_append]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Finset.sum_range_succ]
  rw [List.take_append_of_le_length (by rfl),List.take_length]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [List.take_append_of_le_length (Finset.mem_range.mp hj).le]

/-- The stop is checked before consulting the next frozen site.
Compatibility is tested against the entire revealed record. -/
noncomputable def rootPrefixSafe (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d)
    (flightSafe : List (Port d) → Prop) (cap : ℕ) (h : List (Port d)) : Prop :=
  flightSafe h ∧
    spentQueries site L start C h + repeatQuery site L start C h ≤ cap ∧
    ∀ x R, routedHistory site L start C h = some (x,R) →
      (false,Matching.straight d) ∈ R.localReport (site x.1)

/-- The exact weighted comparison uses the deterministic query counter.
No abstract spending inequality remains. The stopped fresh payoff
includes first failure of the flight tests, compatibility, or the cap. -/
theorem weighted_stopped_root_comparison {J : Type*} (seeds : Finset J)
    (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : J → ι × Port d) (rec : J → DepartureCylinder d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (flightSafe : J → List (Port d) → Prop) (cap : ℕ)
    (terminal : J → List (Port d) → ℝ)
    (hterminal : ∀ j h, terminal j h ∈ Set.Icc 0 1) (n : ℕ) :
    (∑ j ∈ seeds, frozenLeafPayoff site L (start j) (rec j) p (terminal j) n []) ≤
      ∑ j ∈ seeds, (rec j).mass p *
        (prefixPayoffUntil (iidDeparture site L (start j) (rec j) p)
          (rootPrefixSafe site L (start j) (rec j) (flightSafe j) cap) (terminal j) n [] +
          2*p*cap) := by
  have hh := weighted_seed_prefix_comparison seeds site L start rec hp
    (fun j => rootPrefixSafe site L (start j) (rec j) (flightSafe j) cap) terminal
    (fun j h => cap - spentQueries site L (start j) (rec j) h) hterminal
    (fun _ _ hs => hs.2.2) (by
      intro j h b hs
      have hc := hs.2.1
      rw [spentQueries_append]
      omega) n
  simpa [spentQueries] using hh

end LorentzMirror.Escape.RootLate
