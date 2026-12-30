import LorentzMirror.Homogenization.TerminalLimit
import LorentzMirror.Escape.Retention.Stabilization

open Filter MeasureTheory Set
open scoped unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- Local activity is determined by a finite terminal witness or by a wholly
kept frozen circuit. This holds for every cut configuration. -/
theorem eventually_boxActivity_iff (ω : Environment d) (cut : PhysicalBond d → Bool)
    (a : State d) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j) :
    ∀ᶠ j in atTop, Active ω (keptBonds (boxes j) (cutSet cut)) a ↔
      (Active ω (infiniteKept cut) a ∨ Nonreturning ω a) := by
  classical
  by_cases ha : Active ω (infiniteKept cut) a
  · exact Eventually.of_forall fun j => ⟨fun _ => Or.inl ha,
      fun _ => by
        rcases ha with ⟨n, hn⟩ | ⟨n, hn⟩
        · exact Or.inl ⟨n, fun h => hn (boxKept_subset_infinite cut (boxes j) h)⟩
        · exact Or.inr ⟨n, fun h => hn (boxKept_subset_infinite cut (boxes j) h)⟩⟩
  · by_cases hn : Nonreturning ω a
    · exact Eventually.of_forall fun j => ⟨fun _ => Or.inr hn, fun _ =>
        active_of_nonreturning ω (keptBonds_finite (boxes j) (cutSet cut)) hn⟩
    · simp only [Nonreturning, not_forall, not_not] at hn
      obtain ⟨n, hn, hreturn⟩ := hn
      have hstay (k : Fin n) : ∀ᶠ j in atTop,
          physicalBond (stateAt ω a k) ∈ keptBonds (boxes j) (cutSet cut) := by
        have hkeep : physicalBond (stateAt ω a k) ∈ infiniteKept cut :=
          not_not.mp (fun hk => ha (Or.inl ⟨k, hk⟩))
        filter_upwards [hex (stateAt ω a k).1, hex (reverseState (stateAt ω a k)).1] with j h₁ h₂
        have hc := (physicalBond_mem_infiniteKept _ _).mp hkeep
        exact physicalBond_mem_keptBonds.mpr ⟨by simp [cutSet, hc], h₁, h₂⟩
      filter_upwards [eventually_all.mpr hstay] with j hj
      have hInactive := (inactive_iff_internal_circuit ω (keptBonds_finite _ _) a).mpr
        ⟨n, hn, hreturn, fun k hk => hj ⟨k, hk⟩⟩
      exact ⟨fun h => (hInactive h).elim, fun h => (h.elim ha (fun hn' => hn' n hn hreturn)).elim⟩

/-- At each positive rate, the infinite activity criterion is an actual
cut on the frozen trajectory. Consequently activity stabilizes
simultaneously at every finite observation window. -/
theorem eventually_boxActivity_iff_ae (ω : Environment d) (rate : I) (hpos : 0 < (rate : ℝ))
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ a : State d, ∀ᶠ j in atTop,
      Active ω (keptBonds (boxes j) (cutSet cut)) a ↔ Active ω (infiniteKept cut) a := by
  filter_upwards [every_nonreturning_orbit_cut_ae ω rate hpos] with cut hcut a
  filter_upwards [eventually_boxActivity_iff ω cut a boxes hex] with j hj
  refine hj.trans ⟨?_, Or.inl⟩
  rintro (h | hn)
  · exact h
  · obtain ⟨n, _, hc⟩ := (hcut a hn).1 0
    change cut (physicalBond (stateAt ω a n)) = true at hc
    exact Or.inl ⟨n, by simp [hc]⟩

/-- Activity converges along a joint sequence of growing boxes and
vanishing cuts, provided each individual bond eventually stays uncut.
The finite witness for an inactive label is the entire returning circuit. -/
theorem eventually_boxActivity_iff_nonreturning (ω : Environment d) (a : State d)
    (boxes : ℕ → Finset (Site d)) (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j)
    (hcut : ∀ b : PhysicalBond d, ∀ᶠ j in atTop, cuts j b = false) :
    ∀ᶠ j in atTop, Active ω (keptBonds (boxes j) (cutSet (cuts j))) a ↔
      Nonreturning ω a := by
  apply eventually_active_iff_nonreturning ω _ (fun j => keptBonds_finite _ _) _ a
  intro b
  filter_upwards [hex b.1, hex (reverseState b).1, hcut (physicalBond b)] with j h₁ h₂ hc
  exact physicalBond_mem_keptBonds.mpr ⟨by simp [cutSet, hc], h₁, h₂⟩

/-- For any fixed strictly positive labels, thresholding at rates tending
to zero supplies the common cuts for the joint finite-window limit. -/
theorem eventually_boxActivity_threshold (ω : Environment d) (a : State d)
    (boxes : ℕ → Finset (Site d)) (labels : PhysicalBond d → ℝ) (rates : ℕ → ℝ)
    (hex : ∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j)
    (hlabels : ∀ b, 0 < labels b) (hrates : Tendsto rates atTop (𝓝 0)) :
    ∀ᶠ j in atTop, Active ω (keptBonds (boxes j)
      (cutSet (fun b => decide (labels b ≤ rates j)))) a ↔ Nonreturning ω a := by
  apply eventually_boxActivity_iff_nonreturning ω a boxes _ hex
  intro b
  filter_upwards [hrates.eventually_lt_const (hlabels b)] with j hj
  simp [not_le.mpr hj]

end LorentzMirror.Homogenization
