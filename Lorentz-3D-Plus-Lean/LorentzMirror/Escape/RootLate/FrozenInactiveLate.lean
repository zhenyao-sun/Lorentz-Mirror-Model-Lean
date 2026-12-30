import LorentzMirror.Escape.RootLate.FiniteLateReturnReduction
import LorentzMirror.Escape.Retention.ActivityMask

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ}

/-- The observed data contain the physical activity report and the
literal partners of every inactive port in the enclosing box. -/
def SameInactiveReport (region : Finset (Site d)) (ω ξ : Environment d) : Prop :=
  (∀ a : State d, a.1 ∈ region →
    (Active ω (keptBonds region ∅) a ↔ Active ξ (keptBonds region ∅) a)) ∧
  (∀ a : State d, a.1 ∈ region → ¬ Active ω (keptBonds region ∅) a →
    ω a.1 a.2 = ξ a.1 a.2)

theorem SameInactiveReport.symm {region : Finset (Site d)} {ω ξ : Environment d}
    (h : SameInactiveReport region ω ξ) : SameInactiveReport region ξ ω :=
  ⟨fun a ha => (h.1 a ha).symm,fun a ha hi => (h.2 a ha (fun ho => hi ((h.1 a ha).mp ho))).symm⟩

private theorem cycle_bonds_kept {region : Finset (Site d)} {ω : Environment d} {s : State d}
    {N : ℕ} (hN : stateAt ω s N = s) (hkeep : ∀ t ≤ N, (stateAt ω s t).1 ∈ region)
    {t : ℕ} (ht : t < N) : physicalBond (stateAt ω s t) ∈ keptBonds region ∅ := by
  rw [physicalBond_mem_keptBonds]
  exact ⟨Set.notMem_empty _, hkeep t ht.le,by
    have he := nextIncoming_physical_site ω s t
    change (reverseState (stateAt ω s t)).1 = _ at he
    rw [he]
    exact hkeep _ (by omega)⟩

/-- Changing active pairings while preserving the actual inactive
report leaves a kept first root circuit unchanged, including its time.
The matching query at each arrival uses the incoming inactive port. -/
theorem firstCircuit_follows_inactiveReport {region : Finset (Site d)} {ω ξ : Environment d}
    (h : SameInactiveReport region ω ξ) (s : State d) (N : ℕ) (hpos : 0 < N)
    (hN : stateAt ω s N = s) (hkeep : ∀ t ≤ N, (stateAt ω s t).1 ∈ region) :
    ∀ t ≤ N, stateAt ω s t = stateAt ξ s t := by
  have hfinite := keptBonds_finite region (∅ : Set (PhysicalBond d))
  have hinactive : ¬ Active ω (keptBonds region ∅) s :=
    (inactive_iff_internal_circuit ω hfinite s).mpr ⟨N,hpos,hN,fun _ ht => cycle_bonds_kept hN hkeep ht⟩
  have hs (t : ℕ) : ¬ Active ω (keptBonds region ∅) (stateAt ω s t) := by
    induction t with
    | zero => exact hinactive
    | succ t ih => rw [stateAt_succ,active_step_iff _ hfinite]; exact ih
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    let a := reverseState (stateAt ω s t)
    have hareg : a.1 ∈ region := by
      change (nextIncoming ω s t).1 ∈ region
      rw [nextIncoming_physical_site]
      exact hkeep _ ht
    have hai : ¬ Active ω (keptBonds region ∅) a := by
      simpa only [a,active_reverseState] using hs t
    rw [stateAt_succ,stateAt_succ,← ih (by omega)]
    exact Prod.ext rfl (h.2 a hareg hai)

/-- The physical late event is constant on every actual inactive
report. This justification for retaining the late event through the
active-law conditioning does not use a resampled trajectory. -/
theorem keptLateRoot_inactiveReport {region : Finset (Site d)} {η ξ : MarkedEnvironment d}
    (h : SameInactiveReport region (matchingField η) (matchingField ξ)) (s : State d) (p : ℝ) :
    η ∈ keptLateRoot s (↑region) p ↔ ξ ∈ keptLateRoot s (↑region) p := by
  have transfer {a b : MarkedEnvironment d}
      (h : SameInactiveReport region (matchingField a) (matchingField b))
      (ha : a ∈ keptLateRoot s (↑region) p) : b ∈ keptLateRoot s (↑region) p := by
    obtain ⟨N,hN,hr,hf,hk⟩ := ha
    have he := firstCircuit_follows_inactiveReport h s N (by omega) hr hk
    exact ⟨N,hN,(he N le_rfl).symm.trans hr,
      fun t ht htN hc => hf t ht htN ((he t htN.le).trans hc),
      fun t ht => congrArg Prod.fst (he t ht) ▸ hk t ht⟩
  exact ⟨transfer h,transfer h.symm⟩

end LorentzMirror.Escape.RootLate
