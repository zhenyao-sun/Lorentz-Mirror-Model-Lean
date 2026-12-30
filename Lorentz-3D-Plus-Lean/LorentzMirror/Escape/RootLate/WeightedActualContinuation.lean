import LorentzMirror.Escape.RootLate.ActualFaultPayoff
import LorentzMirror.Escape.RootLate.KilledEnergy

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ} {ι J : Type*} [Fintype ι]

/-- Routed words propagate the killed fresh kernel, regardless of the
opening finite cylinder. -/
theorem iidPrefixPayoff_eq_freshPull (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ)
    (f : ι × Port d → ℝ) (n : ℕ) (w : List (Port d)) :
    prefixPayoff (iidDeparture site L start C p)
      (fun word => (routedHistory site L start C word).elim 0 (fun r => f r.1)) n w =
    (routedHistory site L start C w).elim 0 (fun r => (freshPull L p)^[n] f r.1) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [prefixPayoff]
    simp_rw [ih]
    cases hw : routedHistory site L start C w with
    | none => simp [iidDeparture,hw]
    | some r =>
      obtain ⟨x,R⟩ := r
      simp only [hw,Option.elim_some,Function.iterate_succ_apply',freshPull_factor,scatterApply]
      apply Finset.sum_congr rfl
      intro b _
      have hr : routedHistory site L start C (w++[b]) = routeRecord site L b (some (x,R)) := by
        unfold routedHistory
        rw [List.foldl_append]
        change routeRecord site L b (routedHistory site L start C w) = _
        rw [hw]
      cases he : L.move (x.1,b) with
      | none => simp [iidDeparture,hw,he,routePull,hr,routeRecord]
      | some y => simp [iidDeparture,hw,he,routePull,hr,routeRecord]

theorem iidPrefixPayoff_survival_eq (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ) (n : ℕ) :
    prefixPayoff (iidDeparture site L start C p) (fun _ => 1) n [] =
      (freshPull L p)^[n] (fun _ => 1) start := by
  have he (n : ℕ) (w : List (Port d)) (hw : (routedHistory site L start C w).isSome = true) :
      prefixPayoff (iidDeparture site L start C p) (fun _ => 1) n w =
      prefixPayoff (iidDeparture site L start C p)
        (fun word => (routedHistory site L start C word).elim 0 (fun _ => 1)) n w := by
    induction n generalizing w with
    | zero => cases hx : routedHistory site L start C w <;> simp [hx,prefixPayoff] at *
    | succ n ih =>
      obtain ⟨⟨x,R⟩,hx⟩ := Option.isSome_iff_exists.mp hw
      rw [prefixPayoff,prefixPayoff]
      apply Finset.sum_congr rfl
      intro b _
      cases hm : L.move (x.1,b) with
      | none => simp [iidDeparture,hx,hm]
      | some z =>
        congr 1
        apply ih
        unfold routedHistory
        rw [List.foldl_append]
        change (routeRecord site L b (routedHistory site L start C w)).isSome = true
        rw [hx]
        simp [routeRecord,hm]
  rw [he n [] rfl]
  exact iidPrefixPayoff_eq_freshPull site L start C p (fun _ => 1) n []

private theorem freshPull_mass_dual (L : ExteriorLinks ι d) (p : ℝ)
    (mass f : ι × Port d → ℝ) :
    (∑ x, mass x * freshPull L p f x) =
      ∑ y, propagateMass (L.kernel p) mass y * f y := by
  unfold freshPull propagateMass
  simp_rw [Finset.mul_sum,Finset.sum_mul,← mul_assoc]
  rw [Finset.sum_comm]

theorem freshPull_mass_dual_iterate (L : ExteriorLinks ι d) (p : ℝ) (n : ℕ)
    (mass f : ι × Port d → ℝ) :
    (∑ x, mass x * (freshPull L p)^[n] f x) =
      ∑ y, (propagateMass (L.kernel p))^[n] mass y * f y := by
  induction n generalizing mass with
  | zero => rfl
  | succ n ih =>
    simp_rw [Function.iterate_succ_apply' (freshPull L p)]
    rw [freshPull_mass_dual,ih,Function.iterate_succ_apply]

/-- The actual unnormalized successful-vector sum has the propagated
endpoint measure as its survival term. Fault costs and repeat
corrections stay under the original vector weights. -/
theorem weighted_seededTape_actual_continuation
    (seeds : Finset J) (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d)) (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap repeatCap : ℕ) (hcap : cap+1 < B)
    (initial : J → RootFlightTape (gridRegion low forward B))
    (C : J → DepartureCylinder d) (retired : J → Finset (ProbeLine d))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let U := fun j => (initial j).rows.card+(2+d)*turnCap+2
    let mass := fun x => ∑ j ∈ seeds, if (initial j).arrival = x then (C j).mass p else 0
    (∀ j ∈ seeds, (initial j).lastTurn = none ∧ TapeReportInvariant L cap (initial j) (C j) ∧
      TapeIncidenceInvariant L cap (initial j) (retired j) ∧ TapeBlankWitness (initial j) (C j) ∧
      U j*U j*Fintype.card (Port d)+1 ≤ repeatCap) →
    (∑ j ∈ seeds, (C j).mass p *
      prefixPayoff (frozenDeparture Subtype.val L (initial j).arrival (C j) p) (fun _ => 1) n []) ≤
    (∑ y, (propagateMass (L.kernel p))^[n] mass y) +
      ∑ j ∈ seeds, (C j).mass p *
        ((∑ k : Fin 4, prefixFirstFault (iidDeparture Subtype.val L (initial j).arrival (C j) p)
          (livePreQuery low forward L cap turnCap (initial j))
          (tapePhysicalFault low forward ω keep cap turnCap (initial j) k) n []) + 2*p*repeatCap) := by
  intro L U mass hs
  have hsurv : (∑ j ∈ seeds, (C j).mass p * (freshPull L p)^[n] (fun _ => 1) (initial j).arrival) =
      ∑ y, (propagateMass (L.kernel p))^[n] mass y := by
    have h := freshPull_mass_dual_iterate L p n mass (fun _ => 1)
    simp only [mul_one] at h
    rw [← h]
    unfold mass
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (initial j).arrival]
    · simp
    · intro y _ hne
      simp [hne.symm]
    · simp
  rw [← hsurv,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hno,hR,hret,hblank,hb⟩ := hs j hj
  rw [← mul_add,← iidPrefixPayoff_survival_eq Subtype.val L (initial j).arrival (C j) p n,← add_assoc]
  exact mul_le_mul_of_nonneg_left
    (seededTape_actual_fault_payoff low forward ω keep hkeep cap turnCap repeatCap hcap
      (initial j) (C j) (retired j) hp n hno hR hret hblank hb) ENNReal.toReal_nonneg

end LorentzMirror.Escape.RootLate
