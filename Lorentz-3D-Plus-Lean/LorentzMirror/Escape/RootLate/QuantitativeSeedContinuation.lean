import LorentzMirror.Escape.RootLate.BlockedTapePotential
import LorentzMirror.Escape.RootLate.ActualLongFlightPayoff

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ} {J : Type*}

/-- All four true fresh first-unsafe costs and the deterministic repeat
correction are summed under the original successful seed-vector mass.
The surviving endpoint term is available for retained-arm decay. -/
theorem quantitativeSeedContinuation
    (seeds : Finset J) (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d)) (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap repeatCap rowsCap : ℕ) (hcap : cap+1 < B)
    (s : J → RootFlightTape (gridRegion low forward B))
    (C : J → DepartureCylinder d) (retired : J → Finset (ProbeLine d))
    (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) (atom : ℝ) (hatom : 0 ≤ atom) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let U := rowsCap+(2+d)*turnCap+2
    let total := ∑ j ∈ seeds, (C j).mass p
    let mass := fun x => ∑ j ∈ seeds, if (s j).arrival = x then (C j).mass p else 0
    U*U*Fintype.card (Port d)+1 ≤ repeatCap →
    (∀ j ∈ seeds, (s j).lastTurn = none ∧ (s j).elapsed = 0 ∧ (s j).turns = 0 ∧
      (s j).rows.card ≤ rowsCap ∧ TapeReportInvariant L cap (s j) (C j) ∧
      TapeIncidenceInvariant L cap (s j) (retired j) ∧ TapeBlankWitness (s j) (C j)) →
    (∀ x, mass x ≤ atom) →
    (∑ j ∈ seeds, (C j).mass p *
      prefixPayoff (frozenDeparture Subtype.val L (s j).arrival (C j) p) (fun _ => 1) n []) ≤
      (∑ y, (propagateMass (L.kernel p))^[n] mass y) +
      total * (((n:ℝ)+1)*(1-p/2)^(cap+1) + (1+p)^n/(2:ℝ)^(turnCap+1) +
        6*((turnCap:ℝ)+1)*(U:ℝ)*p + 2*p*repeatCap) +
      n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*atom*p := by
  intro L U total mass hrepeat hs hm
  have h := weighted_seededTape_actual_continuation seeds low forward ω keep hkeep cap turnCap repeatCap
    hcap s C retired hp n (by
      intro j hj
      obtain ⟨hno,hstraight,hturn,hrow,hR,hI,hblank⟩ := hs j hj
      refine ⟨hno,hR,hI,hblank,?_⟩
      have he : (s j).rows.card+(2+d)*turnCap+2 ≤ U := by dsimp [U]; omega
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul he he)) 1).trans hrepeat)
  have hh := weighted_actualSelfReturn_le seeds low forward ω keep hkeep cap turnCap n s C hp
    atom hatom hm
  let fault := fun j k => prefixFirstFault (iidDeparture Subtype.val L (s j).arrival (C j) p)
    (livePreQuery low forward L cap turnCap (s j)) (tapePhysicalFault low forward ω keep cap turnCap (s j) k) n []
  have hf (j : J) (hj : j ∈ seeds) :
      fault j 0+fault j 1+fault j 2 ≤ ((n:ℝ)+1)*(1-p/2)^(cap+1) +
        (1+p)^n/(2:ℝ)^(turnCap+1)+6*((turnCap:ℝ)+1)*(U:ℝ)*p := by
    obtain ⟨hno,hstraight,hturn,hrow,hR,hI,hblank⟩ := hs j hj
    have h0 := actualLongFlightPayoff_initial_le low forward ω keep hkeep cap turnCap hcap
      (s j) (C j) hd hp n hstraight hR
    have h1 := actualExcessTurnPayoff_initial_le low forward ω keep cap turnCap (s j) (C j)
      hp (by norm_num : (1:ℝ) ≤ 2) hturn n
    have h2 := actualBlockedTurnPayoff_initial_le low forward ω keep hkeep cap turnCap hcap
      (s j) (C j) (retired j) hturn hp n hR hI hblank
    have hUr : ((s j).rows.card:ℝ)+(2+d)*turnCap+2 ≤ U := by
      have hN : (s j).rows.card+(2+d)*turnCap+2 ≤ U := by dsimp [U]; omega
      exact_mod_cast hN
    have h2' : fault j 2 ≤ 6*((turnCap:ℝ)+1)*(U:ℝ)*p :=
      h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hUr (by positivity)) hp.1)
    exact add_le_add (add_le_add h0 (by simpa only [show (2:ℝ)-1 = 1 by norm_num,mul_one] using h1)) h2'
  refine h.trans ((add_le_add le_rfl ?_).trans_eq (add_assoc _ _ _).symm)
  change (∑ j ∈ seeds, (C j).mass p * ((∑ k : Fin 4, fault j k) + 2*p*repeatCap)) ≤
    total * (((n:ℝ)+1)*(1-p/2)^(cap+1)+(1+p)^n/(2:ℝ)^(turnCap+1)+
      6*((turnCap:ℝ)+1)*(U:ℝ)*p+2*p*repeatCap)+n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*atom*p
  have he (j : J) : (∑ k : Fin 4, fault j k) = fault j 0+fault j 1+fault j 2+fault j 3 := by
    simp [Fin.sum_univ_succ,add_assoc]
  have hv (j : J) : ((∑ k : Fin 4, fault j k) + 2*p*repeatCap) =
      (fault j 0+fault j 1+fault j 2+2*p*repeatCap)+fault j 3 := by
    rw [he]
    ring
  simp_rw [hv]
  rw [Finset.sum_congr rfl (fun j _ => mul_add ((C j).mass p)
    (fault j 0+fault j 1+fault j 2+2*p*repeatCap) (fault j 3)),Finset.sum_add_distrib]
  apply add_le_add
  · unfold total
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (add_le_add (hf j hj) le_rfl) ENNReal.toReal_nonneg
  · exact hh

end LorentzMirror.Escape.RootLate
