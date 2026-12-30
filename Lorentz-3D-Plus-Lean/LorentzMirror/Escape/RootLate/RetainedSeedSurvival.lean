import LorentzMirror.Escape.RootLate.PhysicalFreshContinuation
import LorentzMirror.Escape.RootLate.FrozenSurvivalMass

open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ} {J E : Type*}

private theorem propagateMass_scale_iterate [Fintype E]
    (K : E → E → ℝ) (m : E → ℝ) (a : ℝ) (n : ℕ) (x : E) :
    (propagateMass K)^[n] (fun y => a*m y) x = a*(propagateMass K)^[n] m x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change (∑ y, (propagateMass K)^[n] (fun z => a*m z) y * K y x) =
      a * ∑ y, (propagateMass K)^[n] m y * K y x
    simp_rw [ih,mul_assoc,Finset.mul_sum]

/-- Apply retained-arm fresh decay to the actual frozen survivor event
of a disjoint collection of successful seed cylinders. The coefficient
on the right multiplies the joint successful-seed mass. -/
theorem retainedSeedSurvival_le (seeds : Finset J) (hd : 2 ≤ d) (hB : 0 < B)
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (j : Fin d) (arms : Finset (Row hB j))
    (hkill : ∀ r ∈ arms, (gridExteriorLinks low forward ω keep).move
      (rowPoint hB j ((routedPhysicalGrid hB low forward ω keep hkeep).order j) r ⟨B-1,by omega⟩,
        ((routedPhysicalGrid hB low forward ω keep hkeep).port j).opposite) = none)
    {p α κ S H : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hκ : 0 < κ) (hS : 0 ≤ S)
    (hH : 1024*rootResolventConstant d κ+2 ≤ H)
    (hm : 1 ≤ p*B) (hm' : p*B ≤ 2*H^4) (hcoverage : κ/(p*B) ≤ α)
    (hground : α * Fintype.card (Grid d B) ≤ (RoutedRows.groundSites hB j arms).card)
    (cap turnCap repeatCap rowsCap : ℕ) (hcap : cap+1 < B)
    (s : J → RootFlightTape (gridRegion low forward B))
    (C : J → DepartureCylinder d) (retired : J → Finset (ProbeLine d))
    (hpair : Pairwise fun i j : ↥seeds => Disjoint (C i.val).event (C j.val).event) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let U := rowsCap+(2+d)*turnCap+2
    let n := ⌈H^14/p⌉₊
    let total := ∑ i ∈ seeds, (C i).mass p
    let mass := fun x => ∑ i ∈ seeds, if (s i).arrival = x then (C i).mass p else 0
    U*U*Fintype.card (Port d)+1 ≤ repeatCap →
    (∀ i ∈ seeds, (s i).lastTurn = none ∧ (s i).elapsed = 0 ∧ (s i).turns = 0 ∧
      (s i).rows.card ≤ rowsCap ∧ TapeReportInvariant L cap (s i) (C i) ∧
      TapeIncidenceInvariant L cap (s i) (retired i) ∧ TapeBlankWitness (s i) (C i)) →
    0 < total → (∀ x, mass x ≤ S*total*p^d) →
    (Coefficient.markedEnvironmentLaw d p
      (⋃ i : ↥seeds, frozenSurvivalEvent Subtype.val L (s i.val).arrival (C i.val) n [])).toReal ≤
      total * ((1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d)) +
        ((n:ℝ)+1)*(1-p/2)^(cap+1)+(1+p)^n/(2:ℝ)^(turnCap+1) +
        6*((turnCap:ℝ)+1)*(U:ℝ)*p+2*p*repeatCap+
        n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*S*p^(d+1)) := by
  intro L U n total mass hrepeat hs ht hatom
  rw [frozenSurvivalEvent_vectors_mass seeds Subtype.val L (fun i => (s i).arrival) C p n hpair]
  have hq := quantitativeSeedContinuation seeds low forward ω keep hkeep cap turnCap repeatCap rowsCap
    hcap s C retired hd ⟨hp.1.le,hp.2⟩ n (S*total*p^d) (mul_nonneg (mul_nonneg hS ht.le) (pow_nonneg hp.1.le _)) hrepeat hs hatom
  let m := fun x => mass x / total
  have hm0 (x) : 0 ≤ mass x := by
    unfold mass
    exact Finset.sum_nonneg fun i _ => by split <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  have htotal : ∑ x, mass x = total := by
    unfold mass total
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (s i).arrival]
    · rw [if_pos rfl]
    · intro y _ hne
      rw [if_neg hne.symm]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  have hmt : ∑ x, m x ≤ 1 := by
    unfold m
    rw [← Finset.sum_div,htotal,div_self ht.ne']
  have hm'atom (x) : 0 ≤ m x ∧ m x ≤ S*p^d := by
    refine ⟨div_nonneg (hm0 _) ht.le,(div_le_iff₀ ht).mpr ?_⟩
    exact (hatom x).trans_eq (by ring)
  have hdec := physical_postSeed_fresh_bound hd hB low forward ω keep hkeep j arms hkill hp hα hκ hS hH
    hm hm' hcoverage hground m hm'atom hmt
  have he : mass = fun x => total*m x := by
    funext x
    unfold m
    field_simp
  have hdec' : (∑ y, (propagateMass (L.kernel p))^[n] mass y) ≤
      total*((1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d))) := by
    rw [he]
    simp_rw [propagateMass_scale_iterate,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hdec ht.le
  apply hq.trans
  refine (add_le_add (add_le_add hdec' le_rfl) le_rfl).trans_eq ?_
  rw [pow_succ]
  ring

/-- Opening a successful seed adds only the lines through its new
turns and the old marked points. The size bound is uniform over all
admissible length vectors. -/
theorem actualSeedTape_rows_card {region : Finset (Site d)}
    (axis : Fin d ≃ Fin d) (x : Site d) (forward : Fin d → Bool)
    (len : Fin d → ℕ) (h : ∀ j, 0 < len j) (L : ExteriorLinks ↥region d)
    (start arrival : GridState region) (η : MarkedEnvironment d) (N : ℕ) :
    (seededTape axis x forward len h L start (linkedAnswer L start η) N arrival
      (linkedUsedRows L start η N)).rows.card ≤
      (linkedUsedRows L start η N).card+((linkedKnownMarks L start η N).card+d+1)*d := by
  let Z := linkedKnownMarks L start η N ∪ trialMarkedSites axis x forward len h
  have hZ : Z.card ≤ (linkedKnownMarks L start η N).card+d+1 := by
    have hh := Finset.card_union_le (linkedKnownMarks L start η N) (trialMarkedSites axis x forward len h)
    rw [trialMarkedSites_card] at hh
    exact hh.trans_eq (Nat.add_assoc _ _ _).symm
  change (linkedUsedRows L start η N ∪ ((linkedReportMarks L start (linkedAnswer L start η) N ∪
    trialMarkedSites axis x forward len h).biUnion linesThrough)).card ≤ _
  rw [linkedReportMarks_eq_knownMarks]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  have hcols : (Z.biUnion linesThrough).card ≤ Z.card*d := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ Z, d := Finset.sum_le_sum fun z _ => linesThrough_card z
      _ = _ := by simp [Nat.mul_comm]
  exact hcols.trans (Nat.mul_le_mul_right d hZ)

end LorentzMirror.Escape.RootLate
