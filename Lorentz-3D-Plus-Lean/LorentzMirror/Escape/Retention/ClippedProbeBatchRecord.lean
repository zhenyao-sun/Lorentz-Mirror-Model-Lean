import LorentzMirror.Escape.Retention.ClippedProbeAvailableRecord
import LorentzMirror.Escape.Retention.AdaptiveFullRecordLaw

namespace LorentzMirror.Retention.ClippedUnionExterior

open LorentzMirror.Escape.Coefficient
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

abbrev batchPhysical (a : Σ j, ClippedGrid (width j)) : Site d :=
  clippedSite (lower a.1) (positive a.1) a.2

/-- The actual live arrivals queried by a batch, up to the decision
cutoff. A dead continuation contributes no sites. -/
noncomputable def batchArrivals (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) :
    Finset (FlightVelocity width) :=
  starts.biUnion fun x => (Finset.range M).biUnion fun t =>
    ((report.clippedQueryStep (fun z => (η z).2))^[t] (some x)).elim ∅ fun a => {a}

noncomputable def batchOldSites (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) : Finset (Σ j, ClippedGrid (width j)) :=
  (report.batchArrivals η starts M).image Prod.fst

noncomputable def batchKnown (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) : Finset (Site d) :=
  (report.batchOldSites η starts M).image (batchPhysical (lower := lower) (positive := positive))

noncomputable def batchMarks (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) :
    Finset (Σ j, ClippedGrid (width j)) :=
  (report.batchOldSites η starts M).filter fun a =>
    (η (batchPhysical (lower := lower) (positive := positive) a)).1

noncomputable def batchPrior (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) (j : I) :
    Finset (FlightVelocity width) :=
  (report.batchArrivals η starts M).filter fun a => a.1.1 = j

noncomputable def batchRows (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) (j : I) :
    Finset (ClippedProbeRow width) :=
  (report.batchPrior η starts M j).image ClippedProbeRow.canonicalOfPort

noncomputable def batchMarkedIn (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) (j : I) :
    Finset (Σ j, ClippedGrid (width j)) :=
  (report.batchMarks η starts M).filter fun a => a.1 = j

noncomputable def batchAvailable (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M L : ℕ) : Finset I :=
  Finset.univ.filter fun j =>
    (report.batchRows η starts M j ∪ markedCanonicalRows (report.batchMarkedIn η starts M j)).card ≤ L

theorem mem_batchArrivals (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) (a : FlightVelocity width) :
    a ∈ report.batchArrivals η starts M ↔
      ∃ x ∈ starts, ∃ t < M, (report.clippedQueryStep (fun z => (η z).2))^[t] (some x) = some a := by
  unfold batchArrivals
  simp only [Finset.mem_biUnion,Finset.mem_range]
  refine exists_congr fun x => and_congr_right fun _ => exists_congr fun t =>
    and_congr_right fun _ => ?_
  cases (report.clippedQueryStep (fun z => (η z).2))^[t] (some x) <;> simp [eq_comm]

theorem batchOldSites_card_le (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) :
    (report.batchOldSites η starts M).card ≤ starts.card*M := by
  refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => M) fun x _ => Finset.card_biUnion_le.trans ?_).trans_eq ?_
  · refine (Finset.sum_le_sum (g := fun _ => 1) fun t _ => ?_).trans_eq (by simp)
    cases (report.clippedQueryStep (fun z => (η z).2))^[t] (some x) <;> simp
  · simp

theorem batchOld_of_known
    (hgeom : Function.Injective (batchPhysical (width := width) (lower := lower) (positive := positive)))
    (η : MarkedEnvironment d) (starts : Finset (FlightVelocity width)) (M : ℕ)
    (a : Σ j, ClippedGrid (width j))
    (ha : batchPhysical (lower := lower) (positive := positive) a ∈ report.batchKnown η starts M) :
    a ∈ report.batchOldSites η starts M := by
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp ha
  exact hgeom he ▸ hb

theorem batchPrior_of_known
    (hgeom : Function.Injective (batchPhysical (width := width) (lower := lower) (positive := positive)))
    (η : MarkedEnvironment d) (starts : Finset (FlightVelocity width)) (M : ℕ)
    (a : Σ j, ClippedGrid (width j)) (j : I) (hj : a.1 = j)
    (ha : batchPhysical (lower := lower) (positive := positive) a ∈ report.batchKnown η starts M) :
    ∃ u ∈ report.batchPrior η starts M j, u.1 = a := by
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (report.batchOld_of_known hgeom η starts M a ha)
  exact ⟨u,Finset.mem_filter.mpr ⟨hu,(congrArg Sigma.fst he).trans hj⟩,he⟩

theorem batchMarkedIn_of_nonstraight
    (hgeom : Function.Injective (batchPhysical (width := width) (lower := lower) (positive := positive)))
    (η : MarkedEnvironment d) (hblank : ∀ z, (η z).1 = false → (η z).2 = Matching.straight d)
    (starts : Finset (FlightVelocity width)) (M : ℕ)
    (a : Σ j, ClippedGrid (width j)) (j : I) (hj : a.1 = j)
    (ha : batchPhysical (lower := lower) (positive := positive) a ∈ report.batchKnown η starts M)
    (hs : (η (batchPhysical (lower := lower) (positive := positive) a)).2 ≠ Matching.straight d) :
    a ∈ report.batchMarkedIn η starts M j := by
  have hm := report.batchOld_of_known hgeom η starts M a ha
  have ht : (η (batchPhysical (lower := lower) (positive := positive) a)).1 = true := by
    cases he : (η (batchPhysical (lower := lower) (positive := positive) a)).1
    · exact (hs (hblank _ he)).elim
    · rfl
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,ht⟩,hj⟩

theorem batchState_congr_on_record
    {η ξ : MarkedEnvironment d} {starts : Finset (FlightVelocity width)} {M : ℕ}
    (he : ∀ z ∈ report.batchKnown η starts M, ξ z = η z)
    {x : FlightVelocity width} (hx : x ∈ starts) {t : ℕ} (ht : t ≤ M) :
    (report.clippedQueryStep (fun z => (ξ z).2))^[t] (some x) =
      (report.clippedQueryStep (fun z => (η z).2))^[t] (some x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
      cases ha : (report.clippedQueryStep (fun z => (η z).2))^[t] (some x) with
      | none => rfl
      | some a =>
          have hm : a ∈ report.batchArrivals η starts M :=
            (report.mem_batchArrivals η starts M a).mpr ⟨x,hx,t,by omega,ha⟩
          have hsite : (boundaryPhysicalState lower positive a).1 ∈ report.batchKnown η starts M :=
            Finset.mem_image.mpr ⟨a.1,Finset.mem_image.mpr ⟨a,hm,rfl⟩,rfl⟩
          simp only [clippedQueryStep,Option.bind_some,clippedQueryDeparture]
          rw [he _ hsite]

theorem batchArrivals_congr_on_record
    {η ξ : MarkedEnvironment d} {starts : Finset (FlightVelocity width)} {M : ℕ}
    (he : ∀ z ∈ report.batchKnown η starts M, ξ z = η z) :
    report.batchArrivals ξ starts M = report.batchArrivals η starts M := by
  ext a
  rw [report.mem_batchArrivals,report.mem_batchArrivals]
  exact exists_congr fun x => and_congr_right fun hx =>
    exists_congr fun t => and_congr_right fun ht => by
      rw [report.batchState_congr_on_record he hx ht.le]

theorem batchMarks_congr_on_record
    {η ξ : MarkedEnvironment d} {starts : Finset (FlightVelocity width)} {M : ℕ}
    (he : ∀ z ∈ report.batchKnown η starts M, ξ z = η z) :
    report.batchMarks ξ starts M = report.batchMarks η starts M := by
  have hOld := congrArg (Finset.image (fun a : FlightVelocity width => a.1))
    (report.batchArrivals_congr_on_record he)
  unfold batchMarks batchOldSites
  rw [hOld]
  ext a
  simp only [Finset.mem_filter]
  exact and_congr_right fun ha => by
    rw [he _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩)]

theorem batchAvailable_congr_on_record
    {η ξ : MarkedEnvironment d} {starts : Finset (FlightVelocity width)} {M : ℕ}
    (he : ∀ z ∈ report.batchKnown η starts M, ξ z = η z) (L : ℕ) :
    report.batchAvailable ξ starts M L = report.batchAvailable η starts M L := by
  unfold batchAvailable
  refine Finset.filter_congr fun j _ => ?_
  simp only [batchRows,batchPrior,batchMarkedIn,report.batchArrivals_congr_on_record he,
    report.batchMarks_congr_on_record he]

/-- The full data attached to the physically queried sites. -/
abbrev BatchRecord (d : ℕ) := Σ known : Finset (Site d), known → MarkedSite d

noncomputable def batchRecord (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) : BatchRecord d :=
  ⟨report.batchKnown η starts M,(report.batchKnown η starts M).restrict η⟩

theorem batchRecord_fiber (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) :
    let known := report.batchKnown η starts M
    {ξ | report.batchRecord ξ starts M = report.batchRecord η starts M} =
      known.restrict (π := fun _ => MarkedSite d) ⁻¹' {known.restrict η} := by
  intro known
  ext ξ
  change report.batchRecord ξ starts M = report.batchRecord η starts M ↔ known.restrict ξ = known.restrict η
  constructor
  · intro h
    let event (r : BatchRecord d) := r.1.restrict ξ = r.2
    have he : event (report.batchRecord ξ starts M) := rfl
    rw [h] at he
    exact he
  · intro h
    have he : ∀ z ∈ known, ξ z = η z := fun z hz => congrFun h ⟨z,hz⟩
    have hK : report.batchKnown ξ starts M = known := by
      unfold known batchKnown batchOldSites
      rw [report.batchArrivals_congr_on_record he]
    have hrestrict : HEq ((report.batchKnown ξ starts M).restrict ξ) (known.restrict ξ) := by
      rw [hK]
    exact Sigma.ext hK (hrestrict.trans (heq_of_eq h))

end LorentzMirror.Retention.ClippedUnionExterior
