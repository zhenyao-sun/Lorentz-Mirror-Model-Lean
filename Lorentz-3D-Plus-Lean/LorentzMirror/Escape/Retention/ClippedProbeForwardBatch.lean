import LorentzMirror.Escape.Retention.ClippedProbeBatchIntegral

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical ProbabilityTheory ENNReal BigOperators

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

abbrev BatchAction (I : Type*) (p : ℝ) := I × (Fin (box p) × Fin (box p))

variable {p κ : ℝ} {k : ℕ} (geom : BatchGeometry report k p κ)

theorem batchKnown_mono (η : MarkedEnvironment d)
    {s t : Finset (FlightVelocity width)} (h : s ⊆ t) (M : ℕ) :
    report.batchKnown η s M ⊆ report.batchKnown η t M := by
  apply Finset.image_subset_image
  apply Finset.image_subset_image
  intro a ha
  obtain ⟨x,hx,n,hn,he⟩ := (report.mem_batchArrivals η s M a).mp ha
  exact (report.mem_batchArrivals η t M a).mpr ⟨x,h hx,n,hn,he⟩

theorem batchKnown_subset_inside (η : MarkedEnvironment d)
    (s : Finset (FlightVelocity width)) (M : ℕ) :
    report.batchKnown η s M ⊆ clippedUnionInteriorFinset (width := width) lower positive :=
  Finset.image_subset_image (Finset.subset_univ _)

/-- The physical batch uses only the finite erased interior. This
also gives measurability for the weighted iteration. -/
theorem measurable_of_interior_congr {Y : Type*} [MeasurableSpace Y]
    (f : MarkedEnvironment d → Y)
    (h : ∀ η ξ, (∀ x ∈ clippedUnionInteriorFinset (width := width) lower positive, η x = ξ x) → f η = f ξ) :
    Measurable f := by
  let inside := clippedUnionInteriorFinset (width := width) lower positive
  let extend (v : inside → MarkedSite d) (x : Site d) : MarkedSite d :=
    if hx : x ∈ inside then v ⟨x,hx⟩ else (false,Matching.straight d)
  have he : f = (f ∘ extend) ∘ inside.restrict := by
    funext η
    refine h η _ fun x hx => ?_
    have hx' : x ∈ inside := hx
    simp [extend,hx',Finset.restrict_def]
  rw [he]
  exact Measurable.of_discrete.comp inside.measurable_restrict

/-- One successful non-aborted transition of the normalized physical
experiment, with the starting box and starting plane site specified. -/
noncomputable def batchStepWeight (η : MarkedEnvironment d)
    (s : Finset (FlightVelocity width)) (a : BatchAction I p) : ℝ≥0∞ :=
  let M := horizon p
  let A := report.batchAvailable η s M (rowCap p)
  if a.1 ∈ A ∧ (report.batchMarks η s M).card < abortThreshold p (Fintype.card I) ∧
      (report.clippedQueryStep (fun z => (η z).2))^[M] (some (geom.start a.1 a.2)) ≠ none then
    (A.card:ℝ≥0∞)⁻¹ * ((box p:ℝ≥0∞)^2)⁻¹
  else 0

/-- The actual forward weight of surviving non-aborted batches whose
set of starting states is the specified finite set. Repeated starts
are deduplicated in the deterministic record only, never in the mass. -/
noncomputable def batchForward (η : MarkedEnvironment d) :
    ℕ → Finset (FlightVelocity width) → ℝ≥0∞
  | 0, s => if s = ∅ then 1 else 0
  | n+1, s => ∑ prev : Finset (FlightVelocity width), ∑ a : BatchAction I p,
      if insert (geom.start a.1 a.2) prev = s then
        batchForward η n prev * report.batchStepWeight geom η prev a else 0

theorem batchStepWeight_congr {η ξ : MarkedEnvironment d} {s t : Finset (FlightVelocity width)}
    (h : ∀ z ∈ report.batchKnown η t (horizon p), ξ z = η z)
    (hst : s ⊆ t) (a : BatchAction I p) (ha : geom.start a.1 a.2 ∈ t) :
    report.batchStepWeight geom ξ s a = report.batchStepWeight geom η s a := by
  have hs z (hz : z ∈ report.batchKnown η s (horizon p)) :=
    h z (report.batchKnown_mono η hst _ hz)
  unfold batchStepWeight
  simp only [report.batchAvailable_congr_on_record hs,report.batchMarks_congr_on_record hs,
    report.batchState_congr_on_record h ha (le_refl _)]

theorem batchForward_congr {η ξ : MarkedEnvironment d} (n : ℕ)
    (s : Finset (FlightVelocity width))
    (he : ∀ z ∈ report.batchKnown η s (horizon p), ξ z = η z) :
    report.batchForward geom ξ n s = report.batchForward geom η n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      unfold batchForward
      apply Finset.sum_congr rfl
      intro prev _
      apply Finset.sum_congr rfl
      intro a _
      split
      · rename_i hs
        have hsub : prev ⊆ s := by rw [← hs]; exact Finset.subset_insert _ _
        have ha : geom.start a.1 a.2 ∈ s := by rw [← hs]; exact Finset.mem_insert_self _ _
        rw [ih prev (fun z hz => he z (report.batchKnown_mono η hsub _ hz)),
          report.batchStepWeight_congr geom he hsub a ha]
      · rfl

theorem batchForward_support (η : MarkedEnvironment d) (n : ℕ)
    (s : Finset (FlightVelocity width)) (hs : report.batchForward geom η n s ≠ 0) :
    s.card ≤ n ∧ ∀ x ∈ s, (report.clippedQueryStep (fun z => (η z).2))^[horizon p] (some x) ≠ none := by
  induction n generalizing s with
  | zero =>
      have he : s = ∅ := by
        by_contra hn
        exact hs (by simp [batchForward,hn])
      simp [he]
  | succ n ih =>
      have hex : ∃ prev : Finset (FlightVelocity width), ∃ a : BatchAction I p,
          insert (geom.start a.1 a.2) prev = s ∧ report.batchForward geom η n prev ≠ 0 ∧
            report.batchStepWeight geom η prev a ≠ 0 := by
        by_contra! hn
        apply hs
        unfold batchForward
        apply Finset.sum_eq_zero
        intro prev _
        apply Finset.sum_eq_zero
        intro a _
        by_cases he : insert (geom.start a.1 a.2) prev = s
        · rw [ite_eq_left he]
          by_cases hprev : report.batchForward geom η n prev = 0
          · rw [hprev,zero_mul]
          · rw [hn prev a he hprev,mul_zero]
        · rw [ite_eq_right he]
      obtain ⟨prev,a,he,hprev,hstep⟩ := hex
      obtain ⟨hcard,hlive⟩ := ih prev hprev
      rw [← he]
      refine ⟨(Finset.card_insert_le _ _).trans (by omega),?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        by_contra! hdead
        exact hstep (by simp [batchStepWeight,hdead])
      · exact hlive x hx

theorem batchStepWeight_measurable (s : Finset (FlightVelocity width)) (a : BatchAction I p) :
    Measurable (fun η => report.batchStepWeight geom η s a) := by
  apply measurable_of_interior_congr (width := width) (lower := lower) (positive := positive)
  intro η ξ h
  let t := insert (geom.start a.1 a.2) s
  exact (report.batchStepWeight_congr geom
    (fun z hz => (h z (report.batchKnown_subset_inside η t _ hz)).symm)
    (Finset.subset_insert _ _) a (Finset.mem_insert_self _ _)).symm

theorem batchForward_measurable (n : ℕ) (s : Finset (FlightVelocity width)) :
    Measurable (fun η => report.batchForward geom η n s) := by
  apply measurable_of_interior_congr (width := width) (lower := lower) (positive := positive)
  intro η ξ h
  exact (report.batchForward_congr geom n s
    (fun z hz => (h z (report.batchKnown_subset_inside η s _ hz)).symm)).symm

theorem batchForward_sum_succ (η : MarkedEnvironment d) (n : ℕ) :
    (∑ s : Finset (FlightVelocity width), report.batchForward geom η (n+1) s) =
      ∑ prev : Finset (FlightVelocity width), report.batchForward geom η n prev *
        ∑ a : BatchAction I p, report.batchStepWeight geom η prev a := by
  simp only [batchForward]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun prev _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [eq_comm]

end LorentzMirror.Retention.ClippedUnionExterior
