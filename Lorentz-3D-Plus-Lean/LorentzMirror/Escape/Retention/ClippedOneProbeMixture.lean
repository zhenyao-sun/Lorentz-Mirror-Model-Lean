import LorentzMirror.Escape.Retention.ClippedAvailablePlaneMass
import LorentzMirror.Escape.Retention.ClippedOneProbeComparison

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- The exact one-probe stop uses its single live selection gate,
so its fresh surviving term passes the actual early clock test. -/
theorem clippedOneProbeStop_rejects_selection {k : ℕ}
    (C F N R : ℕ) (x : FlightVelocity width) (desired : Fin (k+1) ↪ Fin d)
    (known : Finset (Site d)) (prior : Finset (FlightVelocity width))
    (rows : Finset (ClippedProbeRow (d := d) width)) (sites : Finset (Σ j, ClippedGrid (width j)))
    (u : ProbeWords d R) (hbad : ¬selectedProbeWord x.2 u.ports N desired)
    (hlive : report.exteriorLinks.wordArrival u.ports x ≠ none) :
    report.clippedOneProbeExtra C F N R x desired known prior rows sites u.ports.reverse := by
  let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
  have hs : (physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) u.ports.reverse).2 ≠ none := by
    intro he
    have hr := (report.comparisonReplay_eq_wordVisits physical x u.ports.reverse).1
    rw [he,List.reverse_reverse,Option.map_none] at hr
    exact hlive hr.symm
  refine Or.inl (Or.inr (Or.inr ?_))
  simp [clippedSelectionReward,physical,hbad,hs]

/-- Normalize the surviving term in the stopped physical
one-probe comparison over the available subset. The frozen
record can choose a different known-region list in each starting
box, and the probe's plane specifications can vary independently. -/
theorem clippedOneProbe_fresh_surviving_mixture_le {k B : ℕ}
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (C F N R s : ℕ) (hs : 0 < s)
    (available : Finset I) (axis : I → Fin k ⊕ Bool ≃ Fin d)
    (x : I → Fin B × Fin B → FlightVelocity width)
    (known : Finset (Site d)) (record : known → Matching d)
    (prior : I → Finset (FlightVelocity width))
    (rows : I → Finset (ClippedProbeRow (d := d) width))
    (sites : I → Finset (Σ j, ClippedGrid (width j))) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start j u := some ((x j u).1,(x j u).2.opposite)
    let stop j u h := physicalProbeUnsafeCost report.exteriorLinks physical (start j u) known record h = 1 ∨
      report.clippedOneProbeExtra C F N R (x j u) (desiredAxes (axis j)) known
        (prior j) (rows j) (sites j) h
    (∑ j ∈ available, (1/(available.card : ℝ)) * ∑ u, (1/(B : ℝ)^2) *
      probePayoff (probeSafeKernel (physicalProbeFreshKernel report.exteriorLinks physical
        p (start j u)) (stop j u))
        (fun h => if (physicalProbeReplay report.exteriorLinks physical (start j u) h).2 ≠ none
          then (1 : ℝ) else 0) (R+s) []) ≤
    report.selectedAvailableWeightedPayoff p available axis N R s x (fun _ => 1) := by
  intro physical start stop
  apply report.comparisonSelectedSurvivors_available_le physical hp available axis x N R s hs stop
  intro j hj u w hw hlive
  exact Or.inr (report.clippedOneProbeStop_rejects_selection C F N R (x j u)
    (desiredAxes (axis j)) known (prior j) (rows j) (sites j) w hw hlive)


/-- The residual of the actual comparison has only two late sources
once a rejected protected record has been charged separately:
the current disclosed site, or the prior paid pivot departure. -/
theorem clippedOneProbeResidual_late_source
    (origin : I → Site d) (B R : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (C F : ℕ) (hC : ∀ j i, C+1 ≤ width j i) (hRC : R+C ≤ B)
    (j : I) (x : FlightVelocity width) (h : List (Port d))
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    {p : ℝ} (hpos : 0 < report.exteriorLinks.wordPayoff p (fun _ => 1) h.reverse x)
    (known : Finset (Site d)) (record : known → Matching d)
    (prior : Finset (FlightVelocity width))
    (rows : Finset (ClippedProbeRow (d := d) width)) (sites : Finset (Σ j, ClippedGrid (width j)))
    (hsafe : ¬report.protectedProbeReject C F x rows sites h)
    (hresid : report.clippedOneProbeResidual x known record prior h) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    (∀ a : Σ j, ClippedGrid (width j), a.1 = j → ∀ hk : physical a ∈ known,
      record ⟨physical a,hk⟩ ≠ Matching.straight d → a ∈ sites) →
    (∀ a : Σ j, ClippedGrid (width j), a.1 = j → physical a ∈ known →
      ∃ u ∈ prior, physical u.1 = physical a) →
    (∃ y, report.exteriorLinks.wordArrival h.reverse x = some y ∧ R < h.length ∧ physical y.1 ∈ known) ∨
    ∃ r : FirstFlightReport width, ∃ pfx suffix,
      h.reverse = pfx++r.departure::suffix ∧
      report.exteriorLinks.wordArrival pfx x = some r.arrival ∧
      R ≤ pfx.length ∧ r.departure.1 ≠ r.arrival.2.1 ∧ report.transversePivot r.arrival.1 := by
  intro physical hmarked hprior
  let replay := physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h
  have hre := (report.comparisonReplay_eq_wordVisits physical x h).1
  have hlive : ∃ y, report.exteriorLinks.wordArrival h.reverse x = some y := by
    cases ha : replay.2 with
    | none =>
        rcases hresid with hbad | ⟨a,hm,_,_⟩
        · change replay.2.elim 0 (fun a => if unsafeProbeSite known record replay.1
            (physical a.1) then 1 else 0) = (1 : ℝ) at hbad
          simp [ha] at hbad
        · change replay.2 = some a at hm
          rw [ha] at hm
          contradiction
    | some a =>
        change replay.2.map _ = _ at hre
        rw [ha,Option.map_some] at hre
        exact ⟨_,hre.symm⟩
  obtain ⟨y,hy⟩ := hlive
  have hpro : ∃ complete f, f ≤ F+1 ∧ report.TurnProtectedTape C rows sites none x h.reverse y complete f := by
    by_contra hn
    exact hsafe ⟨y,hy,hn⟩
  obtain ⟨complete,f,hf,htape⟩ := hpro
  have hcurrent (a : FlightVelocity width) (ha : replay.2 = some a) :
      y = (a.1,a.2.opposite) := by
    change replay.2.map _ = _ at hre
    rw [ha,Option.map_some,hy] at hre
    exact (Option.some.inj hre).symm
  rcases hresid with hbad | ⟨a,ha,hk,hmissing⟩
  · change replay.2.elim 0 (fun a => if unsafeProbeSite known record replay.1
      (physical a.1) then 1 else 0) = (1 : ℝ) at hbad
    cases ha : replay.2 with
    | none => simp [ha] at hbad
    | some a =>
        have he := hcurrent a ha
        have hsite : physical a.1 = physical y.1 := by rw [he]
        simp only [ha,Option.elim_some,hsite] at hbad
        have hup : unsafeProbeSite known record replay.1 (physical y.1) := by
          by_contra! hu
          simp [hu] at hbad
        have hh := report.protectedUnsafePin_late_source origin B R hface hgeom hlink hC hRC j
          (h := h) hx htape hpos known record hmarked hup
        rcases hh with ⟨hl,hk⟩ | ⟨r,hr,pfx,suffix,hw,hp,hl,ht,hpivot⟩
        · exact Or.inl ⟨y,hy,hl,hk⟩
        · exact Or.inr ⟨r,pfx,suffix,hw,hp,hl,ht,hpivot⟩
  · have he := hcurrent a ha
    have hsite : physical a.1 = physical y.1 := by rw [he]
    change physical a.1 ∈ known at hk
    change ¬∃ u ∈ prior, physical u.1 = physical a.1 at hmissing
    rw [hsite] at hk hmissing
    have hlate := report.uncoveredOldQuery_is_late origin B R (by omega)
      hface j x y h.reverse hx hy known prior hprior hk hmissing
    exact Or.inl ⟨y,hy,by simpa using hlate,hk⟩

end LorentzMirror.Retention.ClippedUnionExterior
