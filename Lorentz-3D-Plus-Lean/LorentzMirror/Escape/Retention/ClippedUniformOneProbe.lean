import LorentzMirror.Escape.Retention.ClippedLateResidualCharge

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory
open ExteriorLinks
open scoped Classical BigOperators ProbabilityTheory

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

noncomputable def availablePlaneAverage {B : ℕ} (available : Finset I)
    (f : I → Fin B × Fin B → ℝ) : ℝ :=
  ∑ j ∈ available, (1/(available.card : ℝ)) * ∑ u, (1/(B : ℝ)^2)*f j u

private theorem availablePlaneAverage_mono {B : ℕ} (available : Finset I)
    (f g : I → Fin B × Fin B → ℝ) (h : ∀ j ∈ available, ∀ u, f j u ≤ g j u) :
    availablePlaneAverage available f ≤ availablePlaneAverage available g := by
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h j hj u) (by positivity)) (by positivity)

private theorem availablePlaneAverage_add {B : ℕ} (available : Finset I)
    (f g : I → Fin B × Fin B → ℝ) :
    availablePlaneAverage available (fun j u => f j u+g j u) =
      availablePlaneAverage available f+availablePlaneAverage available g := by
  simp [availablePlaneAverage,mul_add,Finset.sum_add_distrib]

private theorem availablePlaneAverage_const {B : ℕ} (available : Finset I) (ha : available.Nonempty)
    (hB : 0 < B) (a : ℝ) : availablePlaneAverage (B := B) available (fun _ _ => a) = a := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have ha' : (0 : ℝ) < available.card := by exact_mod_cast Finset.card_pos.mpr ha
  simp only [availablePlaneAverage,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  field_simp

/-- The one-probe upper bound after every physical first-stop
class has been paid. The normalized initial-row failure is
explicit, as are both selected late rewards. -/
theorem availableConditionalOneProbe_le
    (origin : I → Site d) (B R : ℕ) (hB : 0 < B)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (hrev : ∀ a b, report.link a = some b → report.link b = some a)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C F s L : ℕ) (hC0 : 0 < C) (hC : ∀ j i, C+1 ≤ width j i) (hRC : R+C ≤ B) (hs : 0 < s)
    {k : ℕ} (available : Finset I) (ha : available.Nonempty)
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (N : ℕ)
    (x : I → Fin B × Fin B → FlightVelocity width)
    (hx : ∀ j ∈ available, ∀ u, (x j u).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (known : Finset (Site d)) (record : known → Matching d)
    (hpos : environmentLaw d p (probePriorEvent known record []) ≠ 0)
    (prior : I → Finset (FlightVelocity width))
    (rows : I → Finset (ClippedProbeRow (d := d) width)) (sites : I → Finset (Σ j, ClippedGrid (width j)))
    (hrows : ∀ j ∈ available, (rows j ∪ markedCanonicalRows (sites j)).card ≤ L)
    (holdRows : ∀ j ∈ available, ∀ a ∈ prior j, ClippedProbeRow.canonicalOfPort a ∈ rows j)
    (old : Finset (Σ j, ClippedGrid (width j))) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start j u := ((x j u).1,(x j u).2.opposite)
    let M := R+s
    let t := freshTransverseProb d p
    (∀ a : Σ j, ClippedGrid (width j), physical a ∈ known → a ∈ old) →
    (∀ j ∈ available, ∀ a : Σ j, ClippedGrid (width j), a.1 = j → ∀ hk : physical a ∈ known,
      record ⟨physical a,hk⟩ ≠ Matching.straight d → a ∈ sites j) →
    (∀ j ∈ available, ∀ a : Σ j, ClippedGrid (width j), a.1 = j → physical a ∈ known →
      ∃ u ∈ prior j, physical u.1 = physical a) →
    availablePlaneAverage available (fun j u =>
      (((environmentLaw d p)[|probePriorEvent known record []])
        {ω | frozenProbeSurvives report.exteriorLinks physical ω M (start j u)}).toReal) ≤
    report.selectedAvailableWeightedPayoff p available axis (N+1) R s x (fun _ => 1) +
    availablePlaneAverage available (fun j u =>
      if Disjoint (report.flightRowStock C (x j u)) (rows j ∪ markedCanonicalRows (sites j)) then 0 else 1) +
    (M : ℝ)*(Real.exp (t*(M : ℝ))/(2 : ℝ)^(F+1) + (M : ℝ)*(1-t)^C) +
    2*((F : ℝ)*(6*((L+(F+1)*(d+2) : ℕ) : ℝ)*t)) +
    ((2 : ℝ)^(N+1) * Real.exp (-(t*(R : ℝ))/2) +
      ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^N) +
    p*((2*(F+1)*(L+2*(F+1))+1 : ℕ) : ℝ) +
    (∑ n ∈ Finset.range M, report.selectedAvailableWeightedPayoff p available axis (N+1) R n x
      (selectedOldSiteReward old)) +
    ∑ n ∈ Finset.range M, report.selectedAvailableWeightedPayoff p available axis (N+1) R n x
      (report.selectedPivotDepartureReward p) := by
  intro physical start M t hold hmarked hprior
  let gate j u h := physicalProbeUnsafeCost report.exteriorLinks physical (some (start j u)) known record h = 1 ∨
    report.clippedOneProbeExtra C F (N+1) R (x j u) (PlaneProbeSchedule.desiredAxes (axis j))
      known (prior j) (rows j) (sites j) h
  let K j u := probeSafeKernel (physicalProbeFreshKernel report.exteriorLinks physical p (some (start j u))) (gate j u)
  let fresh j u := probePayoff (K j u) (fun h =>
    if (physicalProbeReplay report.exteriorLinks physical (some (start j u)) h).2 ≠ none then (1 : ℝ) else 0) M []
  let residual j u := ∑ n ∈ Finset.range M, probePayoff (K j u) (fun h =>
    @ite ℝ (report.clippedOneProbeResidual (x j u) known record (prior j) h ∧
      ¬report.protectedProbeReject C F (x j u) (rows j) (sites j) h) (Classical.propDecidable _) 1 0) n []
  let fail j u := if Disjoint (report.flightRowStock C (x j u)) (rows j ∪ markedCanonicalRows (sites j))
    then (0 : ℝ) else 1
  let clocks := (M : ℝ)*(Real.exp (t*(M : ℝ))/(2 : ℝ)^(F+1) + (M : ℝ)*(1-t)^C)
  let blocked := 2*((F : ℝ)*(6*((L+(F+1)*(d+2) : ℕ) : ℝ)*t))
  let selection := (2 : ℝ)^(N+1) * Real.exp (-(t*(R : ℝ))/2) +
    ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^N
  let repeats := p*((2*(F+1)*(L+2*(F+1))+1 : ℕ) : ℝ)
  let regular := clocks+blocked+selection+repeats
  have ht := PlaneProbeSchedule.transverseProb_mem hd hp
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have haxis : 0 ≤ 1-1/((d : ℝ)-1) := by
    have hh : 1/((d : ℝ)-1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hregular : 0 ≤ regular := by
    have ht₀ : 0 ≤ t := ht.1
    have ht₁ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    have hp₀ := hp.1
    dsimp [regular,clocks,blocked,selection,repeats]
    positivity
  have hK (j u h b) : 0 ≤ K j u h b := by
    unfold K probeSafeKernel
    split
    · exact le_rfl
    · exact physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp _ h b
  have hnon (j u) (r : List (Port d) → ℝ) (hr : ∀ h, 0 ≤ r h) (n : ℕ) (h) :
      0 ≤ probePayoff (K j u) r n h := by
    induction n generalizing h with
    | zero => exact hr h
    | succ n ih => exact Finset.sum_nonneg fun b _ => mul_nonneg (hK _ _ _ _) (ih _)
  have hpoint := fun (j : I) (hj : j ∈ available) (u : Fin B × Fin B) =>
    show (((environmentLaw d p)[|probePriorEvent known record []])
      {ω | frozenProbeSurvives report.exteriorLinks physical ω M (start j u)}).toReal ≤
      fresh j u+fail j u+regular+residual j u from by
    by_cases hinit : Disjoint (report.flightRowStock C (x j u)) (rows j ∪ markedCanonicalRows (sites j))
    · have hf := report.clippedConditionalOneProbe_le hgeom hlink hrev hd hp C F M hC0 hC origin B hface j (x j u)
        (hx j hj u) (PlaneProbeSchedule.desiredAxes (axis j)) N R (by omega) known record hpos (prior j)
        (rows j) (sites j) (holdRows j hj) hinit
      have hL : (rows j).card ≤ L := (Finset.card_le_card Finset.subset_union_left).trans (hrows j hj)
      have hb : 2*((F : ℝ)*(6*((((rows j ∪ markedCanonicalRows (sites j)).card)+(F+1)*(d+2) : ℕ) : ℝ)*t)) ≤ blocked := by
        have ht₀ : 0 ≤ t := ht.1
        unfold blocked
        gcongr
        exact hrows j hj
      have hr : p*((2*(F+1)*((rows j).card+2*(F+1))+1 : ℕ) : ℝ) ≤ repeats := by
        have hp₀ := hp.1
        unfold repeats
        gcongr
      change _ ≤ fresh j u + clocks + _ + selection + _ + residual j u at hf
      simp only [fail,hinit,ite_true,add_zero]
      unfold regular
      linarith only [hf,hb,hr]
    · haveI := cond_isProbabilityMeasure hpos
      have hf : (((environmentLaw d p)[|probePriorEvent known record []])
          {ω | frozenProbeSurvives report.exteriorLinks physical ω M (start j u)}).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      have h₁ : 0 ≤ fresh j u := hnon _ _ _ (fun h => by split <;> norm_num) _ _
      have h₂ : 0 ≤ residual j u :=
        Finset.sum_nonneg fun n _ => hnon _ _ _ (fun h => by split <;> norm_num) n []
      rw [show fail j u = 1 by unfold fail; rw [ite_eq_right hinit]]
      linarith only [hf,h₁,h₂,hregular]
  have hweighted := availablePlaneAverage_mono available _ _ hpoint
  simp only [availablePlaneAverage_add,availablePlaneAverage_const available ha hB] at hweighted
  have hfresh := report.clippedOneProbe_fresh_surviving_mixture_le hp C F (N+1) R s hs
    available axis x known record prior rows sites
  have hres := report.clippedOneProbeResidual_available_le origin B R hface hgeom hlink C F M hC hRC
    hp available axis (N+1) x hx known record prior rows sites old hold hmarked hprior
  change availablePlaneAverage available fresh ≤ _ at hfresh
  change availablePlaneAverage available residual ≤ _ at hres
  change _ ≤ _ + availablePlaneAverage available fail + clocks + blocked + selection + repeats + _ + _
  linarith only [hweighted,hfresh,hres,show regular = clocks+blocked+selection+repeats from rfl]

end LorentzMirror.Retention.ClippedUnionExterior
