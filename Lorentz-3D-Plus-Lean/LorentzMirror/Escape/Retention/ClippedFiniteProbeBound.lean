import LorentzMirror.Escape.Retention.ClippedUniformOneProbe
import LorentzMirror.Escape.Retention.ClippedInitialProbeCost

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory
open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators ProbabilityTheory

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Finite quantitative upper bound for one normalized physical
probe after the full preceding matching record. All its clock,
repeat, row, pivot and known-site charges have explicit bounds.
The erased union stays fixed when the available set changes,
and the plane specifications may vary by box. -/
theorem availableConditionalOneProbe_finite_bound
    (origin : I → Site d) (B R : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (hrev : ∀ a b, report.link a = some b → report.link b = some a)
    {p κ : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1) (hκ : 0 < κ) (hBp : 1 ≤ (B : ℝ)*p)
    (C F m blocks L : ℕ) (hC0 : 0 < C) (hC : ∀ j i, C+1 ≤ width j i)
    (hRC : R+C ≤ B) (hs : 0 < 2*m*blocks)
    {k : ℕ} (available : Finset I) (ha : available.Nonempty) (hhalf : Fintype.card I ≤ 2*available.card)
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (velocity : I → Port d) (offset : I → Site d)
    (x : I → Fin B × Fin B → FlightVelocity width) (N : ℕ)
    (hx : ∀ j ∈ available, ∀ u, (x j u).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ j ∈ available, ∀ u, unionPhysicalSite (lower := lower) (positive := positive) (x j u).1 =
      probePlaneStart (axis j) (offset j) u)
    (hport : ∀ j ∈ available, ∀ u, (x j u).2 = velocity j)
    (haxis : ∀ j ∈ available, (velocity j).1 = axis j (.inr true))
    (hwidth : ∀ j i, 0 < width j i) (hclip : ∀ j i, width j i ≤ 3*B)
    (arm : report.exteriorLinks.UnionArmedRows)
    (harms : ∀ j, κ*(B : ℝ)^(d-1)/((B : ℝ)*p) ≤ (arm.rows j).card)
    (known : Finset (Site d)) (record : known → Matching d)
    (hpos : environmentLaw d p (probePriorEvent known record []) ≠ 0)
    (prior : I → Finset (FlightVelocity width))
    (rows : I → Finset (ClippedProbeRow (d := d) width)) (sites : I → Finset (Σ j, ClippedGrid (width j)))
    (hrows : ∀ j ∈ available, (rows j ∪ markedCanonicalRows (sites j)).card ≤ L)
    (holdRows : ∀ j ∈ available, ∀ a ∈ prior j, ClippedProbeRow.canonicalOfPort a ∈ rows j)
    (old : Finset (Σ j, ClippedGrid (width j))) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start j u := ((x j u).1,(x j u).2.opposite)
    let M := R+2*m*blocks
    let t := freshTransverseProb d p
    let cap := p^(k+2)/(available.card : ℝ)
    let α := (3 : ℝ)^(d-1)/κ
    let A := 2+16*(d : ℝ)^2*(1+2*α)+16*(d : ℝ)*α
    3960*A*(B : ℝ)^3*p^2 ≤ ((m+1 : ℕ) : ℝ) →
    (∀ a : Σ j, ClippedGrid (width j), physical a ∈ known → a ∈ old) →
    (∀ j ∈ available, ∀ a : Σ j, ClippedGrid (width j), a.1 = j → ∀ hk : physical a ∈ known,
      record ⟨physical a,hk⟩ ≠ Matching.straight d → a ∈ sites j) →
    (∀ j ∈ available, ∀ a : Σ j, ClippedGrid (width j), a.1 = j → physical a ∈ known →
      ∃ u ∈ prior j, physical u.1 = physical a) →
    availablePlaneAverage available (fun j u =>
      (((environmentLaw d p)[|probePriorEvent known record []])
        {ω | frozenProbeSurvives report.exteriorLinks physical ω M (start j u)}).toReal) ≤
      (1/2 : ℝ)^blocks*Real.sqrt (2*p^(k+2)*((3*B : ℕ) : ℝ)^d*(2*d : ℝ)) +
      (L : ℝ)/B +
      (M : ℝ)*(Real.exp (t*(M : ℝ))/(2 : ℝ)^(F+1) + (M : ℝ)*(1-t)^C) +
      2*((F : ℝ)*(6*((L+(F+1)*(d+2) : ℕ) : ℝ)*t)) +
      ((2 : ℝ)^(N+1) * Real.exp (-(t*(R : ℝ))/2) +
        ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^N) +
      p*((2*(F+1)*(L+2*(F+1))+1 : ℕ) : ℝ) +
      (M : ℝ)*(old.card : ℝ)*(2*d : ℝ)*cap +
      p*((M : ℝ)*((Fintype.card I*(2*d)*(3*B)^(d-1) : ℕ) : ℝ)*(2*d : ℝ)*cap) := by
  intro physical start M t cap α A hscale hold hmarked hprior
  have hB : 0 < B := by omega
  have hp' : p ∈ Set.Icc 0 1 := ⟨hp.1.le,hp.2⟩
  have hsite' (j : I) (hj : j ∈ available) (u : Fin B × Fin B) :
      unionPhysicalSite (lower := lower) (positive := positive) (x j u).1 =
      offset j + probePlaneFrame (axis j) ((u.1.val : ℤ),(u.2.val : ℤ),0) :=
    hsite j hj u
  have hmain := report.availableConditionalOneProbe_le origin B R hB hface hgeom hlink hrev
    hd hp' C F (2*m*blocks) L hC0 hC hRC hs available ha axis N x hx known record hpos prior rows
    sites hrows holdRows old hold hmarked hprior
  have hselected := report.selectedAvailableMass_survival_le origin available ha hhalf (by omega : R ≤ B)
    hface hd hp hκ hBp axis velocity offset x hx hsite' hport hwidth hclip arm harms m blocks (N := N+1) hscale
  have hsurv : report.selectedAvailableWeightedPayoff p available axis (N+1) R (2*m*blocks) x (fun _ => 1) ≤
      (1/2 : ℝ)^blocks*Real.sqrt (2*p^(k+2)*((3*B : ℕ) : ℝ)^d*(2*d : ℝ)) := by
    rw [report.selectedAvailableWeightedPayoff_eq_propagate,← report.forward_mass_pairing]
    exact hselected
  have hlate := report.selectedAvailableWeighted_late_faults_le origin available (by omega : R ≤ B)
    hface hd hp hBp axis velocity offset x hx hsite' hport old M (3*B) hclip (N := N+1)
  have hinit :
      availablePlaneAverage available (fun j u =>
        if Disjoint (report.flightRowStock C (x j u)) (rows j ∪ markedCanonicalRows (sites j)) then 0 else 1) ≤
        (L : ℝ)/B := by
    unfold availablePlaneAverage
    have hav : (0 : ℝ) < available.card := by exact_mod_cast Finset.card_pos.mpr ha
    calc
      _ ≤ ∑ _ ∈ available, (1/(available.card : ℝ))*((L : ℝ)/B) := by
        refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (report.physicalInitialRowFailure_mass_le origin C (by omega) hB hface j (axis j)
          (offset j) (x j) (hx j hj) (hsite j hj)
          (fun u => (congrArg Prod.fst (hport j hj u)).trans (haxis j hj))
          (rows j ∪ markedCanonicalRows (sites j))).trans ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast hrows j hj) (by positivity)
      _ = _ := by simp [nsmul_eq_mul,← mul_assoc,hav.ne']
  linarith only [hmain,hsurv,hlate,hinit]

end LorentzMirror.Retention.ClippedUnionExterior
