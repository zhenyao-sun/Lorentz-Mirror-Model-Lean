import LorentzMirror.Escape.Retention.ClippedProbePolynomialCosts
import LorentzMirror.Escape.Retention.ClippedFiniteProbeBound
import LorentzMirror.Escape.Retention.ClippedProbeHorizon

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory Topology

/-- The concrete right side of the physical finite probe estimate at
the source's integer cutoffs. -/
noncomputable def cost (d k : ℕ) (p A : ℝ) (boxes available old : ℕ) : ℝ :=
  let B := box p
  let R := selectionClock p
  let M := alignedHorizon p A
  let C := B/4
  let F := turnCap p
  let L := rowCap p
  let N := selectionCap p
  let t := freshTransverseProb d p
  let cap := p^(k+2)/(available:ℝ)
  (1/2 : ℝ)^blocks p A * Real.sqrt (2*p^(k+2)*((3*B : ℕ) : ℝ)^d*(2*d)) +
    (L : ℝ)/B +
    (M : ℝ)*(Real.exp (t*(M : ℝ))/(2 : ℝ)^(F+1) + (M : ℝ)*(1-t)^C) +
    2*((F : ℝ)*(6*((L+(F+1)*(d+2) : ℕ) : ℝ)*t)) +
    ((2 : ℝ)^(N+1) * Real.exp (-(t*(R : ℝ))/2) +
      ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^N) +
    p*((2*(F+1)*(L+2*(F+1))+1 : ℕ) : ℝ) +
    (M : ℝ)*(old : ℝ)*(2*d)*cap +
    p*((M : ℝ)*((boxes*(2*d)*(3*B)^(d-1) : ℕ) : ℝ)*(2*d)*cap)

/-- The actual right side is uniformly little-o of the square root
over all finite erased unions and all admissible previous records. -/
theorem cost_eventually_le {d k : ℕ} (hd : 3 ≤ d) (hk : k+2 = d)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ boxes available old : ℕ,
      0 < boxes → 0 < available → boxes ≤ 2*available →
      old ≤ trials p boxes*horizon p →
      cost d k p A boxes available old ≤ ε*Real.sqrt p := by
  let D := (d:ℝ)
  let δ := ε/6
  let cF := 60*(2+6*(D+2))
  let cP := 4*(2*D)^2*6^(d-1)
  have hδ : 0 < δ := by positivity
  have hd2 : 2 ≤ d := by omega
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (2:ℝ)),
    heat_cost_le d hA,turn_clock_cost_le hd2 A,straight_clock_cost_le hd2 A,
    early_selection_cost_le hd2,axis_selection_cost_le hd,
    density_log_power_small (D+4) δ hδ 0,
    density_log_power_small 2 δ hδ 26,density_log_power_small cF δ hδ 46,
    density_log_power_small 169 δ hδ 46,density_log_power_small (32*D) δ hδ 42,
    density_log_power_small cP δ hδ (16+4*(d-1))]
      with p hp hp1 hH hheat hturn hstraight hearly haxis hexp
        hinit hblock hrepeat hold' hpivot'
  change 0 < p at hp
  have hp1' : p ≤ 1 := hp1.2.le
  have hH1 : 1 ≤ logDensity p := by linarith
  intro boxes available old hboxes ha hhalf hold
  have hI := (initial_cost_le hp hH1).trans hinit
  have hB := (blocked_cost_le hd2 hp hp1' hH1).trans hblock
  have hR := (repeat_cost_le hp hp1' hH1).trans hrepeat
  have hO := (old_site_cost_le hd ha hhalf hboxes hp hp1' hH1 hold A).trans hold'
  have hP := (pivot_cost_le (by omega : 1 ≤ d) ha hhalf hp hp1' hH A).trans hpivot'
  have haxis' :
      ((k+1:ℕ):ℝ)*(1-1/((d:ℝ)-1))^(selectionCap p) ≤ D*p^2 := by
    have hd' : ((k+1:ℕ):ℝ) ≤ D := by dsimp [D]; exact_mod_cast (show k+1 ≤ d by omega)
    have hh := mul_le_mul_of_nonneg_left haxis (Nat.cast_nonneg (k+1))
    exact hh.trans (mul_le_mul_of_nonneg_right hd' (sq_nonneg p))
  have hexp' : (D+4)*p^2 ≤ δ*Real.sqrt p := by
    have he : p^2 ≤ p := by nlinarith [mul_le_mul_of_nonneg_left hp1' hp.le]
    exact (mul_le_mul_of_nonneg_left he (by dsimp [D]; positivity)).trans
      (by simpa using hexp)
  unfold cost
  dsimp only
  rw [hk]
  dsimp only [δ] at hI hB hR hO hP hexp'
  dsimp only [D] at haxis' hexp'
  nlinarith only [hheat,hturn,hstraight,hearly,haxis',hexp',hI,hB,hR,hO,hP]

/-- The coercivity constant appearing in the physical probe bound. -/
noncomputable def coercivity (d : ℕ) (κ : ℝ) : ℝ :=
  let a := (3:ℝ)^(d-1)/κ
  2+16*(d:ℝ)^2*(1+2*a)+16*(d:ℝ)*a

theorem coercivity_pos (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    0 < coercivity d κ := by unfold coercivity; positivity

/-- All numerical data needed for the actual physical estimate.
The event of admissibility depends only on dimension and arm density. -/
structure Admissible (d k : ℕ) (κ ε p : ℝ) : Prop where
  density : p ∈ Set.Ioc 0 1
  room : 0 < box p/4 ∧ selectionClock p + box p/4 ≤ box p
  pBox : 1 ≤ (box p:ℝ)*p
  blockMass : 0 < 2*blockLength p (coercivity d κ)*blocks p (coercivity d κ)
  aligned : alignedHorizon p (coercivity d κ) ≤ horizon p
  cost_bound : ∀ boxes available old : ℕ, 0 < boxes → 0 < available →
    boxes ≤ 2*available → old ≤ trials p boxes*horizon p →
    cost d k p (coercivity d κ) boxes available old ≤ ε*Real.sqrt p

theorem eventually_admissible {d k : ℕ} (hd : 3 ≤ d) (hk : k+2 = d)
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[>] 0, Admissible d k κ ε p := by
  let A := coercivity d κ
  have hA := coercivity_pos d hκ
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (max 2 (8*(31680*A+1)))),
    cost_eventually_le hd hk hA hε] with p hp hp1 hH hcost
  change 0 < p at hp
  have hH2 := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ logDensity p := by linarith
  obtain ⟨hc,hr,hb,_⟩ := room hp hp1.2.le hH2
  have hpB : 1 ≤ (box p:ℝ)*p := by
    rw [mul_comm]
    exact (one_le_pow₀ hH1).trans hb
  have hj := blockLower_bound hp hp1.2.le hA hH
  have hpos : 0 < (blocks p A:ℝ) := lt_of_lt_of_le (by positivity) hj
  have hjpos : 0 < blocks p A := by exact_mod_cast hpos
  have hq : 0 < blockLength p A := by
    by_contra! hq0
    have hh : blockLength p A = 0 := by omega
    simp [blocks,hh] at hjpos
  refine ⟨⟨hp,hp1.2.le⟩,⟨hc,hr⟩,hpB,by positivity,alignedHorizon_le hp hH1,hcost⟩

end LorentzMirror.Retention.ClippedProbeScale

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical ProbabilityTheory

open ClippedProbeScale

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Uniform small-density physical one-probe bound at the true
deterministic horizon, over the available half of the erased union. -/
theorem availableConditionalOneProbe_small_p
    {p κ ε : ℝ} {k : ℕ} (hd : 3 ≤ d) (hκ : 0 < κ)
    (scale : Admissible d k κ ε p) (origin : I → Site d)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(box p:ℤ)-1)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (hrev : ∀ a b, report.link a = some b → report.link b = some a)
    (hC : ∀ j i, box p/4+1 ≤ width j i)
    (available : Finset I) (ha : available.Nonempty) (hhalf : Fintype.card I ≤ 2*available.card)
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (velocity : I → Port d) (offset : I → Site d)
    (x : I → Fin (box p) × Fin (box p) → FlightVelocity width)
    (hx : ∀ j ∈ available, ∀ u, (x j u).1 ∈
      earlyEnvelope (lower := lower) (positive := positive) origin (box p) j 0)
    (hsite : ∀ j ∈ available, ∀ u, unionPhysicalSite (lower := lower) (positive := positive) (x j u).1 =
      probePlaneStart (axis j) (offset j) u)
    (hport : ∀ j ∈ available, ∀ u, (x j u).2 = velocity j)
    (haxis : ∀ j ∈ available, (velocity j).1 = axis j (.inr true))
    (hclip : ∀ j i, width j i ≤ 3*box p)
    (arm : report.exteriorLinks.UnionArmedRows)
    (harms : ∀ j, κ*(box p : ℝ)^(d-1)/((box p : ℝ)*p) ≤ (arm.rows j).card)
    (known : Finset (Site d)) (record : known → Matching d)
    (hpos : environmentLaw d p (probePriorEvent known record []) ≠ 0)
    (prior : I → Finset (FlightVelocity width))
    (rows : I → Finset (ClippedProbeRow (d := d) width)) (sites : I → Finset (Σ j, ClippedGrid (width j)))
    (hrows : ∀ j ∈ available, (rows j ∪ markedCanonicalRows (sites j)).card ≤ rowCap p)
    (holdRows : ∀ j ∈ available, ∀ a ∈ prior j, ClippedProbeRow.canonicalOfPort a ∈ rows j)
    (old : Finset (Σ j, ClippedGrid (width j)))
    (holdCard : old.card ≤ trials p (Fintype.card I)*horizon p) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start j u := ((x j u).1,(x j u).2.opposite)
    (∀ a : Σ j, ClippedGrid (width j), physical a ∈ known → a ∈ old) →
    (∀ j ∈ available, ∀ a : Σ j, ClippedGrid (width j), a.1 = j → ∀ hk : physical a ∈ known,
      record ⟨physical a,hk⟩ ≠ Matching.straight d → a ∈ sites j) →
    (∀ j ∈ available, ∀ a : Σ j, ClippedGrid (width j), a.1 = j → physical a ∈ known →
      ∃ u ∈ prior j, physical u.1 = physical a) →
    availablePlaneAverage available (fun j u =>
      ((ProbabilityTheory.cond (environmentLaw d p) (probePriorEvent known record []))
        {ω | frozenProbeSurvives report.exteriorLinks physical ω (horizon p) (start j u)}).toReal) ≤
      ε*Real.sqrt p := by
  intro physical start hold hmarked hprior
  let A := coercivity d κ
  have hm : 3960*A*(box p:ℝ)^3*p^2 ≤ ((blockLength p A+1:ℕ):ℝ) := by
    exact (blockLength_spec (p := p) (A := A)).trans (by exact_mod_cast Nat.le_succ _)
  have hwidth (j i) : 0 < width j i := by have := hC j i; omega
  have hfinite := report.availableConditionalOneProbe_finite_bound origin (box p) (selectionClock p)
    hface hgeom hlink hrev (by omega : 2 ≤ d) scale.density hκ scale.pBox
    (box p/4) (turnCap p) (blockLength p A) (blocks p A) (rowCap p) scale.room.1 hC
    scale.room.2 scale.blockMass available ha hhalf axis velocity offset x (selectionCap p)
    hx hsite hport haxis hwidth hclip arm harms known record hpos prior rows sites hrows holdRows
    old hm hold hmarked hprior
  have hscale := scale.cost_bound (Fintype.card I) available.card old.card
    Fintype.card_pos (Finset.card_pos.mpr ha) hhalf holdCard
  have hbound :
      availablePlaneAverage available (fun j u =>
        ((ProbabilityTheory.cond (environmentLaw d p) (probePriorEvent known record []))
          {ω | frozenProbeSurvives report.exteriorLinks physical ω (alignedHorizon p A) (start j u)}).toReal) ≤
        ε*Real.sqrt p :=
    (show _ ≤ cost d k p A (Fintype.card I) available.card old.card from hfinite).trans hscale
  refine le_trans ?_ hbound
  unfold availablePlaneAverage
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (conditionalFrozenProbeSurvival_mono_horizon report.exteriorLinks physical known record hpos scale.aligned _)
    (by positivity)

end LorentzMirror.Retention.ClippedUnionExterior
