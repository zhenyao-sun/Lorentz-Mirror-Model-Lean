import LorentzMirror.Homogenization.PhysicalChartPrefixMean
import LorentzMirror.Homogenization.GreenExitPrefix
import LorentzMirror.Moments.DirectedReach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (K : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ K → flags x = true)

local notation "C" => V.exposureCompression ω s K flags hblank
local notation "O" => V.orientationFromSigns ω K s
local notation "J" => V.exposureJumpLabelEquiv ω s K flags hblank hcore
local notation "H" => (ArrowGraph.supportGraph (ArrowGraph.ReportCompression.graph (C)))
local notation "N" => V.directed ω K (O)

/-- At each retained physical interior site, the supported compressed
posterior contains its exact outgoing row. -/
noncomputable def physicalOccupiedSite (x : V.Interior ω K) : (C).graph.OccupiedSite :=
  ⟨physicalInteriorSite V ω K x, fun he => by
    obtain ⟨t,h⟩ := V.physicalOrientation_reachesSink ω K s x
    rcases h.cases_head with heq | ⟨v, ⟨e,het,_⟩, _⟩
    · cases heq
    · apply he ((J).symm e)
      have htail := exposure_label_physicalTail V ω s K flags hblank hcore ((J).symm e)
      rw [Equiv.apply_symm_apply] at htail
      exact htail.symm.trans (congrArg
        (fun u => (DirectedNetwork.interiorOption u).map (physicalInteriorSite V ω K)) het)⟩

private theorem labelledTail_at_physical (x : V.Interior ω K) (e : (C).Label) :
    (labelledNetwork (H)).tail e = .inl (physicalOccupiedSite V ω s K flags hblank hcore x) ↔
      (N).tail ((J) e) = .inl x := by
  rw [labelledNetwork_tail_inl, (C).graph.support_tail_iff]
  rw [← exposure_label_physicalTail V ω s K flags hblank hcore e]
  change (DirectedNetwork.interiorOption ((N).tail ((J) e))).map (physicalInteriorSite V ω K) =
      some (physicalInteriorSite V ω K x) ↔ _
  cases h : (N).tail ((J) e) with
  | inl y =>
    change some (physicalInteriorSite V ω K y) = some (physicalInteriorSite V ω K x) ↔
      Sum.inl y = Sum.inl x
    simp only [Option.some.injEq,Sum.inl.injEq,(physicalInteriorSite_injective V ω K).eq_iff]
  | inr t => simp [DirectedNetwork.interiorOption]

private theorem labelledHead_at_physical (e : (C).Label) :
    (labelledNetwork (H)).head e =
      match (N).head ((J) e) with
      | .inl x => .inl (physicalOccupiedSite V ω s K flags hblank hcore x)
      | .inr _ => .inr (e,true) := by
  have hh := exposure_label_physicalHead V ω s K flags hblank hcore e
  change (DirectedNetwork.interiorOption ((N).head ((J) e))).map
    (physicalInteriorSite V ω K) = (C).graph.head e at hh
  cases h : (N).head ((J) e) with
  | inl x =>
    change (labelledNetwork (H)).head e = .inl (physicalOccupiedSite V ω s K flags hblank hcore x)
    rw [labelledNetwork_head_inl,(C).graph.support_head_iff]
    rw [h] at hh
    exact hh.symm
  | inr t =>
    change (labelledNetwork (H)).head e = .inr (e,true)
    apply (labelledNetwork_head_inr e e).mpr
    rw [h] at hh
    refine ⟨rfl, ?_⟩
    cases he : (H).head e with
    | none => rfl
    | some v => exact (Option.some_ne_none _ ((((C).graph.support_head_iff e v).mp he).symm.trans hh.symm)).elim

/-- The real boundary value on a compressed sink reads the actual named
terminal of its corresponding physical arrow. -/
noncomputable def physicalLabelPayoff (f : State d → ℝ) (e : (C).Label) : ℝ :=
  (physicalArrowEnd V ω K (O) ((J) e)).elim (fun _ => 0) f

/-- Every finite exit prefix agrees on the actual physical network and
on the labelled support graph used for the finite posterior Green
function. Parallel outgoing arrows keep their labels. -/
theorem labelledExitPrefix_eq_physical (f : State d → ℝ) (n : ℕ) (x : V.Interior ω K) :
    (labelledNetwork (H)).exitPrefix
      (labelledBoundary (physicalLabelPayoff V ω s K flags hblank hcore f)) n
      (physicalOccupiedSite V ω s K flags hblank hcore x) =
    (N).exitPrefix (fun t => f t.val.state) n x := by
  let q := physicalLabelPayoff V ω s K flags hblank hcore f
  let L := labelledNetwork (H)
  let X := physicalOccupiedSite V ω s K flags hblank hcore
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change L.exitPrefix (labelledBoundary q) (n+1) (X x) =
      (N).exitPrefix (fun t => f t.val.state) (n+1) x
    simp only [DirectedNetwork.exitPrefix,DirectedNetwork.outAverage,
      DirectedNetwork.outDegree,DirectedNetwork.outFlux]
    rw [← (J).sum_comp (fun e => if (N).tail e = .inl x then (1 : ℝ) else 0),
      ← (J).sum_comp (fun e => if (N).tail e = .inl x then
        DirectedNetwork.potential ((N).exitPrefix (fun t => f t.val.state) n)
          (fun t => f t.val.state) ((N).head e) else 0)]
    simp only [L,X,labelledTail_at_physical V ω s K flags hblank hcore]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [labelledHead_at_physical V ω s K flags hblank hcore]
    by_cases ht : (N).tail ((J) e) = .inl x
    · simp only [ht,ite_true]
      cases hh : (N).head ((J) e) with
      | inl y => exact ih y
      | inr t =>
        have he := physicalArrowEnd_represents V ω K (O) ((J) e)
        rw [hh] at he
        change q e = f t.val.state
        unfold q physicalLabelPayoff
        rw [he]
        rfl
    · simp [ht]

/-- The expected real or imaginary component of the stopped common-coin
walk at an occupied chart head is the exact labelled Green payoff. -/
theorem chartExitPayoff_component_integral_eq_green
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (L : ℂ → ℝ) (hLm : Measurable L) (hLz : L 0 = 0) (hL : ∀ z, ‖L z‖ ≤ ‖z‖)
    (P : (C).graph.AcyclicAssignments) (x : V.Interior ω K) (q : Port d) :
    (∫ coins, L (chartExitPayoff (physicalPortWalkChart V ω K (O))
      (.inl (x.val.val,q)) f coins) ∂walkCoinLaw d) =
      labelledGreenPayoff (G := H) (physicalLabelPayoff V ω s K flags hblank hcore
        (fun t => L (f t))) (physicalOccupiedSite V ω s K flags hblank hcore x) := by
  let A := physicalPortWalkChart V ω K (O)
  let a : PhysicalDart d := .inl (x.val.val,q)
  let hs := V.physicalOrientation_reachesSink ω K s
  have hlim : Tendsto (fun n => ∫ coins, L (chartExitPrefix A a f n coins) ∂walkCoinLaw d)
      atTop (𝓝 (∫ coins, L (chartExitPayoff A a f coins) ∂walkCoinLaw d)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => R)
    · exact fun n => (hLm.comp
        (measurable_chartExitPrefix A a f n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ fun coins =>
        (hL _).trans (chartExitPrefix_norm_le A a f hR hf n coins)
    · exact ae_of_all _ fun coins =>
        tendsto_nhds_of_eventually_eq ((chartExitPrefix_eventually_eq A a f coins).mono
          fun _ h => congrArg L h)
  let Q := (C).graph.supportAcyclicEquiv P.val P
  have hocc (v : (C).graph.OccupiedSite) : ∃ e, (H).tail e = some v :=
    ⟨(Classical.choice ((C).graph.support_has_exit v)).val,
      (Classical.choice ((C).graph.support_has_exit v)).property⟩
  apply tendsto_nhds_unique hlim
  have hg := labelledExitPrefix_tendsto_green (H) Q hocc
    (physicalLabelPayoff V ω s K flags hblank hcore (fun t => L (f t)))
    (physicalOccupiedSite V ω s K flags hblank hcore x)
  convert hg using 1
  funext n
  rw [labelledExitPrefix_eq_physical]
  exact chartExitPrefix_component_integral_eq V ω K (O) hs f L hLz n (.inl x) a ⟨q,rfl⟩


/-- On the labelled support graph, the complex terminal data are the
physical payoff on its named sink, with zero on interior heads. -/
noncomputable def physicalComplexLabelPayoff (f : State d → ℂ) (e : (C).Label) : ℂ :=
  (physicalArrowEnd V ω K (O) ((J) e)).elim (fun _ => 0) f

theorem chartExitPayoff_integral_eq_green
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (P : (C).graph.AcyclicAssignments) (x : V.Interior ω K) (q : Port d) :
    (∫ coins, chartExitPayoff (physicalPortWalkChart V ω K (O))
      (.inl (x.val.val,q)) f coins ∂walkCoinLaw d) =
      labelledComplexGreenPayoff (H) (physicalComplexLabelPayoff V ω s K flags hblank hcore f)
        (physicalOccupiedSite V ω s K flags hblank hcore x) := by
  let A := physicalPortWalkChart V ω K (O)
  let a : PhysicalDart d := .inl (x.val.val,q)
  let F := chartExitPayoff A a f
  have hI : Integrable F (walkCoinLaw d) :=
    Integrable.mono' (integrable_const R) (measurable_chartExitPayoff A a f).aestronglyMeasurable
      (ae_of_all _ fun coins => chartExitPayoff_norm_le A a f hR hf coins)
  have hRe : (fun e => (physicalComplexLabelPayoff V ω s K flags hblank hcore f e).re) =
      physicalLabelPayoff V ω s K flags hblank hcore (fun x => (f x).re) := by
    funext e
    unfold physicalComplexLabelPayoff physicalLabelPayoff
    cases physicalArrowEnd V ω K (O) ((J) e) <;> rfl
  have hIm : (fun e => (physicalComplexLabelPayoff V ω s K flags hblank hcore f e).im) =
      physicalLabelPayoff V ω s K flags hblank hcore (fun x => (f x).im) := by
    funext e
    unfold physicalComplexLabelPayoff physicalLabelPayoff
    cases physicalArrowEnd V ω K (O) ((J) e) <;> rfl
  apply Complex.ext
  · have he : (∫ coins, F coins ∂walkCoinLaw d).re =
        ∫ coins, (F coins).re ∂walkCoinLaw d := (integral_re hI).symm
    change (∫ coins, F coins ∂walkCoinLaw d).re = _
    rw [he]
    unfold labelledComplexGreenPayoff
    dsimp only
    rw [hRe]
    exact chartExitPayoff_component_integral_eq_green V ω s K flags hblank hcore f hR hf
      Complex.re Complex.continuous_re.measurable rfl Complex.abs_re_le_norm P x q
  · have he : (∫ coins, F coins ∂walkCoinLaw d).im =
        ∫ coins, (F coins).im ∂walkCoinLaw d := (integral_im hI).symm
    change (∫ coins, F coins ∂walkCoinLaw d).im = _
    rw [he]
    unfold labelledComplexGreenPayoff
    dsimp only
    rw [hIm]
    exact chartExitPayoff_component_integral_eq_green V ω s K flags hblank hcore f hR hf
      Complex.im Complex.continuous_im.measurable rfl Complex.abs_im_le_norm P x q


/-- The finite posterior source mean is exactly the mean of the stopped
physical outgoing walk with the actual common coins. This includes
direct terminal arrows with a deterministic payoff. -/
theorem initialPhysicalSourceMean_eq_chartExitPayoff
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (P : (C).graph.AcyclicAssignments) (a : (C).graph.Source) (p : ℝ)
    (hpos : let B := V.exposureBoxOrientation ω s
      let W := V.exposure_feasible ω s K flags hblank
      fairProfileLaw V.sites V.cuts p
        (Finset.univ.map (B.compressedFairProfile flags (V.exposureKnown ω K) W)) ≠ 0) :
    let B := V.exposureBoxOrientation ω s
    let W := V.exposure_feasible ω s K flags hblank
    initialPhysicalSourceMean B flags (V.exposureKnown ω K) W
      (physicalComplexLabelPayoff V ω s K flags hblank hcore f) a.val =
      ∫ coins, chartExitPayoff (physicalPortWalkChart V ω K (O))
        (physicalArrowEnd V ω K (O) ((J) a.val)) f coins ∂walkCoinLaw d := by
  intro B W
  let e := (J) a.val
  let g := physicalComplexLabelPayoff V ω s K flags hblank hcore f
  let A := physicalPortWalkChart V ω K (O)
  have hh := exposure_label_physicalHead V ω s K flags hblank hcore a.val
  change (DirectedNetwork.interiorOption ((N).head e)).map (physicalInteriorSite V ω K) =
    (C).graph.head a.val at hh
  have he := physicalArrowEnd_represents V ω K (O) e
  change initialPhysicalSourceMean B flags (V.exposureKnown ω K) W g a.val =
    ∫ coins, chartExitPayoff A (physicalArrowEnd V ω K (O) e) f coins ∂walkCoinLaw d
  cases h : (N).head e with
  | inl x =>
    rw [h] at hh he
    obtain ⟨q,hstart⟩ := he
    rw [hstart]
    have hx : (C).graph.head a.val =
        some (physicalOccupiedSite V ω s K flags hblank hcore x).val := hh.symm
    rw [initialPhysicalSourceMean_eq_green B flags (V.exposureKnown ω K) W p hpos g a _ hx]
    exact (chartExitPayoff_integral_eq_green V ω s K flags hblank hcore f hR hf P x q).symm
  | inr t =>
    rw [h] at hh he
    rw [he, initialPhysicalSourceMean_eq_direct B flags (V.exposureKnown ω K) W p hpos g a.val hh.symm]
    have hg : g a.val = f t.val.state := by
      change (physicalArrowEnd V ω K (O) e).elim (fun _ => 0) f = _
      rw [he]
      rfl
    rw [hg]
    have hd (coins : ℕ → PortCoin d) : chartExitPayoff A (.inr t.val.state) f coins =
        f t.val.state :=
      (chartExitPrefix_eq_of_absorbed A (.inr t.val.state) f 0 coins rfl).symm
    simp [hd]


end LorentzMirror.Homogenization
