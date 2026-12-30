import LorentzMirror.Homogenization.RootedFairShift
import LorentzMirror.Homogenization.FullHarmonicWalk
import LorentzMirror.Homogenization.RareRoot.GroundedHarmonicEnergy

open Filter MeasureTheory
open scoped Classical Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- The physical mean is covariant under a translated named chart,
including the phase multiplier of the payoff. The common walk coins
give this identity before taking a path or volume limit. -/
theorem chartWalkMean_rebase_phase (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω))
    (q : PhysicalDart d) (f g : State d → ℂ)
    (ζ : ℂ) (hphase : ∀ t, g (shiftState x t) = ζ * f t)
    (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) :
    let U := rebaseVolume V x
    let A := physicalPortWalkChart U (translate x ω) (rebaseBox K x)
      (U.orientationFromSigns (translate x ω) (rebaseBox K x) s)
    let D := physicalPortWalkChart V ω K (V.orientationFromSigns ω K (pathSignsTransport
      (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s))
    chartWalkMean D (shiftPhysicalDart x q) g = ζ * chartWalkMean A q f := by
  intro U A D
  have hp (coins : ℕ → PortCoin d) (j : ℕ) :
      chartExitPrefix D (shiftPhysicalDart x q) g j coins =
        ζ * chartExitPrefix A q f j coins := by
    unfold chartExitPrefix
    rw [← rebaseChart_headAt V x ω K s q coins j]
    cases he : A.headAt q coins j with
    | inl a => simp [shiftPhysicalDart, he]
    | inr t => simpa [shiftPhysicalDart,he] using hphase t
  have hEq (j : ℕ) :
      (∫ coins, chartExitPrefix D (shiftPhysicalDart x q) g j coins ∂walkCoinLaw d) =
        ζ * ∫ coins, chartExitPrefix A q f j coins ∂walkCoinLaw d := by
    simp only [hp,integral_const_mul]
  have h₁ := chartWalkMean_tendsto_prefix D (shiftPhysicalDart x q) g (by norm_num) hg
  have h₂ := (chartWalkMean_tendsto_prefix A q f (by norm_num) hf).const_mul ζ
  exact tendsto_nhds_unique h₁ (h₂.congr fun j => (hEq j).symm)

/-- A chart value with the grounding convention on both physical
terminal names. -/
noncomputable def groundedChartValue (A : PortWalkChart d) (f : State d → ℂ) :
    PhysicalDart d → ℂ :=
  Sum.elim (fun a => chartWalkMean A (.inl a) f) (fun _ => 0)

theorem groundedChartValue_rebase_phase (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω))
    (q : PhysicalDart d) (f g : State d → ℂ)
    (ζ : ℂ) (hphase : ∀ t, g (shiftState x t) = ζ * f t)
    (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) :
    let U := rebaseVolume V x
    let A := physicalPortWalkChart U (translate x ω) (rebaseBox K x)
      (U.orientationFromSigns (translate x ω) (rebaseBox K x) s)
    let D := physicalPortWalkChart V ω K (V.orientationFromSigns ω K (pathSignsTransport
      (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s))
    groundedChartValue D g (shiftPhysicalDart x q) = ζ * groundedChartValue A f q := by
  cases q with
  | inl a =>
    simpa only [groundedChartValue,shiftPhysicalDart,Sum.map_inl,Sum.elim_inl] using
      chartWalkMean_rebase_phase V x ω K s (.inl a) f g ζ hphase hf hg
  | inr t => simp [groundedChartValue,shiftPhysicalDart]

theorem groundedPhysicalHarmonicWalk_named_endpoints
    (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (s : V.PathSigns ω) (f : State d → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) :
    let O := V.orientationFromSigns ω K s
    let G := V.directed ω K O
    let A := physicalPortWalkChart V ω K O
    let u := groundedPhysicalHarmonicWalk V ω K s f
    ∀ e : V.Arrow ω K O,
      u (G.head e) = groundedChartValue A f (physicalArrowEnd V ω K O e) ∧
      u (G.tail e) = groundedChartValue A f (physicalArrowName V ω K O e) := by
  intro O G A u e
  constructor
  · have hr := physicalArrowEnd_represents V ω K O e
    cases h : G.head e with
    | inl v =>
      have hm := physicalHarmonicWalk_head V ω K s f (by norm_num) hf e
      rw [show (V.directed ω K O).head e = .inl v from h] at hr hm
      obtain ⟨q,hq⟩ := hr
      rw [hq]
      exact hm.trans (congrArg (fun a => chartWalkMean A a f) hq)
    | inr t =>
      rw [show (V.directed ω K O).head e = .inr t from h] at hr
      rw [hr]
      rfl
  · cases h : G.tail e with
    | inl v =>
      obtain ⟨p,hp⟩ := (physicalArrowName_tail_site V ω K O e v).mp h
      have hout : (A.outgoing v.val.val).Nonempty :=
        ⟨p,(mem_physicalOutgoingPorts_iff V ω K O _ _).mpr ⟨e,hp⟩⟩
      rw [hp]
      exact chartWalkMean_congr_incoming A v.val.val _ p f (by norm_num) hf hout
    | inr t =>
      have he : e.val = V.terminalJump ω K t :=
        (V.activeTail_eq_inr_iff ω K e.val t).mp h
      have ht : physicalArrowName V ω K O e = .inr t.val.state := by
        unfold physicalArrowName
        rw [he]
        rfl
      rw [ht]
      rfl

/-- Squared grounded energy for each actual physical arrow is unchanged
when the box is recentered and the bounded payoff picks up a unit phase. -/
theorem groundedPhysicalHarmonicWalk_arrow_energy_rebase
    (V : CutVolume d) (x : Site d) (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω))
    (f g : State d → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hphase : ∀ t, g (shiftState x t) = ζ * f t)
    (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) :
    let U := rebaseVolume V x
    let D := pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s
    let A₁ := U.orientationFromSigns (translate x ω) (rebaseBox K x) s
    let A₂ := V.orientationFromSigns ω K D
    let G₁ := U.directed (translate x ω) (rebaseBox K x) A₁
    let G₂ := V.directed ω K A₂
    let u := groundedPhysicalHarmonicWalk U (translate x ω) (rebaseBox K x) s f
    let v := groundedPhysicalHarmonicWalk V ω K D g
    ∀ e : U.Arrow (translate x ω) (rebaseBox K x) A₁,
      let a := rebaseArrowEquiv V x ω K s e
      Complex.normSq (v (G₂.head a) - v (G₂.tail a)) =
        Complex.normSq (u (G₁.head e) - u (G₁.tail e)) := by
  intro U D A₁ A₂ G₁ G₂ u v e a
  obtain ⟨hu₁,hu₂⟩ := groundedPhysicalHarmonicWalk_named_endpoints U (translate x ω) (rebaseBox K x) s f hf e
  obtain ⟨hv₁,hv₂⟩ := groundedPhysicalHarmonicWalk_named_endpoints V ω K D g hg a
  let P₁ := physicalPortWalkChart U (translate x ω) (rebaseBox K x) A₁
  let P₂ := physicalPortWalkChart V ω K A₂
  change u (G₁.head e) = groundedChartValue P₁ f (physicalArrowEnd U (translate x ω) (rebaseBox K x) A₁ e) at hu₁
  change u (G₁.tail e) = groundedChartValue P₁ f (physicalArrowName U (translate x ω) (rebaseBox K x) A₁ e) at hu₂
  change v (G₂.head a) = groundedChartValue P₂ g (physicalArrowEnd V ω K A₂ a) at hv₁
  change v (G₂.tail a) = groundedChartValue P₂ g (physicalArrowName V ω K A₂ a) at hv₂
  have hh : v (G₂.head a) = ζ * u (G₁.head e) := hv₁.trans
    ((congrArg (groundedChartValue P₂ g) (rebaseArrowEquiv_end V x ω K s e)).trans
      ((groundedChartValue_rebase_phase V x ω K s _ f g ζ hphase hf hg).trans
        (congrArg (ζ * ·) hu₁.symm)))
  have ht : v (G₂.tail a) = ζ * u (G₁.tail e) := hv₂.trans
    ((congrArg (groundedChartValue P₂ g) (rebaseArrowEquiv_name V x ω K s e)).trans
      ((groundedChartValue_rebase_phase V x ω K s _ f g ζ hphase hf hg).trans
        (congrArg (ζ * ·) hu₂.symm)))
  rw [hh,ht,← mul_sub,← Complex.sq_norm,← Complex.sq_norm,norm_mul,hζ,one_mul]

end LorentzMirror.Homogenization
