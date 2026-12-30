import LorentzMirror.Homogenization.RootedCoreShift
import LorentzMirror.Homogenization.RootedSourceSelection
import LorentzMirror.Homogenization.PhysicalBoxScore
import LorentzMirror.Homogenization.RootedCutoffEstimate

open MeasureTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

private theorem rootedFiniteSourceAt_iff_terminalForward (V : CutVolume d)
    (ω : Environment d) (s : V.PathSigns ω) (K : Finset (Site d)) (a : State d) :
    rootedFiniteSourceAt V ω s a ↔
      V.cut (physicalBond a) = true ∧
        ∃ e : V.Arrow ω K (V.orientationFromSigns ω K s),
          physicalArrowName V ω K (V.orientationFromSigns ω K s) e = .inr a := by
  let O := V.orientationFromSigns ω K s
  let A := V.alternating ω ∅
  have hterm (t : V.Terminal) :
      O.forward (V.terminalJump ω K t) = true ↔
        ¬ (V.exposureBoxOrientation ω s).outward t.val.state := by
    let e := V.terminalJump ω ∅ t
    have he : V.pathEntry ω e.val = e := V.pathEntry_eq_of_route ω _ _ (A.length_pos _) rfl
    let a := t.val.state
    let h : (V.exposureBoxOrientation ω s).active a :=
      (V.exposureBoxOrientation_active ω s t.val).mpr
        ((V.active_cross ω (.inr t)).mpr (V.terminal_active ω t))
    have hs : V.activeHalfDart ω ⟨a,h⟩ = A.cross e.val := Subtype.ext rfl
    have hv : (V.exposureBoxOrientation ω s).outward a ↔ s.forward (V.reverseJump ω ∅ e) = true := by
      constructor
      · rintro ⟨h',hs'⟩
        change s.forward (V.pathEntry ω (V.activeHalfDart ω ⟨a,h⟩)) = true at hs'
        rw [hs,V.pathEntry_cross,he] at hs'
        exact hs'
      · intro hs'
        refine ⟨h,?_⟩
        change s.forward (V.pathEntry ω (V.activeHalfDart ω ⟨a,h⟩)) = true
        rw [hs,V.pathEntry_cross,he]
        exact hs'
    change s.forward (V.pathEntry ω e.val) = true ↔ _
    rw [he,hv,s.opposite_forward]
    cases s.forward e <;> simp
  constructor
  · rintro ⟨ha,hcut,hin⟩
    let p : V.PortAt := (⟨a.1,ha⟩,a.2)
    let t : V.Terminal := ⟨p,Or.inr hcut⟩
    exact ⟨hcut,⟨⟨V.terminalJump ω K t,(hterm t).mpr hin⟩,rfl⟩⟩
  · rintro ⟨hcut,e,he⟩
    cases h : e.val.val.val with
    | inl p =>
      change finiteDartName V e.val.val.val = .inr a at he
      rw [h] at he
      contradiction
    | inr t =>
      have hname : t.val.state = a := by
        change finiteDartName V e.val.val.val = .inr a at he
        rw [h] at he
        exact Sum.inr.inj he
      have hJump := V.terminalJump_unique ω K t e.val h
      have hs : O.forward (V.terminalJump ω K t) = true := hJump ▸ e.property
      exact ⟨hname ▸ t.val.1.property,hcut,hname ▸ (hterm t).mp hs⟩

private theorem namedSourceHead_eq_arrowEnd (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (s : V.PathSigns ω)
    (a : State d) (e : V.Arrow ω K (V.orientationFromSigns ω K s))
    (he : physicalArrowName V ω K (V.orientationFromSigns ω K s) e = .inr a) :
    ((namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr a)).map Prod.snd).getD (.inr a) =
      physicalArrowEnd V ω K (V.orientationFromSigns ω K s) e := by
  have h := namedReturn_finiteBoxCut V ω K e.val
  change namedReturn ω (finiteBoxCut V) (K : Set (Site d))
    (physicalArrowName V ω K (V.orientationFromSigns ω K s) e) =
      some (_,physicalArrowEnd V ω K (V.orientationFromSigns ω K s) e) at h
  rw [he] at h
  rw [h]
  rfl

/-- The length-cutoff event at one genuine root half, on the actual
physical finite chart. Ineligible half-bonds contribute zero. -/
noncomputable def finiteSourceSurvival (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (s : V.PathSigns ω) (a : State d) (M : ℕ)
    (coins : ℕ → PortCoin d) : ℝ :=
  let A := physicalPortWalkChart V ω K (V.orientationFromSigns ω K s)
  let start := ((namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr a)).map Prod.snd).getD (.inr a)
  if rootedFiniteSourceAt V ω s a ∧ chartHeadSite (A.headAt start coins M) ≠ none then 1 else 0

/-- The survival event at a genuine source is transported on its
physical outgoing arrow without changing the coin tape. -/
theorem finiteSourceSurvival_rebase (V : CutVolume d) (x : Site d) (ω : Environment d)
    (K : Finset (Site d)) (s : (rebaseVolume V x).PathSigns (translate x ω))
    (a : State d) (M : ℕ) (coins : ℕ → PortCoin d) :
    finiteSourceSurvival (rebaseVolume V x) (translate x ω) (rebaseBox K x) s a M coins =
    finiteSourceSurvival V ω K (pathSignsTransport (rebaseFullJumpEquiv V x ω)
      (rebaseFullJumpEquiv_reverse V x ω) s) (shiftState x a) M coins := by
  let U := rebaseVolume V x
  let t := pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s
  let O := U.orientationFromSigns (translate x ω) (rebaseBox K x) s
  let P := V.orientationFromSigns ω K t
  let J := rebaseArrowEquiv V x ω K s
  let A := physicalPortWalkChart U (translate x ω) (rebaseBox K x) O
  let D := physicalPortWalkChart V ω K P
  have hc : U.cut (physicalBond a) = V.cut (physicalBond (shiftState x a)) := by
    rw [physicalBond_shiftState]
    rfl
  have hsource : rootedFiniteSourceAt U (translate x ω) s a ↔
      rootedFiniteSourceAt V ω t (shiftState x a) := by
    rw [rootedFiniteSourceAt_iff_terminalForward U (translate x ω) s (rebaseBox K x) a,
      rootedFiniteSourceAt_iff_terminalForward V ω t K (shiftState x a),hc]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨e,he⟩
      exact ⟨J e,(rebaseArrowEquiv_name V x ω K s e).trans (congrArg (shiftPhysicalDart x) he)⟩
    · rintro ⟨e,he⟩
      have hh := rebaseArrowEquiv_name V x ω K s (J.symm e)
      change physicalArrowName V ω K P (J (J.symm e)) = _ at hh
      rw [Equiv.apply_symm_apply,he] at hh
      exact ⟨J.symm e,(Sum.map_injective.mpr ⟨shiftState_injective x,shiftState_injective x⟩) hh.symm⟩
  by_cases hs : rootedFiniteSourceAt U (translate x ω) s a
  · have hs' := hsource.mp hs
    obtain ⟨_,e,he⟩ := (rootedFiniteSourceAt_iff_terminalForward U (translate x ω) s
      (rebaseBox K x) a).mp hs
    have he' : physicalArrowName V ω K P (J e) = .inr (shiftState x a) :=
      (rebaseArrowEquiv_name V x ω K s e).trans (congrArg (shiftPhysicalDart x) he)
    have hshift := rebaseChart_headAt V x ω K s
      (physicalArrowEnd U (translate x ω) (rebaseBox K x) O e) coins M
    have hend := rebaseArrowEquiv_end V x ω K s e
    let a₀ := physicalArrowEnd U (translate x ω) (rebaseBox K x) O e
    let b₀ := physicalArrowEnd V ω K P (J e)
    change b₀ = shiftPhysicalDart x a₀ at hend
    change shiftPhysicalDart x (A.headAt a₀ coins M) = D.headAt (shiftPhysicalDart x a₀) coins M at hshift
    rw [← hend] at hshift
    unfold finiteSourceSurvival
    dsimp only
    rw [namedSourceHead_eq_arrowEnd U (translate x ω) (rebaseBox K x) s a e he,
      namedSourceHead_eq_arrowEnd V ω K t (shiftState x a) (J e) he']
    simp only [show rootedFiniteSourceAt (rebaseVolume V x) (translate x ω) s a from hs,
      show rootedFiniteSourceAt V ω (pathSignsTransport (rebaseFullJumpEquiv V x ω)
        (rebaseFullJumpEquiv_reverse V x ω) s) (shiftState x a) from hs',true_and]
    change (if chartHeadSite (A.headAt a₀ coins M) ≠ none then 1 else 0) =
      (if chartHeadSite (D.headAt b₀ coins M) ≠ none then 1 else 0)
    rw [← hshift]
    cases A.headAt a₀ coins M <;> rfl
  · have hs' := fun h => hs (hsource.mpr h)
    unfold finiteSourceSurvival
    dsimp only
    simp only [show ¬ rootedFiniteSourceAt (rebaseVolume V x) (translate x ω) s a from hs,
      show ¬ rootedFiniteSourceAt V ω (pathSignsTransport (rebaseFullJumpEquiv V x ω)
        (rebaseFullJumpEquiv_reverse V x ω) s) (shiftState x a) from hs',false_and,ite_false]

/-- The loss from cutting off the two walk tapes is dominated by the
two individual source survival events on the very same box and tapes. -/
theorem physicalBoxScore_cutoff_error (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (s : V.PathSigns ω) (mark : Site d → Bool) (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d) (f : State d → ℂ)
    (depth : ℕ) (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c p, ‖g c p‖ ≤ R)
    (M : ℕ) (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d)) :
    |physicalBoxScoreWith (fun A q f => chartExitPrefix A q f M) V ω s K mark ports C a other f depth g coins -
      physicalBoxScoreWith chartExitPayoff V ω s K mark ports C a other f depth g coins| ≤
    (14 * R^2) * (finiteSourceSurvival V ω K s a M coins.1 +
      finiteSourceSurvival V ω K s other M coins.2) := by
  let c := ports.map (finiteRootedGraphAt V ω s K mark)
  let A := physicalPortWalkChart V ω K (V.orientationFromSigns ω K s)
  let start (q : State d) :=
    ((namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr q)).map Prod.snd).getD (.inr q)
  let payoff (q : State d) :=
    ((terminalReadout ω (keptBonds V.sites V.cuts) (reverseState q)).map (f ∘ Prod.snd)).getD 0
  let path := tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut V)
    (K : Set (Site d))) (.inr a) depth
  let u := g c (some (.inr a) :: path)
  let F := exitScore (payoff a) (payoff other) u (chartExitPrefix A (start a) f M coins.1)
    (chartExitPrefix A (start other) f M coins.2)
  let G := exitScore (payoff a) (payoff other) u (chartExitPayoff A (start a) f coins.1)
    (chartExitPayoff A (start other) f coins.2)
  let gate := c ∈ C ∧ rootedFiniteSourceAt V ω s a ∧ rootedFiniteSourceAt V ω s other
  let tail₁ := chartHeadSite (A.headAt (start a) coins.1 M) ≠ none
  let tail₂ := chartHeadSite (A.headAt (start other) coins.2 M) ≠ none
  have hnon : 0 ≤ 14 * R^2 := by positivity
  change |(if gate then F else 0) - (if gate then G else 0)| ≤
    (14 * R^2) * ((if rootedFiniteSourceAt V ω s a ∧ tail₁ then 1 else 0) +
      (if rootedFiniteSourceAt V ω s other ∧ tail₂ then 1 else 0))
  by_cases h : gate
  · rw [ite_eq_left h,ite_eq_left h]
    have ht (q : State d) : ‖payoff q‖ ≤ R := by unfold payoff; cases terminalReadout _ _ _ <;> simp [hf,hR]
    have hF : |F| ≤ 7 * R^2 := exitScore_abs_le (ht a) (ht other) (hg _ _)
      (chartExitPrefix_norm_le A _ f hR hf M _) (chartExitPrefix_norm_le A _ f hR hf M _)
    have hG : |G| ≤ 7 * R^2 := exitScore_abs_le (ht a) (ht other) (hg _ _)
      (chartExitPayoff_norm_le A _ f hR hf _) (chartExitPayoff_norm_le A _ f hR hf _)
    have hFG : |F-G| ≤ 14*R^2 := (abs_sub _ _).trans ((add_le_add hF hG).trans_eq (by ring))
    by_cases h₁ : tail₁
    · apply hFG.trans
      rw [ite_eq_left ⟨h.2.1,h₁⟩]
      split <;> linarith
    · by_cases h₂ : tail₂
      · have h₂' : rootedFiniteSourceAt V ω s other ∧ tail₂ := ⟨h.2.2,h₂⟩
        simpa only [h₁,false_and,and_false,ite_false,ite_eq_left h₂',zero_add,mul_one] using hFG
      · have hh₁ := chartExitPrefix_eq_of_absorbed A (start a) f M coins.1 (not_not.mp h₁)
        have hh₂ := chartExitPrefix_eq_of_absorbed A (start other) f M coins.2 (not_not.mp h₂)
        have he : F = G := by unfold F G; rw [hh₁,hh₂]
        simp only [he,sub_self,abs_zero]
        positivity
  · simp only [ite_eq_right h,sub_self,abs_zero]
    positivity

/-- Averaging the individual genuine-cut survival event over the
whole ambient root set is bounded by the finite witnessed-source
estimate. The source chart and the fair signs are held fixed. -/
theorem finiteSourceSurvival_uniformCells_le {B n : ℕ}
    (V : CutVolume d) (ω : Environment d) (K : Finset (Site d)) (s : V.PathSigns ω)
    (offset : Site d) (p : Port d) (hB : 0 < B) (hn : 0 < n)
    (hV : V.sites = cube d (B*n)) (M : ℕ) :
    (∑ c : AmbientCell d n, ∫ tape, finiteSourceSurvival V ω K s
      (ambientCellCorner B c + offset,p) M tape ∂walkCoinLaw d) /
        Fintype.card (AmbientCell d n) ≤ (4 * (d : ℝ) * (B : ℝ)^d) / (M+1) := by
  let source := witnessedCellSources (B := B) (n := n) V ω K s offset p
  let q (c : AmbientCell d n) : State d := (ambientCellCorner B c + offset,p)
  let O := V.orientationFromSigns ω K s
  let A := physicalPortWalkChart V ω K O
  let W (c : source) := (walkCoinLaw d
    (chartSurvival A (physicalArrowEnd V ω K O
      (witnessedCellSourceArrow V ω K s offset p c)) M)).toReal
  have hroot (c : AmbientCell d n) (hc : rootedFiniteSourceAt V ω s (q c)) : c ∈ source :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,((rootedFiniteSourceAt_iff_terminalForward V ω s K
      (q c)).mp hc).2⟩
  have hsum (c : AmbientCell d n) :
      (∫ tape, finiteSourceSurvival V ω K s (q c) M tape ∂walkCoinLaw d) ≤
        if h : c ∈ source then W ⟨c,h⟩ else 0 := by
    by_cases hc : rootedFiniteSourceAt V ω s (q c)
    · have hC := hroot c hc
      let u : source := ⟨c,hC⟩
      let e := witnessedCellSourceArrow V ω K s offset p u
      have he := witnessedCellSourceArrow_name V ω K s offset p u
      have hstart := namedSourceHead_eq_arrowEnd V ω K s (q c) e he
      rw [dite_eq_left hC]
      apply le_of_eq
      change (∫ tape, finiteSourceSurvival V ω K s (q c) M tape ∂walkCoinLaw d) = W u
      unfold finiteSourceSurvival
      dsimp only
      rw [hstart]
      have hfun : (fun tape : ℕ → PortCoin d =>
          if rootedFiniteSourceAt V ω s (q c) ∧
            chartHeadSite (A.headAt (physicalArrowEnd V ω K O e) tape M) ≠ none then (1 : ℝ) else 0) =
          (chartSurvival A (physicalArrowEnd V ω K O e) M).indicator (fun _ => 1) := by
        funext tape
        simp only [hc,true_and,Set.indicator_apply,chartSurvival,Set.mem_setOf_eq]
      rw [hfun,integral_indicator (measurableSet_chartSurvival _ _ _),integral_const]
      unfold W
      rw [Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
    · have hzero : (fun tape => finiteSourceSurvival V ω K s (q c) M tape) =
          (fun _ => (0 : ℝ)) := by
        funext tape
        simp [finiteSourceSurvival,hc]
      rw [hzero,integral_zero]
      split
      · exact ENNReal.toReal_nonneg
      · rfl
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun c _ => hsum c)) (by positivity)).trans ?_
  let H (c : AmbientCell d n) := if h : c ∈ source then W ⟨c,h⟩ else 0
  have hs : (∑ c : AmbientCell d n, H c) = ∑ c : source, W c := by
    rw [← Finset.sum_subset (Finset.subset_univ source) (fun i _ hi =>
      show H i = 0 from dite_eq_right hi)]
    rw [Finset.sum_subtype source (fun _ => Iff.rfl) H]
    exact Finset.sum_congr rfl (fun c _ => dite_eq_left c.property)
  change ((∑ c : AmbientCell d n, H c) / _) ≤ _
  rw [hs]
  exact witnessedCell_coin_survival_le V ω K s offset p hB hn hV M

end LorentzMirror.Homogenization
