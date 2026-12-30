import LorentzMirror.Homogenization.PhysicalBoxScore
import LorentzMirror.Homogenization.RootedScoreDisintegration
import LorentzMirror.Escape.Retention.PhysicalLineSpacing

open Filter MeasureTheory
open scoped Classical unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 1500000 in
/-- For a fixed walk cutoff, the full physical scalar stabilizes
sectionally under the common rooted marking, sign and two coin tapes. -/
theorem rootedPhysicalBoxScore_eventually_eq (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (ports : List (State d)) (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (M : ℕ) (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d))
    (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ᶠ n in atTop,
      let z : JointScoreSample b d := ((digits,η,cut),bits,coins)
      rootedPhysicalBoxScore (B := B) lineCap trailCap incompleteCap expansion rank hr
        ports C a other f depth g (fun A q f => chartExitPrefix A q f M) n z =
      rootedInfiniteScore (B := B) lineCap trailCap incompleteCap expansion rank
        ports C a other f depth g M z := by
  let D := fun j k => digits (j,k)
  let boxes := digitRootBox B D
  let ω := fun x => (η x).2
  let mark := fun x => (η x).1
  let Kₙ cut n := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut n
  let K cut := infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut
  have hCore := markedGridCore_eventually_ae (B := B) lineCap trailCap incompleteCap expansion
    mark ω D (Nat.pos_of_ne_zero (NeZero.ne b)) rate hpos hex
  filter_upwards [hCore,physicalPortWalkChart_eventually_ae ω rate hpos rank hr bits boxes Kₙ K hex hCore,
    finiteRootedGraphAt_eventually_eq (B := B) lineCap trailCap incompleteCap expansion rank hr
      digits η bits rate hpos hex,
    rootedFiniteSourceAt_eventually_eq (B := B) lineCap trailCap incompleteCap expansion rank hr
      digits η bits rate hpos hex,
    all_active_namedAssignedReturns_ae ω rate hpos,
    eventually_box_terminalReadout_eq ω rate hpos boxes hex]
    with cut hCore hchart hGraph hSource hReturn hTrue
  let z : JointScoreSample b d := ((digits,η,cut),bits,coins)
  let w := scoreSigned z
  let V n := CutVolume.mk (boxes n) cut
  let S n := sharedPhysicalPathSigns (V n) ω rank hr bits
  let Aₙ n := physicalPortWalkChart (V n) ω (Kₙ cut n)
    ((V n).orientationFromSigns ω (Kₙ cut n) (S n))
  let A := rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank w
  let startₙ (q : State d) (n : ℕ) := ((namedReturn ω (finiteBoxCut (V n))
    (Kₙ cut n : Set (Site d)) (.inr q)).map Prod.snd).getD (.inr q)
  let start (q : State d) := ((namedReturn ω cut (K cut) (.inr q)).map Prod.snd).getD (.inr q)
  let cₙ n := ports.map (finiteRootedGraphAt (V n) ω (S n) (Kₙ cut n) mark)
  let c := rootedGraphCylinder (B := B) lineCap trailCap incompleteCap expansion rank ports w
  have hC : ∀ᶠ n in atTop, cₙ n = c := by
    have hc (q : {q // q ∈ ports}) : ∀ᶠ n in atTop,
        finiteRootedGraphAt (V n) ω (S n) (Kₙ cut n) mark q =
          rootedGraphAt (B := B) lineCap trailCap incompleteCap expansion rank w q := hGraph q
    filter_upwards [eventually_all.mpr hc] with n hn
    exact List.map_congr_left (fun q hq => hn ⟨q,hq⟩)
  have hGate : ∀ᶠ n in atTop, (cₙ n ∈ C ∧ rootedFiniteSourceAt (V n) ω (S n) a ∧
      rootedFiniteSourceAt (V n) ω (S n) other) ↔
      c ∈ C ∧ cut (physicalBond a) = true ∧ cut (physicalBond other) = true ∧
        ¬hasOutgoingPathWitness rank a w ∧ ¬hasOutgoingPathWitness rank other w := by
    filter_upwards [hC,hSource a,hSource other] with n hn hs ht
    change rootedFiniteSourceAt (V n) ω (S n) a ↔ _ at hs
    change rootedFiniteSourceAt (V n) ω (S n) other ↔ _ at ht
    rw [hn,hs,ht]
    tauto
  have hA : rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank w =
      infinitePhysicalPortWalkChart ω cut (K cut) (sharedInfiniteForward ω cut rank bits) :=
    rootedInfiniteChart_eq_shared (B := B) lineCap trailCap incompleteCap expansion rank w hr hex
  have hWalk (q : State d) (hq : cut (physicalBond q) = true) (tape : ℕ → PortCoin d) :
      ∀ᶠ n in atTop, chartExitPrefix (Aₙ n) (startₙ q n) f M tape =
        chartExitPrefix A (start q) f M tape := by
    have hStart : ∀ᶠ n in atTop, startₙ q n = start q := by
      have hs := namedReturn_boxMatching_eventually_eq ω cut (K cut) boxes (Kₙ cut) (fun _ => ω)
        (fun _ _ _ => rfl) hex hCore (.inr q) hq rfl (hReturn (.inr q) hq _)
      exact hs.mono fun n hn => congrArg (fun r : Option (ℕ × PhysicalDart d) =>
        (r.map Prod.snd).getD (.inr q)) hn
    have hOut : ∀ x, ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x := by
      intro x
      change ∀ᶠ n in atTop, (Aₙ n).outgoing x = (rootedInfiniteChart (B := B)
        lineCap trailCap incompleteCap expansion rank w).outgoing x
      rw [hA]
      exact hchart.1 x
    have hHead : ∀ x p, p ∈ A.outgoing x → ∀ᶠ n in atTop, (Aₙ n).jumpEnd (x,p) = A.jumpEnd (x,p) := by
      intro x p hp
      change p ∈ (rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank w).outgoing x at hp
      change ∀ᶠ n in atTop, (Aₙ n).jumpEnd (x,p) =
        (rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank w).jumpEnd (x,p)
      rw [hA] at hp ⊢
      exact hchart.2 x p hp
    exact (A.headAt_eventually_eq Aₙ (start q) (startₙ q) tape hStart hOut hHead M).mono
      (fun n hn => congrArg (Sum.elim (fun _ => 0) f) (hn M le_rfl))
  have hTrace (j : ℕ) : rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion w a j =
      traceLabel (namedFirstReturnAssignedNext ω cut (K cut)) (.inr a) j := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [rootedAssignedTrace,traceLabel,ih]; rfl
  have hTrace₀ : (List.range (depth+1)).map (rootedAssignedTrace (B := B)
      lineCap trailCap incompleteCap expansion w a) =
      some (.inr a) :: tracePrefix (namedFirstReturnAssignedNext ω cut (K cut)) (.inr a) depth := by
    rw [show rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion w a =
      traceLabel (namedFirstReturnAssignedNext ω cut (K cut)) (.inr a) from funext hTrace]
    exact map_traceLabel_range_succ _ _ _
  let gateₙ n := cₙ n ∈ C ∧ rootedFiniteSourceAt (V n) ω (S n) a ∧ rootedFiniteSourceAt (V n) ω (S n) other
  let gate := c ∈ C ∧ cut (physicalBond a) = true ∧ cut (physicalBond other) = true ∧
    ¬hasOutgoingPathWitness rank a w ∧ ¬hasOutgoingPathWitness rank other w
  let payoffₙ (n : ℕ) (q : State d) :=
    ((terminalReadout ω (keptBonds (V n).sites (V n).cuts) (reverseState q)).map (f ∘ Prod.snd)).getD 0
  let payoff (q : State d) :=
    ((terminalReadout ω (infiniteKept cut) (reverseState q)).map (f ∘ Prod.snd)).getD 0
  let pathₙ n := tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut (V n))
    (Kₙ cut n : Set (Site d))) (.inr a) depth
  let path := (List.range (depth+1)).map
    (rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion w a)
  change ∀ᶠ n in atTop, (if gateₙ n then exitScore (payoffₙ n a) (payoffₙ n other)
      (g (cₙ n) (some (.inr a) :: pathₙ n))
      (chartExitPrefix (Aₙ n) (startₙ a n) f M coins.1)
      (chartExitPrefix (Aₙ n) (startₙ other n) f M coins.2) else 0) =
    (if gate then exitScore (payoff a) (payoff other) (g c path)
      (chartExitPrefix A (start a) f M coins.1) (chartExitPrefix A (start other) f M coins.2) else 0)
  by_cases hg : gate
  · have ha := hg.2.1
    have ho := hg.2.2.1
    have ht₁ := hTrue (reverseState a) (by rwa [physicalBond_reverseState])
    have ht₂ := hTrue (reverseState other) (by rwa [physicalBond_reverseState])
    have hpath := namedAssignedPrefix_boxMatching_eventually_eq ω cut (K cut) boxes (Kₙ cut)
      (fun _ => ω) (fun _ _ _ => rfl) hex hCore (.inr a) ha rfl (fun q hq => hReturn q hq _) depth
    filter_upwards [hGate,hC,ht₁,ht₂,hWalk a ha coins.1,hWalk other ho coins.2,hpath] with
      n hn hC ht₁ ht₂ hw₁ hw₂ hp
    have hgn : gateₙ n := hn.mpr hg
    rw [ite_eq_left hgn,ite_eq_left hg,hw₁,hw₂,hC]
    unfold payoffₙ payoff pathₙ path
    change terminalReadout ω (keptBonds (V n).sites (V n).cuts) (reverseState a) =
      terminalReadout ω (infiniteKept cut) (reverseState a) at ht₁
    change terminalReadout ω (keptBonds (V n).sites (V n).cuts) (reverseState other) =
      terminalReadout ω (infiniteKept cut) (reverseState other) at ht₂
    rw [ht₁,ht₂,hp,hTrace₀]
  · filter_upwards [hGate] with n hn
    have hgn : ¬ gateₙ n := fun h => hg (hn.mp h)
    rw [ite_eq_right hgn,ite_eq_right hg]

def cutLastScoreSample
    (z : (((Fin d × ℕ → Fin b) × (Site d → Bool × Matching d)) × ScoreCoins d) ×
      (PhysicalBond d → Bool)) : JointScoreSample b d :=
  ((z.1.1.1,z.1.1.2,z.2),z.1.2)

theorem cutLastScoreSample_preserves (p : ℝ) (rate : I) :
    MeasurePreserving (cutLastScoreSample : _ → JointScoreSample b d)
      ((((gridDigitLaw b d).prod (markedEnvironmentLaw d p)).prod (scoreCoinLaw d)).prod
        (latticeCutLaw d rate))
      (((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) := by
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let T := scoreCoinLaw d
  let U := latticeCutLaw d rate
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure E := by unfold E markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T scoreCoinLaw; infer_instance
  let p₁ := measurePreserving_prodAssoc (D.prod E) T U
  let p₂ := (MeasurePreserving.id (D.prod E)).prod
    (Measure.measurePreserving_swap (μ := T) (ν := U))
  let p₃ := (measurePreserving_prodAssoc (D.prod E) U T).symm
  let p₄ := (measurePreserving_prodAssoc D E U).prod (MeasurePreserving.id T)
  exact p₄.comp (p₃.comp (p₂.comp p₁))

set_option maxHeartbeats 1400000 in
/-- Fixed-cutoff scalar convergence holds almost everywhere jointly,
including the phase digits and the two independent coin tapes. -/
theorem jointFiniteCanonicalScore_eventually_eq (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (ports : List (State d)) (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (M : ℕ) (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d),
      ∀ᶠ n in atTop, jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion
        rank hr ports C a other f depth g (fun A q f => chartExitPrefix A q f M) n
        (jointCylinderScoreFootprint (B := B) (b := b) n ports a other) z =
        rootedInfiniteScore (B := B) lineCap trailCap incompleteCap expansion rank
          ports C a other f depth g M z := by
  let FiniteScore (n : ℕ) := jointFiniteCanonicalScore (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank hr ports C a other f depth g
    (fun A q f => chartExitPrefix A q f M) n
    (jointCylinderScoreFootprint (B := B) (b := b) n ports a other)
  let InfiniteScore := rootedInfiniteScore (B := B) (b := b) lineCap trailCap incompleteCap
    expansion rank ports C a other f depth g M
  have hF (n : ℕ) : Measurable (FiniteScore n) :=
    measurable_jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion
      rank hr ports C a other f depth g _ (fun A q f => measurable_chartExitPrefix A q f M) _ _
  have hI : Measurable InfiniteScore := measurable_rootedInfiniteScore (B := B)
    lineCap trailCap incompleteCap expansion rank ports C a other f depth g M
  have hE : MeasurableSet {z | ∀ᶠ n in atTop, FiniteScore n z = InfiniteScore z} := by
    have hSet : {z | ∀ᶠ n in atTop, FiniteScore n z = InfiniteScore z} =
        ⋃ m : ℕ, ⋂ n : ℕ, ⋂ _ : m ≤ n, {z | FiniteScore n z = InfiniteScore z} := by
      ext z
      simp [eventually_atTop]
    rw [hSet]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (hF n) hI
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let T := scoreCoinLaw d
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure E := by unfold E markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T scoreCoinLaw; infer_instance
  have hmap := cutLastScoreSample_preserves (b := b) (d := d) p rate
  change ∀ᵐ z ∂_, ∀ᶠ n in atTop, FiniteScore n z = InfiniteScore z
  rw [← hmap.map_eq]
  apply (ae_map_iff hmap.measurable.aemeasurable hE).mpr
  apply (Measure.ae_prod_iff_ae_ae (hmap.measurable hE)).mpr
  have hd := (Measure.quasiMeasurePreserving_fst (μ := D.prod E) (ν := T)).ae
    ((Measure.quasiMeasurePreserving_fst (μ := D) (ν := E)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (Nat.pos_of_ne_zero (NeZero.ne B))))
  have he := (Measure.quasiMeasurePreserving_fst (μ := D.prod E) (ν := T)).ae
    ((Measure.quasiMeasurePreserving_snd (μ := D) (ν := E)).ae (markedEnvironment_blank_ae d p))
  filter_upwards [hd,he] with z hbox hblank
  filter_upwards [rootedPhysicalBoxScore_eventually_eq (B := B) lineCap trailCap incompleteCap expansion
    rank hr ports C a other f depth g M z.1.1 z.1.2 z.2.1 z.2.2 rate hpos hbox] with cut h
  filter_upwards [h] with n hn
  let Q := jointCylinderScoreFootprint (b := b) (B := B) n ports a other
  have hQ : internalBonds (digitRootBox B (fun j k => z.1.1 (j,k)) n) ⊆ Q := by
    rw [← digitRootBox_extendDigitPrefix n z.1.1]
    intro e he
    exact Finset.mem_union_left _ (internalBonds_subset_jointScoreFootprint n a other
      (readDigitPrefix n z.1.1) he)
  have ha : physicalBond a ∈ Q := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have ho : physicalBond other ∈ Q := Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  exact (jointFiniteCanonicalScore_eq_rootedPhysicalBoxScore (B := B) lineCap trailCap
    incompleteCap expansion rank hr ports C a other f depth g _ n Q
    (cutLastScoreSample (z,cut)) hblank hQ ha ho (fun q => physicalBond_mem_jointCylinderScoreFootprint
      (b := b) (B := B) n ports a other q)).trans hn

/-- The exact bounded fixed-cutoff finite scalar converges in
expectation to the infinite scalar at the same cutoff. -/
theorem jointFiniteCanonicalScore_integral_tendsto_on (S : Set (JointScoreSample b d)) (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (ports : List (State d)) (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (M : ℕ) (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c p, ‖g c p‖ ≤ R) :
    let μ := ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)
    let μ := μ.restrict S
    Tendsto (fun n => ∫ z, jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap
      expansion rank hr ports C a other f depth g (fun A q f => chartExitPrefix A q f M) n
      (jointCylinderScoreFootprint (B := B) (b := b) n ports a other) z ∂μ) atTop
      (𝓝 (∫ z, rootedInfiniteScore (B := B) lineCap trailCap incompleteCap expansion rank
        ports C a other f depth g M z ∂μ)) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (scoreCoinLaw d) := by unfold scoreCoinLaw; infer_instance
  intro μ
  apply integral_tendsto_of_bounded_ae_eventually_eq (μ.restrict S) _ _ (7 * R^2)
  · intro n
    exact (measurable_jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion
      rank hr ports C a other f depth g _ (fun A q f => measurable_chartExitPrefix A q f M) _ _).aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs]
    exact abs_jointFiniteCanonicalScore_le (B := B) lineCap trailCap incompleteCap expansion
      rank hr ports C a other f depth g _ hR hf hg
        (fun A q coins => chartExitPrefix_norm_le A q f hR hf M coins) _ _ z
  · exact ae_restrict_of_ae (jointFiniteCanonicalScore_eventually_eq (B := B) lineCap trailCap incompleteCap expansion
      rank hr ports C a other f depth g M hb p rate hpos)

/-- The exact bounded fixed-cutoff finite scalar converges in
expectation to the infinite scalar at the same cutoff. -/
theorem jointFiniteCanonicalScore_integral_tendsto (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (ports : List (State d)) (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (M : ℕ) (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c p, ‖g c p‖ ≤ R) :
    let μ := ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)
    Tendsto (fun n => ∫ z, jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap
      expansion rank hr ports C a other f depth g (fun A q f => chartExitPrefix A q f M) n
      (jointCylinderScoreFootprint (B := B) (b := b) n ports a other) z ∂μ) atTop
      (𝓝 (∫ z, rootedInfiniteScore (B := B) lineCap trailCap incompleteCap expansion rank
        ports C a other f depth g M z ∂μ)) := by
  simpa using jointFiniteCanonicalScore_integral_tendsto_on (B := B) Set.univ lineCap trailCap
    incompleteCap expansion rank hr ports C a other f depth g M hb p rate hpos hR hf hg

end LorentzMirror.Homogenization
