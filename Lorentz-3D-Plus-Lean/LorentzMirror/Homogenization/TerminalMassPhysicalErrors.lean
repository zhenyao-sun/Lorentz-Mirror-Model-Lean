import LorentzMirror.Homogenization.TerminalMassPalmTransfer

open MeasureTheory Set Filter
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
variable {d b : ℕ} [NeZero b]

/-- Both sign residuals on the same rooted signed law as the physical
harmonic and the common multiplier. -/
theorem rootedTerminalSignError_direction_L1_tendsto (hd : 2 < d) (p : ℝ) (i : Fin d)
    (sink : Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ j, l j ≤ u j)
    (rank : State d → ℕ)
    (value : ℕ → PhysicalBond d → ℂ) (hv : ∀ k r, ‖value k r‖ ≤ 1)
    (payoff : ℕ → PhysicalBond d → PhysicalBond d → ℂ) (hf : ∀ k r s, ‖payoff k r s‖ ≤ 1) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    Tendsto (fun k => ∫ s : RootedSignedSample b d,
      ‖((ε k)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε k) l u,
        terminalSignErrorAt sink rank (x,(i,true))
          (value k (physicalBond (x,(i,true)))) (payoff k (physicalBond (x,(i,true))))
          (rootedDoubleSourceProjection s)‖ ∂rootedSignedLaw b d p (rate k)) atTop (𝓝 0) := by
  intro rate
  have H := terminalSignError_direction_L1_tendsto hd p i sink ε hε hle hlim l u hlu rank value hv payoff hf
  dsimp only at H
  refine H.congr fun k => ?_
  let E := terminalMassBondEmbedding i
  let F (z : DoubleSourceSample d) :=
    ‖((ε k)^(d-2) : ℝ) • ∑ r ∈ (terminalMassSites (ε k) l u).map E,
      terminalSignErrorAt sink rank (Function.invFun E r,(i,true)) (value k r) (payoff k r) z‖
  have hF : Measurable F := by
    unfold F
    exact ((measurable_const (a := (ε k)^(d-2))).smul (Finset.measurable_sum _ fun r _ =>
      measurable_terminalSignErrorAt sink rank (Function.invFun E r,(i,true)) (value k r) (payoff k r))).norm
  change (∫ z, F z ∂doubleSourceSampleLaw d p (rate k)) = _
  rw [← (rootedDoubleSourceProjection_preserves (b := b) p (rate k)).map_eq,
    integral_map (rootedDoubleSourceProjection_preserves p (rate k)).measurable.aemeasurable
      hF.aestronglyMeasurable]
  congr 1
  funext s
  dsimp only [F]
  rw [Finset.sum_map]
  apply congrArg (fun z : ℂ => ‖((ε k)^(d-2) : ℝ) • z‖)
  apply Finset.sum_congr rfl
  intro x _
  rw [show Function.invFun E (E x) = x from Function.leftInverse_invFun E.injective x]
  rfl

/-- The two exact graph weights in the terminal reduction. The second
weight restricts to both graph sources, which is a.e. the original
double-source atom. -/
def terminalGraphSourceWeight (rank : State d → ℕ) (both : Bool)
    (φ : PhysicalBond d → ℝ) (q : State d) (s : RootedSignedSample b d) : ℝ :=
  if rootedOutgoingCutSource rank q s ∧ (both = true → rootedOutgoingCutSource rank (reverseState q) s)
  then φ (physicalBond q) else 0

/-- Prediction for either physical half and either source weight. The
readout at the opposite half uses the actual reversed state. -/
theorem rootedTerminalPrediction_physicalHalf_L1_tendsto {B : ℕ} [NeZero B]
    (hb : 1 < b) (hd : 2 < d) (p : ℝ) (i : Fin d) (opposite both : Bool)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ j, l j ≤ u j)
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank)
    (f : ℕ → PhysicalBond d → ℂ) (hf : ∀ k r, ‖f k r‖ ≤ 1)
    (φ : ℕ → PhysicalBond d → ℝ) (hφ : ∀ k r, 0 ≤ φ k r ∧ φ k r ≤ 1) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    let a (x : Site d) : State d := if opposite then reverseState (x,(i,true)) else (x,(i,true))
    Tendsto (fun k => ∫ s : RootedSignedSample b d,
      ‖((ε k)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε k) l u,
        terminalGraphSourceWeight rank both (φ k) (a x) s •
          (rootedAssignedPayoff (f k ∘ physicalBond) (a x) s -
            reportedWalkMean (a x) (f k ∘ physicalBond) (rootedGraphReport (B := B)
              lineCap trailCap incompleteCap expansion rank s))‖
      ∂rootedSignedLaw b d p (rate k)) atTop (𝓝 0) := by
  intro rate a
  let name : Site d ↪ State d := ⟨a, by
    intro x y h
    change (if opposite then reverseState (x,(i,true)) else (x,(i,true))) = _ at h
    cases opposite
    · exact congrArg Prod.fst h
    · simpa [a] using congrArg (fun q : State d => (reverseState q).1) h
  ⟩
  have hw (k : ℕ) (q : State d) : Measurable[rootedHierarchicalGraphSigma (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank] (terminalGraphSourceWeight rank both (φ k) q) := by
    unfold terminalGraphSourceWeight
    apply Measurable.ite _ measurable_const measurable_const
    apply (show rootedGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank ≤
      rootedHierarchicalGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
      from le_sup_right) _
    have H (z : State d) := measurableSet_rootedOutgoingCutSource (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank z
    cases both
    · simpa using H q
    · simp only [true_implies]; exact (H q).inter (H (reverseState q))
  have H := rootedTerminalPrediction_embedding_L1_tendsto hb hd p ε hε hle hlim l u hlu
    lineCap trailCap incompleteCap expansion rank hr name (fun k => f k ∘ physicalBond)
    (fun k q => hf k (physicalBond q)) (fun k q => terminalGraphSourceWeight rank both (φ k) q)
    hw (fun k q s => by unfold terminalGraphSourceWeight; split; exact hφ _ _; exact ⟨le_rfl,zero_le_one⟩)
    (fun k q s hs => by simp [terminalGraphSourceWeight,hs])
  dsimp only at H
  have hn (x : Site d) : name x = a x := rfl
  simpa only [Finset.sum_map, hn, rate] using H

/-- The physical terminal term uses one positive representative of each
bond and the two actual directed readings at that bond. -/
def rootedPhysicalTerminalBoxMass (ε : ℝ) (l u : Space d) (rank : State d → ℕ)
    (φ : PhysicalBond d → ℝ) (f : PhysicalBond d → ℂ)
    (harmonic : State d → RootedSignedSample b d → ℂ) (s : RootedSignedSample b d) : ℂ :=
  (ε^(d-2) : ℝ) • ∑ x ∈ terminalMassSites ε l u, ∑ i : Fin d,
    rootedTerminalMassSlot rank (x,(i,true)) φ f harmonic s

/-- Both sign remainders and the two original graph-prediction weights
account exactly for the physical box reduction. -/
theorem rootedPhysicalTerminalBoxMass_reduction_ae (p ε : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (l u : Space d) (rank : State d → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (φ : PhysicalBond d → ℝ) (f : PhysicalBond d → ℂ)
    (harmonic : State d → RootedSignedSample b d → ℂ) :
    ∀ᵐ s ∂rootedSignedLaw b d p rate,
      rootedPhysicalTerminalBoxMass ε l u rank φ f harmonic s -
        ((ε^(d-2) : ℝ) • ∑ x ∈ terminalMassSites ε l u, ∑ i : Fin d,
          rootedDoubleSourceMassSlot rank (x,(i,true)) φ f harmonic s) =
      (ε^(d-2) : ℝ) • ∑ x ∈ terminalMassSites ε l u, ∑ i : Fin d,
        let a : State d := (x,(i,true))
        let pred (q : State d) := rootedAssignedPayoff (f ∘ physicalBond) q s - harmonic q s
        let A (w : Bool) (q : State d) := terminalGraphSourceWeight rank w φ q s • pred q
        terminalSignErrorAt true rank a (φ (physicalBond a) • f (physicalBond a))
          (fun r => φ (physicalBond a) • f r) (rootedDoubleSourceProjection s) +
        terminalSignErrorAt false rank a (φ (physicalBond a) • f (physicalBond a))
          (fun r => φ (physicalBond a) • f r) (rootedDoubleSourceProjection s) +
        (A false a + A false (reverseState a)) -
        (2 : ℝ) • (A true a + A true (reverseState a)) := by
  have hslot : ∀ᵐ s ∂rootedSignedLaw b d p rate, ∀ a : State d,
      rootedTerminalMassSlot rank a φ f harmonic s - rootedDoubleSourceMassSlot rank a φ f harmonic s =
        sinkSourceSignResidual rank a (φ (physicalBond a) • f (physicalBond a))
          (rootedDoubleSourceProjection s) +
        originalTerminalSignResidual rank a (fun r => φ (physicalBond a) • f r)
          (rootedDoubleSourceProjection s) +
        rootedSourcePredictionSlot rank a φ f harmonic s -
        (if rootedDoubleSourceProjection s ∈ doubleSourceEvent a rank then
          (2 : ℝ) • rootedSourcePredictionSlot rank a φ f harmonic s else 0) :=
    ae_all_iff.mpr (fun a => rootedTerminalMassSlot_reduction_ae p rate hpos rank hr a boxes hex φ f harmonic)
  have hgate := ae_all_iff.mpr (fun a : State d =>
    rootedDoubleSource_iff_graphSources_ae (b := b) p rate hpos rank hr a boxes hex)
  filter_upwards [hslot,hgate] with s hs hg
  unfold rootedPhysicalTerminalBoxMass
  rw [← smul_sub,← Finset.sum_sub_distrib]
  apply congrArg ((ε^(d-2) : ℝ) • ·)
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let a : State d := (x,(i,true))
  rw [hs a]
  have E := hg a
  dsimp only [terminalSignErrorAt]
  simp only [Bool.false_eq_true,ite_true,ite_false]
  by_cases h₁ : rootedOutgoingCutSource rank a s <;>
    by_cases h₂ : rootedOutgoingCutSource rank (reverseState a) s <;>
    simp [rootedSourcePredictionSlot,terminalGraphSourceWeight,E,h₁,h₂,smul_add,
      physicalBond_reverseState,reverseState_reverseState,a]

/-- The original physical bond determines its positive lattice base
site. This makes the common chart for source and sink phases explicit. -/
def terminalMassPositiveBondBase : PhysicalBond d → Site d :=
  Sym2.lift ⟨fun x y j => min (x j) (y j), fun x y => funext fun j => min_comm _ _⟩

@[simp] theorem terminalMassPositiveBondBase_physicalBond (x : Site d) (i : Fin d) :
    terminalMassPositiveBondBase (physicalBond (x,(i,true))) = x := by
  funext j
  unfold terminalMassPositiveBondBase physicalBond
  rw [Sym2.lift_mk]
  by_cases h : j = i
  · simp [Pi.add_apply,Port.displacement,h,min_eq_left]
  · simp [Pi.add_apply,Port.displacement,h]

theorem rootedDoubleSourceBoxMass_eq_physical (ε : ℝ) (l u : Space d) (rank : State d → ℕ)
    (φ : Site d → ℝ) (f : Site d → ℂ) (harmonic : State d → RootedSignedSample b d → ℂ)
    (s : RootedSignedSample b d) :
    rootedDoubleSourceBoxMass ε l u rank φ f harmonic s =
      (ε^(d-2) : ℝ) • ∑ x ∈ terminalMassSites ε l u, ∑ i : Fin d,
        rootedDoubleSourceMassSlot rank (x,(i,true)) (φ ∘ terminalMassPositiveBondBase)
          (f ∘ terminalMassPositiveBondBase) harmonic s := by
  simp only [rootedDoubleSourceBoxMass,rootedDoubleSourceMassSlot,Function.comp_apply,
    terminalMassPositiveBondBase_physicalBond]

end
end LorentzMirror.Homogenization
