import LorentzMirror.Affine.SourceEnergyBudgets
import LorentzMirror.Affine.OrderedSourceDual
import LorentzMirror.Affine.IdealRootEnergy

open MeasureTheory Filter Set
open scoped Classical Topology BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

set_option maxHeartbeats 1500000 in
/-- Quantitative ordered comparison of the actual terminal-affine
energy to the dilute reference. All finite-energy estimates use the
same witness, cut/mark law, and retained full-box hierarchy. -/
theorem eventually_ordered_sourceEnergy (n : ℕ) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hdepth : (1/20 : ℝ) < 1-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) (γ : ℝ)
    (hγ : γ < 1/80-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^3)) :
    ∃ (b : ℕ), Odd b ∧ 1 < b ∧ ∃ s T U : ℝ, 0 < s ∧ 0 ≤ T ∧ 0 ≤ U ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] (anchor : Site (n+3)) (axis : Fin (n+3)),
      let B := box p
      let K := Affine.depth c p
      let k := ((n+3 : ℕ) : ℝ)*diluteVariance (n+3)
      let A := (projectedCellCosts (n+3) (lineMarkQuota p) (s*p*(B:ℝ))).1
      let E := sourceTrialError (n+3) B b K p + sourceIdealBias (n+3) K p
      let D := 4*(A*sourceResidualError (n+3) B b K p+T*p+U*p^γ)
      ∀ {Λ : Type} (cuts : Filter Λ) (rate : Λ → I), Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0) →
        OrderedUpper cuts (fun top i =>
          |√(terminalAffineEnergy axis (cellSites anchor (B*b^top)) p (rate i)) - √k|)
          (E/√k+2*√D) := by
  obtain ⟨b,hb,hodd,hsize,hgap,s,hs,hw,htrial⟩ :=
    eventually_ordered_fullTrial_source n c hc hdepth (extraPower := n+3)
  have hb₁ : 1 < b := (by decide : 1 < 16*2).trans_le
    ((Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))).trans hsize)
  obtain ⟨T,U,hT,hU,hdual⟩ :=
    eventually_ordered_sourceDual n b hsize hgap s hs c hc hc1 (by linarith only [hdepth]) γ hγ hw
  refine ⟨b,hodd,hb₁,s,T,U,hs,hT,hU,?_⟩
  filter_upwards [htrial,hdual,Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p htrial hdual hp
  intro _ anchor axis B K k A E D Λ cuts rate hr
  let q : I := ⟨p,hp.1.le,hp.2.le⟩
  let sites (top : ℕ) := cellSites anchor (B*b^top)
  let base (top : ℕ) := sampledCellBase (sites top) anchor B (lineMarkQuota p) (expansionSliceQuota p)
    (sourceTrailMarkQuota (n+3) p) (s*p*(B:ℝ)) true
  let corners (top : ℕ) z := frontierCorners anchor B b top (base top z)
  let inside (top : ℕ) z := frontierCorners_inside (B := B) (top := top) anchor hb (base top z)
  let select (top : ℕ) := fullBoxMomentCoreRule (B := B) (top := top) anchor hb (lineMarkQuota p)
    (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (s*p*(B:ℝ))
  let embed (top : ℕ) (z : CutSample (sites top)) : (sampleVolume (sites top) z).Dart ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  let trial (top : ℕ) (i : Λ) := actualMarkedFullTrial (corners top) (inside top) p (rate i) axis K
  let dual (top : ℕ) (i : Λ) := actualSignedDualCost (sites top) (select top) p (rate i) axis K
  let ideal := ∫ t, idealDecoratedEnergy q axis K K (by omega) t ∂idealDecoratedLaw (n+3) q (K+1)
  have hobs := htrial q rfl anchor axis cuts rate hr
  have ht : OrderedUpper cuts (fun top i => |trial top i-ideal|) (sourceTrialError (n+3) B b K p) :=
    hobs.1
  have hd : OrderedUpper cuts dual D := hdual q rfl anchor axis cuts rate hr embed
    (sourceResidualError (n+3) B b K p) (hobs.2 embed)
  have hBias : |ideal-k| ≤ sourceIdealBias (n+3) K p := by
    have hi := idealDecorated_energy_coefficient (by omega : 3 ≤ n+3) (p := q) hp.1 axis K K (by omega)
    calc
      _ ≤ |ideal-(k-p)|+|(k-p)-k| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [show (k-p)-k = -p by ring,abs_neg,abs_of_nonneg hp.1.le]
        exact add_le_add_left hi p
  have htrial' : OrderedUpper cuts (fun top i => |trial top i-k|) E := by
    intro eps heps
    exact (ht eps heps).mono (fun i hi => hi.mono (fun top hv => by
      apply (abs_sub_le _ _ _).trans
      dsimp only [E]
      linarith only [hv,hBias]))
  have hk : 0 < k := by
    dsimp [k,diluteVariance]
    have hd : (3 : ℝ) ≤ ((n+3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n+3)
    exact mul_pos (by linarith) (div_pos (by linarith) (mul_pos (by linarith) (by linarith)))
  have hres := sourceResidualError_nonneg (n+3) B b K (by omega) p
  have hp0 : 0 < p := hp.1
  have hD : 0 ≤ D := by dsimp [D,A,projectedCellCosts]; positivity
  have hcompare (top : ℕ) (i : Λ) :
      |√(terminalAffineEnergy axis (sites top) p (rate i)) - √(trial top i)| ≤ 2*√(dual top i) :=
    actualFullBox_energy_comparison (B := B) (top := top) anchor hb (lineMarkQuota p)
      (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (s*p*(B:ℝ)) p hp.1 (rate i) axis K
  apply ordered_root_bound_of_trial_dual cuts
    (fun top i => terminalAffineEnergy axis (sites top) p (rate i)) trial dual hk hD _ hcompare htrial' hd
  intro top i
  unfold trial actualMarkedFullTrial
  apply div_nonneg _ (by positivity)
  apply integral_nonneg
  intro z
  apply integral_nonneg
  intro a
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end
end LorentzMirror.Affine.Raw
