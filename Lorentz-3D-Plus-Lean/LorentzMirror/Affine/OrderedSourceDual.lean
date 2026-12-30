import LorentzMirror.Affine.PhysicalAnnealedDual
import LorentzMirror.Affine.OrderedSourceRoute
import LorentzMirror.Affine.OrderedTraceReference

open MeasureTheory Filter Set
open scoped Classical Topology BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale Homogenization
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The exact scaled full-box dual with the source boundary, reference,
and weighted-route budgets already discharged at the common witness
parameters. The residual bound is that of the actual marked trial. -/
theorem eventually_ordered_sourceDual (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) (hgap : 4*(n+3)*(12+30*(n+6)) < b)
    (s : ℝ) (hs : 0 < s) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hdepth : (1/20 : ℝ) < 2-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) (γ : ℝ)
    (hγ : γ < 1/80-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^3))
    (witness : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ)) (ENNReal.ofReal (p^(n+3+2)))) :
    ∃ T U : ℝ, 0 ≤ T ∧ 0 ≤ U ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (q : I), (q : ℝ) = p → ∀ [NeZero (box p)]
      (anchor : Site (n+3)) (axis : Fin (n+3)),
      let B := box p
      let L := lineMarkQuota p
      let slice := expansionSliceQuota p
      let M := sourceTrailMarkQuota (n+3) p
      let K := Affine.depth c p
      let slope := s*p*(B:ℝ)
      let sites (top : ℕ) := cellSites anchor (B*b^top)
      let base (top : ℕ) := sampledCellBase (sites top) anchor B L slice M slope true
      let corners (top : ℕ) z := frontierCorners anchor B b top (base top z)
      let hb₀ : 0 < b := (by positivity : 0 < 16*(3^(n+3)+2)).trans_le hb
      let inside (top : ℕ) z := frontierCorners_inside (B := B) (top := top) anchor hb₀ (base top z)
      let select (top : ℕ) := fullBoxMomentCoreRule (B := B) (top := top) anchor hb₀ L slice M slope
      let A := (projectedCellCosts (n+3) L slope).1
      ∀ {Λ : Type} (cuts : Filter Λ) (rate : Λ → I), Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0) →
      ∀ embed : ∀ top c, (sampleVolume (sites top) c).Dart ↪ ℕ, ∀ residualBound : ℝ,
      OrderedUpper cuts (fun top i => actualMarkedBulkResidual
        (corners top) (inside top) p (rate i) axis K (embed top)) residualBound →
      OrderedUpper cuts (fun top i => actualSignedDualCost (sites top) (select top) p (rate i) axis K)
        (4*(A*residualBound+T*p+U*p^γ)) := by
  have weak : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ)) (ENNReal.ofReal (p^2)) := by
    filter_upwards [witness,Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hw hp
    intro anchor top _
    exact (hw anchor top).mono_decay (ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one hp.1.le hp.2.le (show 2 ≤ n+3+2 by omega)))
  have hb₀ := (by positivity : 0 < 16*(3^(n+3)+2)).trans_le hb
  have hb₃ : 3 ≤ b := (by decide : 3 ≤ 16*2).trans
    ((Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))).trans hb)
  obtain ⟨T,hT,htrace⟩ := eventually_ordered_traceReference_le_density n b hb s hs weak
  obtain ⟨U,hU,hroute⟩ := eventually_ordered_sourceRoute_power n b hb hgap s hs c hc hc1 hdepth γ hγ witness
  obtain ⟨hη,hcov⟩ := fullBoxCovarianceScale_eventually n b 2 s (by norm_num) hs hgap
  refine ⟨T,U,hT,hU,?_⟩
  filter_upwards [htrace,hroute,hcov,actualMarkedTerminalCorrection_source_of_witness n b hb₀ hb s weak,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p htrace hroute hcov hterm hp
  intro q hq _ anchor axis B L slice M K slope sites base corners hpos inside select A Λ cuts rate hr embed Z hres
  obtain ⟨hslice,hslope,hface,hbudget⟩ := hcov
  let D := (2*(n+3) : ℕ)
  let P := (2+2*D*A : ℝ)
  let face : ℕ := B^(n+2)-2*(slice*B^(n+1))
  let R := (16*(n+3 : ℝ)*((10*(projectedCellCosts (n+3) L slope).2+20)/(face : ℝ)))*
    ((B : ℝ)^(n+2))^2/(p*(B : ℝ)^(n+3))
  have hA : 0 ≤ A := by dsimp [A,projectedCellCosts]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have ht := (hterm q hq anchor axis K true).2 cuts rate hr
  have htr := htrace anchor axis cuts rate hr
  have hro := hroute q hq anchor axis cuts rate hr embed
  intro eps heps
  let δ := eps/(4*(A+P+2))
  have hposδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hres δ hposδ,ht δ hposδ,htr δ hposδ,hro δ hposδ] with i hres' ht' htr' hro'
  filter_upwards [hres',ht',htr',hro'] with top hfRes hfTerm hfRef hfRoute
  have hqpos : 0 < (q : ℝ) := hq.symm ▸ hp
  have hf := fullBox_physical_dual n B b top hb₃ anchor q (rate i) hqpos L slice M slope
    hslice hslope axis K hη hface hbudget (embed top)
  rw [hq] at hf
  have hmulA := mul_le_mul_of_nonneg_left hfRes hA
  rw [hq] at hfTerm
  have hmulT := mul_le_mul_of_nonneg_left hfTerm hP
  have herror : 4*(A+P+2)*δ = eps := by
    dsimp [δ]
    field_simp [show 0 < A+P+2 by positivity]
  refine hf.trans ?_
  change 4 * (A * _ + _ + P * _ + R * _) ≤ _
  nlinarith only [hmulA,hmulT,hfRef,hfRoute,herror]

end
end LorentzMirror.Affine.Raw
