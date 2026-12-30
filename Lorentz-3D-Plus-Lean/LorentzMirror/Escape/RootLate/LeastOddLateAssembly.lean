import LorentzMirror.Escape.RootLate.LeastOddRootBox
import LorentzMirror.Escape.RootLate.OriginalRetainedReports
import LorentzMirror.Escape.RootLate.ActualOriginalReportHalf
import LorentzMirror.Escape.RootLate.RetainedRootAssembly
import LorentzMirror.Escape.RootLate.FiniteLateReturnReduction

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Escape.Coefficient
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal Topology

set_option maxHeartbeats 700000 in
/-- The exact nonretention event for the centred root test feeds the
least-odd-width late-return bound. The comparison is on the original
inactive-report law and uses its actual good-exterior witness. -/
theorem leastOddLateRoot_le_of_nonretention (n b : ℕ) (hb : 3 ≤ b) (α β κ D : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hκ : 0 < κ)
    (hκD : 8*(Fintype.card (Port (n+3)):ℝ)*κ*D ≤ 1)
    (M loss : ℝ → ℕ) (h δ : ℝ → ℝ) :
    let gap := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let S := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt gap)+1)^2
    gap < 1 →
    (∀ᶠ p : ℝ in 𝓝[>] 0,
      let width := ClippedProbeScale.box p
      1 ≤ M p ∧ 0 ≤ δ p ∧ α*(M p : ℝ) ≤ h p ∧
      β*(width : ℝ)^(n+2) ≤ (width^(n+2)-2*loss p : ℕ) ∧
      (4 * max S 1) * ((8*(100+1280*((n+3 : ℕ):ℝ)^2/α^2)/β) *
          ((M p : ℝ)/(width:ℝ)^(n+2))) ≤ D*(p*width)/(width:ℝ)^(n+2) ∧
      ∀ above : ℕ,
        let depth := above+1
        let outer : Finset (Site (n+3)) := centeredOddOuter b width depth
        let origin : Site (n+3) := fixedObservationOrigin b 0 width depth (centeredOddCorner width)
        letI : NeZero width := ⟨by
          intro he
          have ho := ClippedProbeScale.odd_box p
          change ClippedProbeScale.box p = 0 at he
          rw [he] at ho
          exact (by decide : ¬ Odd 0) ho⟩
        Coefficient.markedEnvironmentLaw (n+3) p
          {η | ¬ retainedCentreAtLevel (width := width) outer origin b 0 depth (M p) (loss p) (h p) η}
          ≤ ENNReal.ofReal (δ p)) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      environmentLaw (n+3) p (lateRootReturn (by omega : 0 < n+3) (cutoff p)) ≤
        ENNReal.ofReal (δ p + 2*C*(-Real.log p)^64*p^2) := by
  intro gap S hgap hinput
  obtain ⟨C,hC,huniform⟩ := keptLateRoot_retainedReports_eventually (n+3) (by omega) κ hκ
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin, leastOddRootWidth_eventually, hinput, huniform] with
    p hp ⟨hodd,hwidth,hB,hB'⟩ ⟨hM,hδ,hαM,hports,hscale,hprob⟩ huniform
  let width := ClippedProbeScale.box p
  letI : NeZero width := ⟨by change ClippedProbeScale.box p ≠ 0; omega⟩
  let keep (a : ℕ) : Set (Site (n+3)) := ↑(centeredOddOuter (d := n+3) b width (a+1))
  have hmono : Monotone keep := by
    intro i j hij
    let corner : Site (n+3) := centeredOddCorner width
    have hm := monotone_fixedObservationOuter (by omega : 0 < b) (NeZero.pos width) 0 corner
    simpa only [keep, centeredOddOuter, Nat.zero_add] using hm (show i+1 ≤ j+1 by omega)
  have hcover (z : Site (n+3)) : ∃ a, z ∈ keep a := by
    obtain ⟨depth,hd⟩ := eventually_atTop.mp
      (eventually_mem_fixedObservationOuter (by omega : 1 < b) (NeZero.pos width) 0
        (centeredOddCorner width) z)
    refine ⟨depth,?_⟩
    change z ∈ centeredOddOuter b width (depth+1)
    simpa only [centeredOddOuter, Nat.zero_add] using hd (depth+1) (by omega)
  apply lateRootReturn_le_of_keptBounds (by omega) p keep hmono hcover
  intro a
  let depth := a+1
  let outer : Finset (Site (n+3)) := centeredOddOuter b width depth
  let origin : Site (n+3) := fixedObservationOrigin b 0 width depth (centeredOddCorner width)
  let Q := centeredOddLongRootBox (d := n+3) (by omega) hb (show 0 < depth by omega) hwidth hodd
  let reports := retainedCentreReports (width := width) outer origin b 0 depth (M p) (loss p) (h p)
  have hnon : Coefficient.markedEnvironmentLaw (n+3) p
      (rootInactiveReport outer ⁻¹' (reports : Set _))ᶜ ≤ ENNReal.ofReal (δ p) := by
    convert hprob a using 2
    ext η
    exact not_congr (mem_retainedCentreReports_iff outer origin b 0 depth (M p) (loss p) (h p) η)
  have hc : Q.low = scaledCellCorner origin width (fun _ => (b : ℤ)^depth/2) := by
    funext i
    change centeredOddCorner width i = scaledCellCorner origin width (fun _ => (b : ℤ)^depth/2) i
    simp [scaledCellCorner,origin,fixedObservationOrigin]
  have hres := huniform width hB hB' Q outer rfl rfl rfl reports (ENNReal.ofReal (δ p)) hnon
    (fun r hr hpos => by
      obtain ⟨η, hrη, hgood⟩ := (Finset.mem_filter.mp hr).2
      subst r
      have hroot : physicalTileGood b
          (rootCellGood (width := width) (⟨outer,fun _ => false⟩ : CutVolume (n+3))
            origin η (M p) (loss p) (h p)) depth 0 := by simpa only [Nat.zero_add] using hgood.1
      exact centreTile_originalReport_half b depth hb (by omega) origin Q hc rfl η
        (M p) (loss p) (h p) α β p κ D hM hα hβ hαM hports hp hκ hκD
          hgap hscale hroot
          (retainedCentreAtLevel_zero_chain outer origin b depth (M p) (loss p)
            (by omega) (h p) η hgood) hpos)
  change Coefficient.markedEnvironmentLaw (n+3) p (keptLateRoot Q.root (↑outer : Set (Site (n+3))) p) ≤ _
  rw [show 2*C*(-Real.log p)^64*p^2 = 2*(C*(-Real.log p)^64*p^2) by ring,
    ENNReal.ofReal_add hδ (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  simpa only [ENNReal.ofReal_ofNat] using hres

/-- Feed the retained error into the actual late-return window and
then into the all-time coefficient. This implication keeps the
nonretention term separate from the smaller fixed-exterior term. -/
theorem leastOddLateCoefficient_of_error {d : ℕ} (hd : 3 ≤ d)
    (δ : ℝ → ℝ) (hδ : ∀ᶠ p in 𝓝[>] 0, 0 ≤ δ p)
    (hδsmall : Tendsto (fun p => δ p/p) (𝓝[>] 0) (𝓝 0))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      environmentLaw d p (lateRootReturn (by omega : 0 < d) (cutoff p)) ≤
        ENNReal.ofReal (δ p + 2*C*(-Real.log p)^64*p^2)) :
    Tendsto (fun p : ℝ => closureProbability (by omega : 0 < d) p/p) (𝓝[>] 0)
      (𝓝 (closureConstant d)) := by
  obtain ⟨C,hC,hbound⟩ := hbound
  apply closureProbability_limit_of_late hd (by omega)
  have ht := hδsmall.add (rootLate_majorant_div_tendsto (2*C))
  simp only [add_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact div_nonneg ENNReal.toReal_nonneg (show 0 < p from hp).le
  · filter_upwards [self_mem_nhdsWithin,hδ,hbound] with p hp hdp hb
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (add_nonneg hdp (by positivity))] at he
    rw [← add_div]
    exact div_le_div_of_nonneg_right he (show 0 < p from hp).le

end LorentzMirror.Escape.RootLate
