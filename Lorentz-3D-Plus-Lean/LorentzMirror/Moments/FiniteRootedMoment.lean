import LorentzMirror.Homogenization.BoxRestriction
import LorentzMirror.Homogenization.SpatialStationarity

namespace LorentzMirror.Moments

open MeasureTheory Homogenization Retention
open scoped BigOperators Classical

variable {d : ℕ}
local instance finiteRootedReadoutSpace : MeasurableSpace (Option (ℕ × State d)) := ⊤
local instance finiteRootedReadoutSingleton : MeasurableSingletonClass (Option (ℕ × State d)) := ⟨fun _ => trivial⟩

noncomputable section

set_option maxHeartbeats 120000

/-- Power of the difference of actual physical bond midpoints on a
terminal readout. -/
def readoutPower (r : ℝ) (a : State d) : Option (ℕ × State d) → ℝ
  | none => 0
  | some (_,b) => ‖bondMidpoint b - bondMidpoint a‖^r

theorem readoutPower_nonneg (r : ℝ) (a : State d) (v : Option (ℕ × State d)) :
    0 ≤ readoutPower r a v := by
  cases v <;> simp [readoutPower, Real.rpow_nonneg, norm_nonneg]

theorem readoutPower_terminal (r : ℝ) (V : CutVolume d) (ω : Environment d) (t : V.Terminal) :
    readoutPower r (reverseState t.val.state)
      (terminalReadout ω (keptBonds V.sites V.cuts) (reverseState t.val.state)) =
        ‖V.terminalDisplacement ω t‖^r := by
  obtain ⟨n, hn⟩ := terminalReadout_cutVolume V ω t
  rw [hn]
  simp [readoutPower, bondMidpoint_terminal, CutVolume.terminalDisplacement]

/-- Lift the finite sample back to the exact coupled box and compare
each terminal's midpoint payoff with its box readout. -/
theorem sampledTerminalMoment_restrict_eq (r : ℝ) (V : Finset (Site d))
    (z : CutSampleSpace d) :
    let B := sampleVolume V ((restrictCutSample V) z).2
    2 * sampledTerminalMoment V r ((restrictCutSample V) z) =
      ∑ t : B.Terminal, readoutPower r (reverseState t.val.state)
        (terminalReadout z.1 (keptBonds V (cutSet z.2)) (reverseState t.val.state)) := by
  intro B
  have hsites : B.sites = V := rfl
  have hfield (x : Site d) (hx : x ∈ V) :
      z.1 x = extendSample V ((restrictCutSample V) z).1 x := by
    simp [extendSample, restrictCutSample, hx]
  unfold sampledTerminalMoment CutVolume.terminalMoment
  change 2 * ((∑ t : B.Terminal,
    ‖B.terminalDisplacement (extendSample V ((restrictCutSample V) z).1) t‖^r) / 2) = _
  rw [mul_comm 2, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply Finset.sum_congr rfl
  intro t _
  have hread := readoutPower_terminal r B (extendSample V ((restrictCutSample V) z).1) t
  have hk : keptBonds B.sites B.cuts = keptBonds V (cutSet z.2) := keptBonds_restrictCutSample V z
  have ht : (reverseState (reverseState t.val.state)).1 ∈ V := by
    rw [reverseState_reverseState]
    exact t.val.1.property
  rw [hk, terminalReadout_agrees_on_box hfield ht] at hread
  exact hread.symm

theorem readoutPower_shift (r : ℝ) (x : Site d) (a : State d)
    (v : Option (ℕ × State d)) :
    readoutPower r (shiftState x a) (v.map (fun b : ℕ × State d => (b.1, shiftState x b.2))) =
      readoutPower r a v := by
  cases v with
  | none => simp only [Option.map_none, readoutPower]
  | some result =>
    rcases result with ⟨n,b⟩
    simp only [Option.map_some, readoutPower]
    exact congrArg (fun a : Space d => ‖a‖^r)
      ((congrArg₂ Sub.sub (bondMidpoint_shiftState x b) (bondMidpoint_shiftState x a)).trans
        (add_sub_add_left_eq_sub _ _ _))

/-- The finite rooted power at an oriented incoming ray, before the
entry test. Translation moves the ray and box together. -/
def rootedBoxPower (r : ℝ) (V : Finset (Site d)) (s : State d) (z : CutSampleSpace d) : ℝ :=
  readoutPower r s (terminalReadout z.1 (keptBonds V (cutSet z.2)) s)

theorem measurable_rootedBoxPower (r : ℝ) (V : Finset (Site d)) (s : State d) :
    Measurable (rootedBoxPower r V s) :=
  (measurable_of_countable (readoutPower r s)).comp (measurable_boxTerminalReadout s V)

theorem rootedBoxPower_rebase (r : ℝ) (V : Finset (Site d)) (x : Site d)
    (v : Port d) (z : CutSampleSpace d) :
    rootedBoxPower r V (x,v) z =
      rootedBoxPower r (rebaseBox V x) (0,v) (translateCutSample x z) := by
  have he := shiftedTerminalReadout x z.1 (0,v)
    (K := keptBonds (rebaseBox V x) (cutSet (translateCutSample x z).2))
    (L := keptBonds V (cutSet z.2)) (fun b => by
      rw [physicalBond_mem_keptBonds, physicalBond_mem_keptBonds,
        reverseState_shiftState, physicalBond_shiftState]
      simp [translateCutSample, cutSet, shiftState])
  unfold rootedBoxPower
  have hroot : shiftState x (0,v) = (x,v) := by simp [shiftState]
  rw [hroot] at he
  rw [← he]
  simpa only [hroot, translateCutSample, Prod.fst, Prod.snd] using (readoutPower_shift r x (0,v)
    (terminalReadout (translate x z.1) (keptBonds (rebaseBox V x) (cutSet (translateCutSample x z).2)) (0,v)))

/-- For any deterministic interior collection, every nonzero oriented
rooted payoff occurs once in the finite terminal sum. -/
theorem sum_rootedBoxPower_le (r : ℝ) (V U : Finset (Site d)) (z : CutSampleSpace d)
    (hU : U ⊆ V) (hneigh : ∀ x ∈ U, ∀ v : Port d, (reverseState (x,v)).1 ∈ V) :
    (∑ x ∈ U, ∑ v : Port d, rootedBoxPower r V (x,v) z) ≤
      2 * sampledTerminalMoment V r ((restrictCutSample V) z) := by
  let B := sampleVolume V ((restrictCutSample V) z).2
  let roots := (U.product (Finset.univ : Finset (Port d))).filter fun s =>
    z.2 (physicalBond s) = true
  have hzero (s : State d) (hs : s ∈ U.product (Finset.univ : Finset (Port d)))
      (hc : z.2 (physicalBond s) ≠ true) : rootedBoxPower r V s z = 0 := by
    have hkept : physicalBond s ∈ keptBonds V (cutSet z.2) :=
      physicalBond_mem_keptBonds.mpr ⟨hc, hU (Finset.mem_product.mp hs).1,
        hneigh _ (Finset.mem_product.mp hs).1 _⟩
    cases h : terminalReadout z.1 (keptBonds V (cutSet z.2)) s with
    | none => simp [rootedBoxPower, h, readoutPower]
    | some a => exact ((terminalReadout_eq_some_iff.mp h).1.entry hkept).elim
  have hf : ∀ s ∈ roots, ∃ t : B.Terminal, reverseState t.val.state = s := by
    intro s hs
    obtain ⟨hu,hcut⟩ := Finset.mem_filter.mp hs
    have hu' := (Finset.mem_product.mp hu).1
    have hnb := hneigh _ hu' s.2
    let a : B.PortAt := (⟨(reverseState s).1, hnb⟩,(reverseState s).2)
    have hi : physicalBond s ∈ internalBonds V :=
      (physicalBond_mem_internalBonds V s).mpr ⟨hU hu',hnb⟩
    have hcut' : B.cut (physicalBond a.state) = true := by
      change B.cut (physicalBond (reverseState s)) = true
      rw [physicalBond_reverseState]
      simp [B, sampleVolume, restrictCutSample, hi, hcut]
    exact ⟨⟨a, Or.inr hcut'⟩, reverseState_reverseState s⟩
  have hs (s : {s // s ∈ roots}) := Classical.choose_spec (hf s.val s.property)
  let e (s : {s // s ∈ roots}) := Classical.choose (hf s.val s.property)
  rw [← Finset.sum_product (f := fun s : State d => rootedBoxPower r V s z)]
  change (∑ x ∈ U.product (Finset.univ : Finset (Port d)), rootedBoxPower r V x z) ≤ _
  have hsub : roots ⊆ U.product (Finset.univ : Finset (Port d)) := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub (fun s hs hnot => ?_)]
  · rw [sampledTerminalMoment_restrict_eq]
    rw [← Finset.sum_coe_sort roots (fun x => rootedBoxPower r V x z)]
    apply Finset.sum_le_sum_of_injOn e
    · intro s _ t _ he
      exact Subtype.ext ((hs s).symm.trans ((congrArg (fun a : B.Terminal => reverseState a.val.state) he).trans (hs t)))
    · exact Finset.subset_univ _
    · intro s _
      change rootedBoxPower r V s.val z ≤ rootedBoxPower r V (reverseState (e s).val.state) z
      rw [hs s]
    · intro t _ _
      exact readoutPower_nonneg _ _ _
  · exact hzero s hs (fun h => hnot (Finset.mem_filter.mpr ⟨hs,h⟩))

end
end LorentzMirror.Moments
