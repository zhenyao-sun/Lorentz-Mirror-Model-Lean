import LorentzMirror.Homogenization.PhysicalPalm
import LorentzMirror.Homogenization.TerminalSurvival

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

local instance rootSeparationReadoutSpace : MeasurableSpace (Option (ℕ × State d)) := ⊤
local instance rootSeparationReadoutSingleton : MeasurableSingletonClass (Option (ℕ × State d)) := ⟨fun _ => trivial⟩

/-- The two half-labels of a cut bond on a returning trajectory are on the
same stopped path precisely when the remainder of its first circuit is
uncut. The statement keeps the directed exit label. -/
theorem rootCircuit_readout_eq (ω : Environment d) (a : State d) (q : ℕ)
    (hq : 0 < q) (hr : stateAt ω a q = a)
    (hfirst : ∀ k, 0 < k → k < q → stateAt ω a k ≠ a)
    (cut : PhysicalBond d → Bool) (hc : cut (physicalBond a) = true) :
    (∃ n, terminalReadout ω (infiniteKept cut) a = some (n, a)) ↔
      ∀ k, 0 < k → k < q → cut (physicalBond (stateAt ω a k)) = false := by
  constructor
  · rintro ⟨n, hn⟩ k hk hkl
    obtain ⟨ht, hret⟩ := terminalReadout_eq_some_iff.mp hn
    have hqn : q ≤ n := le_of_not_gt (fun h => hfirst n ht.positive h hret)
    exact (physicalBond_mem_infiniteKept _ _).mp (ht.interior k hk (hkl.trans_le hqn))
  · intro h
    refine ⟨q, terminalReadout_eq_some_iff.mpr ⟨?_, hr⟩⟩
    refine ⟨by simp [hc], hq, by simp [hr, hc], ?_⟩
    exact fun k hk hkl => (physicalBond_mem_infiniteKept _ _).mpr (h k hk hkl)

/-- Exact probability of cutting the root while leaving its two sides on
one piece, for a frozen circuit of known first return time. -/
theorem rootCircuit_samePiece_weight (ω : Environment d) (a : State d) (q : ℕ)
    (hq : 0 < q) (hr : stateAt ω a q = a)
    (hfirst : ∀ k, 0 < k → k < q → stateAt ω a k ≠ a) (rate : I) :
    latticeCutLaw d rate {cut | cut (physicalBond a) = true ∧
      ∃ n, terminalReadout ω (infiniteKept cut) a = some (n, a)} =
      ENNReal.ofReal (rate : ℝ) * ENNReal.ofReal (1 - (rate : ℝ)) ^ (q - 1) := by
  classical
  let label (k : Fin (q - 1)) := physicalBond (stateAt ω a (k.val + 1))
  let U := Finset.univ.image label
  let C : Finset (PhysicalBond d) := {physicalBond a}
  have hroot (k : Fin (q - 1)) : label k ≠ physicalBond a := fun he =>
    hfirst (k.val + 1) (by omega) (by omega) ((physicalBond_stateAt_eq_iff ω a _).mp he)
  have hinj : Function.Injective label := by
    let rootFlag : PhysicalBond d → Bool := fun b => decide (b = physicalBond a)
    have hp (k : ℕ) (hk : 0 < k) (hkl : k ≤ q - 1) :
        rootFlag (physicalBond (stateAt ω a k)) = false := by
      simp only [rootFlag, decide_eq_false_iff_not]
      exact fun he => hfirst k hk (by omega) ((physicalBond_stateAt_eq_iff ω a _).mp he)
    have hh := cut_prefix_bonds_injective ω a rootFlag (q - 1) (by simp [rootFlag]) hp
    exact hh.comp (Fin.succ_injective (q - 1))
  have hU : U.card = q - 1 := by
    simp [U, Finset.card_image_of_injective _ hinj]
  have hUC : Disjoint U C := by
    rw [show C = {physicalBond a} by rfl, Finset.disjoint_singleton_right]
    rintro hb
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hb
    exact hroot k hk
  have he : {cut | cut (physicalBond a) = true ∧
      ∃ n, terminalReadout ω (infiniteKept cut) a = some (n, a)} =
      {cut | (∀ b ∈ U, cut b = false) ∧ (∀ b ∈ C, cut b = true)} := by
    ext cut
    simp only [mem_ofPred_eq, C, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨hc, hr'⟩
      refine ⟨?_, hc⟩
      intro b hb
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      exact (rootCircuit_readout_eq ω a q hq hr hfirst cut hc).mp hr' _ (by omega) (by omega)
    · rintro ⟨hu, hc⟩
      refine ⟨hc, (rootCircuit_readout_eq ω a q hq hr hfirst cut hc).mpr ?_⟩
      intro k hk hkl
      let i : Fin (q - 1) := ⟨k - 1, by omega⟩
      have hi : label i = physicalBond (stateAt ω a k) := by
        dsimp [label, i]
        congr 2
        omega
      exact hu _ (hi ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  rw [he, cut_pattern_weight rate U C hUC, hU]
  simp [C, mul_comm]

/-- Root and at least one further cut on its returning circuit. At positive
rate this event is almost surely the event of two distinct pieces. -/
def separatedCutRoot (ω : Environment d) (a : State d) :
    Set (PhysicalBond d → Bool) :=
  {cut | cut (physicalBond a) = true ∧
    ¬ ∃ n, terminalReadout ω (infiniteKept cut) a = some (n, a)}

theorem rootCircuit_separated_weight (ω : Environment d) (a : State d) (q : ℕ)
    (hq : 0 < q) (hr : stateAt ω a q = a)
    (hfirst : ∀ k, 0 < k → k < q → stateAt ω a k ≠ a) (rate : I) :
    latticeCutLaw d rate (separatedCutRoot ω a) =
      ENNReal.ofReal (rate : ℝ) -
        ENNReal.ofReal (rate : ℝ) * ENNReal.ofReal (1 - (rate : ℝ)) ^ (q - 1) := by
  let S : Set (PhysicalBond d → Bool) := {cut | cut (physicalBond a) = true}
  let T : Set (PhysicalBond d → Bool) := {cut | cut (physicalBond a) = true ∧
    ∃ n, terminalReadout ω (infiniteKept cut) a = some (n, a)}
  have hST : T ⊆ S := fun _ hz => hz.1
  have hT : MeasurableSet T := by
    have hread := (measurable_infiniteTerminalReadout a).comp
      (measurable_const.prodMk measurable_id : Measurable
        (fun cut : PhysicalBond d → Bool => (ω, cut)))
    have hMeas : MeasurableSet S := (measurable_pi_apply (physicalBond a) : Measurable
      (fun cut : PhysicalBond d → Bool => cut (physicalBond a)))
      (measurableSet_singleton true)
    have he : T = S ∩ ⋃ n : ℕ, {cut |
        terminalReadout ω (infiniteKept cut) a = some (n, a)} := by
      ext cut
      simp [T, S]
    rw [he]
    exact hMeas.inter (MeasurableSet.iUnion fun n => hread (measurableSet_singleton (some (n, a))))
  have he : separatedCutRoot ω a = S \ T := by
    ext cut
    simp only [separatedCutRoot, S, T, mem_ofPred_eq, mem_sdiff]
    tauto
  rw [he, measure_sdiff hST hT.nullMeasurableSet (measure_ne_top _ _)]
  rw [show latticeCutLaw d rate S = ENNReal.ofReal (rate : ℝ) from latticeCutLaw_root a rate]
  exact congrArg (fun x => ENNReal.ofReal (rate : ℝ) - x)
    (rootCircuit_samePiece_weight ω a q hq hr hfirst rate)

theorem separatedCutRoot_ae_iff_distinct_exit (ω : Environment d) (a : State d)
    (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ cut ∂latticeCutLaw d rate, cut ∈ separatedCutRoot ω a ↔
      cut (physicalBond a) = true ∧ ∃ n b, b ≠ a ∧
        terminalReadout ω (infiniteKept cut) a = some (n, b) := by
  filter_upwards [all_cut_terminals_have_traversal_ae ω rate hpos] with cut h
  constructor
  · rintro ⟨hc, hne⟩
    obtain ⟨n, hn⟩ := h a hc
    let b := stateAt ω a n
    have hb : terminalReadout ω (infiniteKept cut) a = some (n, b) :=
      terminalReadout_eq_some_iff.mpr ⟨hn, rfl⟩
    exact ⟨hc, n, b, fun he => hne ⟨n, he ▸ hb⟩, hb⟩
  · rintro ⟨hc, n, b, hne, hb⟩
    refine ⟨hc, ?_⟩
    rintro ⟨m, hm⟩
    exact hne (congrArg Prod.snd (Option.some.inj (hb.symm.trans hm)))

theorem nonreturning_separatedCutRoot_weight (ω : Environment d) (a : State d)
    (h : Nonreturning ω a) (rate : I) :
    latticeCutLaw d rate (separatedCutRoot ω a) = ENNReal.ofReal (rate : ℝ) := by
  convert latticeCutLaw_root a rate using 2
  ext cut
  simp only [separatedCutRoot, mem_ofPred_eq, and_iff_left_iff_imp]
  rintro _ ⟨n, hn⟩
  obtain ⟨ht, hr⟩ := terminalReadout_eq_some_iff.mp hn
  exact h n ht.positive hr

end LorentzMirror.Homogenization
