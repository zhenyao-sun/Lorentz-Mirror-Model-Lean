import LorentzMirror.Homogenization.TerminalLimit

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

/-- A finite pattern on disjoint sets of cut and uncut physical bonds has
its exact product weight. -/
theorem cut_pattern_weight (rate : I) (U C : Finset (PhysicalBond d))
    (hdisj : Disjoint U C) :
    latticeCutLaw d rate {c | (∀ b ∈ U, c b = false) ∧ (∀ b ∈ C, c b = true)} =
      (ENNReal.ofReal (1 - (rate : ℝ))) ^ U.card *
        (ENNReal.ofReal (rate : ℝ)) ^ C.card := by
  classical
  let flags : PhysicalBond d → Bool := fun b => decide (b ∈ C)
  have he : {c : PhysicalBond d → Bool | (∀ b ∈ U, c b = false) ∧ (∀ b ∈ C, c b = true)} =
      Set.pi ((U ∪ C : Finset (PhysicalBond d)) : Set (PhysicalBond d))
        (fun b => {flags b}) := by
    ext c
    change ((∀ b ∈ U, c b = false) ∧ (∀ b ∈ C, c b = true)) ↔
      ∀ b ∈ U ∪ C, c b = flags b
    simp only [Finset.mem_union]
    constructor
    · rintro ⟨hu, hc⟩ b (hb | hb)
      · have h := Finset.disjoint_left.mp hdisj hb
        simpa [flags, h] using hu b hb
      · simpa [flags, hb] using hc b hb
    · intro h
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · have hn := Finset.disjoint_left.mp hdisj hb
        simpa [flags, hn] using h b (Or.inl hb)
      · simpa [flags, hb] using h b (Or.inr hb)
  rw [he, latticeCutLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Finset.prod_union hdisj]
  have hF : bernoulliMeasure true false rate {false} = ENNReal.ofReal (1 - (rate : ℝ)) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem rate (measurableSet_singleton false)
      (by decide) (by simp)]
    change ((unitInterval.toNNReal (unitInterval.symm rate) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((unitInterval.toNNReal (unitInterval.symm rate) : ℝ≥0) : ℝ)
    exact ENNReal.ofReal_coe_nnreal.symm
  have hT : bernoulliMeasure true false rate {true} = ENNReal.ofReal (rate : ℝ) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem rate (measurableSet_singleton true)
      (by simp) (by decide)]
    change ((unitInterval.toNNReal rate : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((unitInterval.toNNReal rate : ℝ≥0) : ℝ)
    exact ENNReal.ofReal_coe_nnreal.symm
  congr 1
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun b hb => ?_
    simpa [flags, Finset.disjoint_left.mp hdisj hb] using hF
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun b hb => ?_
    simpa [flags, hb] using hT

/-- An uncut segment after a cut has distinct physical bonds, even on a
returning orbit. A repeat inside the segment would imply a positive
return to the initial cut within the segment. -/
theorem cut_prefix_bonds_injective (ω : Environment d) (a : State d)
    (cut : PhysicalBond d → Bool) (N : ℕ) (ha : cut (physicalBond a) = true)
    (hprefix : ∀ k, 0 < k → k ≤ N → cut (physicalBond (stateAt ω a k)) = false) :
    Function.Injective (fun k : Fin (N + 1) => physicalBond (stateAt ω a k.val)) := by
  suffices h : ∀ i j, i < j → j ≤ N →
      physicalBond (stateAt ω a i) ≠ physicalBond (stateAt ω a j) by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact (h _ _ hlt (Nat.lt_succ_iff.mp j.isLt) hij).elim
    · exact Fin.ext he
    · exact (h _ _ hgt (Nat.lt_succ_iff.mp i.isLt) hij.symm).elim
  intro i j hij hj heq
  have hcycle : stateAt ω (stateAt ω a i) (j - i) = stateAt ω a i := by
    apply (physicalBond_stateAt_eq_iff ω (stateAt ω a i) (j - i)).mp
    rw [← Retention.stateAt_add, Nat.add_sub_of_le hij.le, heq]
  have hperiod : stateAt ω a (j - i) = a := by
    apply stateAt_injective ω i
    change stateAt ω (stateAt ω a (j - i)) i = stateAt ω a i
    rwa [← Retention.stateAt_add, Nat.add_comm, Retention.stateAt_add]
  have hn := hprefix (j - i) (by omega) (by omega)
  rw [hperiod, ha] at hn
  cases hn

/-- Survival for N physical steps after a root cut is bounded by the
geometric tail. The bound includes returning rays without assuming any
moment of their period. -/
theorem root_cut_survival_le (ω : Environment d) (a : State d) (rate : I) (N : ℕ) :
    latticeCutLaw d rate {c | c (physicalBond a) = true ∧
      ∀ k, 0 < k → k ≤ N → c (physicalBond (stateAt ω a k)) = false} ≤
      ENNReal.ofReal (rate : ℝ) * (ENNReal.ofReal (1 - (rate : ℝ))) ^ N := by
  classical
  let S := {c : PhysicalBond d → Bool | c (physicalBond a) = true ∧
      ∀ k, 0 < k → k ≤ N → c (physicalBond (stateAt ω a k)) = false}
  change latticeCutLaw d rate S ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨c, hc⟩ := hS
    have h := cut_prefix_bonds_injective ω a c N hc.1 hc.2
    let U : Finset (PhysicalBond d) :=
      Finset.univ.image (fun k : Fin N => physicalBond (stateAt ω a (k.val + 1)))
    have hcard : U.card = N := by
      have hi : Function.Injective (fun k : Fin N => physicalBond (stateAt ω a (k.val + 1))) :=
        h.comp (Fin.succ_injective N)
      dsimp [U]
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    have hd : Disjoint U ({physicalBond a} : Finset (PhysicalBond d)) := by
      rw [Finset.disjoint_singleton_right]
      intro he
      obtain ⟨k, _, heq⟩ := Finset.mem_image.mp he
      have hk : (k.succ : Fin (N + 1)) = 0 := h (by simpa only [Fin.val_succ, Fin.val_zero, stateAt_zero] using heq)
      exact Fin.succ_ne_zero _ hk
    have he : S = {c | (∀ b ∈ U, c b = false) ∧
        ∀ b ∈ ({physicalBond a} : Finset (PhysicalBond d)), c b = true} := by
      ext c'
      change (c' (physicalBond a) = true ∧
          ∀ k, 0 < k → k ≤ N → c' (physicalBond (stateAt ω a k)) = false) ↔ _
      simp only [mem_ofPred_eq, Finset.mem_singleton, forall_eq]
      constructor
      · rintro ⟨h0, hp⟩
        refine ⟨fun b hb => ?_, h0⟩
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
        exact hp (k.val + 1) (by omega) (by omega)
      · rintro ⟨hu, h0⟩
        refine ⟨h0, fun k hk hkn => ?_⟩
        have hi : k - 1 < N := by omega
        apply hu
        exact Finset.mem_image.mpr ⟨⟨k - 1, hi⟩, Finset.mem_univ _, by
          rw [show (⟨k - 1, hi⟩ : Fin N).val + 1 = k by dsimp; omega]⟩
    rw [he, cut_pattern_weight rate U _ hd, hcard, Finset.card_singleton, pow_one, mul_comm]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, measure_empty]
    exact bot_le

end LorentzMirror.Homogenization
