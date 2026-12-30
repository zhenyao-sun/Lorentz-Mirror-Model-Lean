import LorentzMirror.Escape.RootLate.ContactPathTail

namespace LorentzMirror.Retention.BoxOrientation

open LorentzMirror.Escape.RootLate LorentzMirror.Retention.ArrowGraph
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known)) (origin : Site d) (width : ℕ)

/-- A uniform certificate on the successful refined assignments
gives the original conditional half-mass on the actual fair slice. -/
theorem inactiveSlice_half_of_failedContactAssignments
    (p : ℝ) (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    (failed : Finset (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments)
    (E : Set (FairProfile region cuts))
    (hbound : ((fairProfileLaw region cuts p)[
      (↑((failed ×ˢ {J}).map (B.contactFairProfile flags known hW origin width)) : Set (FairProfile region cuts)) |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))]).toReal ≤ 1/2)
    (hcert : ∀ Q, Q ∉ failed → B.contactFairProfile flags known hW origin width (Q,J) ∈ E) :
    (1/2:ℝ≥0∞) ≤ (fairProfileLaw region cuts p)[E |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))] := by
  let μ := fairProfileLaw region cuts p
  let Z : Set (FairProfile region cuts) := B.inactiveSlice flags known hW J
  let Y : Set (FairProfile region cuts) := (failed ×ˢ {J}).map (B.contactFairProfile flags known hW origin width)
  let ν := μ[|Z]
  let e := B.contactChoiceEquiv flags known hW origin width
  haveI : IsProbabilityMeasure μ := by
    constructor
    have hm := Measure.map_apply (μ := μ)
      (show Measurable (Sigma.fst : FairProfile region cuts → MarkedProfile region d) from Measurable.of_discrete)
      MeasurableSet.univ
    rw [fairProfileLaw_map_fst,Set.preimage_univ,measure_univ] at hm
    exact hm.symm
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos
  have hsub : Z ⊆ Y ∪ E := by
    intro u hu
    obtain ⟨⟨q,j⟩,hq,rfl⟩ := Finset.mem_map.mp hu
    have hj : j = J := Finset.mem_singleton.mp (Finset.mem_product.mp hq).2
    subst j
    let Q := e.symm q
    have he : B.contactFairProfile flags known hW origin width (Q,J) =
        B.compressedFairProfile flags known hW (q,J) := by
      change B.compressedFairProfile flags known hW (e Q,J) = _
      rw [e.apply_symm_apply]
    by_cases hf : Q ∈ failed
    · exact Or.inl (Finset.mem_map.mpr ⟨(Q,J),
        Finset.mem_product.mpr ⟨hf,Finset.mem_singleton_self _⟩,he⟩)
    · exact Or.inr (he ▸ hcert Q hf)
  have hZ : ν Z = 1 := by
    change μ[Z | Z] = 1
    rw [cond_apply MeasurableSet.of_discrete,Set.inter_self,
      ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]
  have hle : 1 ≤ ν Y + ν E := hZ ▸ (measure_mono hsub).trans (measure_union_le _ _)
  have hh := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩) hle
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_one] at hh
  have hp : (1/2:ℝ) ≤ (ν E).toReal := by
    change (ν Y).toReal ≤ 1/2 at hbound
    linarith
  have hf : ENNReal.ofReal (1/2:ℝ) ≤ ν E := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν E)]
    exact ENNReal.ofReal_le_ofReal hp
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using hf

end LorentzMirror.Retention.BoxOrientation
