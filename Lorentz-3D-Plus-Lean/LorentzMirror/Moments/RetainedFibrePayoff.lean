import LorentzMirror.Moments.RetainedExitCoefficients

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open LorentzMirror.Homogenization
open scoped Classical ENNReal BigOperators

variable {d : ℕ} {V : Finset (Site d)} {cuts : Set (PhysicalBond d)}
    (B : BoxOrientation V cuts)

abbrev OutTerminal := {b : B.Out // physicalBond b.val ∉ keptBonds V cuts}

noncomputable instance : Fintype B.OutTerminal := Fintype.ofFinite _

theorem exitTerminal_injective : Function.Injective (fun b : B.OutTerminal =>
    B.exitTerminal b.val b.property) := by
  intro b c h
  have hs := congrArg (fun t : BoxTerminal V cuts => reverseState t.val.val) h
  simp only [exitTerminal, reverseState_reverseState] at hs
  exact Subtype.ext (Subtype.ext hs)

variable (flags : V → Bool) (known : V → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))

/-- The observed fair slice. Both the original graph and the conditional
law here use the fixed cut field. -/
abbrev endpointFibre : Set (FairProfile V cuts) :=
  ↑(Finset.univ.map (B.compressedFairProfile flags known hW))

/-- The terminal payoff at a source, expressed directly using the
original frozen partner. -/
noncomputable def sourceTerminalPayoff (cost : BoxTerminal V cuts → ℝ)
    (a : B.Entry) (u : FairProfile V cuts) : ℝ :=
  cost (boxPartner (profileEnvironment V u.1) (B.entryTerminal a))

/-- The exact decomposition into labelled possible sinks holds on the
physical fibre, even if the compressed arrow goes directly to its sink. -/
theorem sourceTerminalPayoff_eq_sum_on_fibre (cost : BoxTerminal V cuts → ℝ) (a : B.Entry) (u : FairProfile V cuts)
    (hu : u ∈ B.endpointFibre flags known hW) :
    B.sourceTerminalPayoff cost a u =
      ∑ b : B.OutTerminal, ({u | B.ObservedProfile flags known u.1 ∧
        B.SignsAgree u ∧ boxPartner (profileEnvironment V u.1) (B.entryTerminal a) =
          B.exitTerminal b.val b.property} : Set (FairProfile V cuts)).indicator
        (fun _ => cost (B.exitTerminal b.val b.property)) u := by
  obtain ⟨ho,hs⟩ := (B.mem_compressedFairProfile_iff flags known hW u).mp hu
  obtain ⟨⟨Q,I⟩,_,rfl⟩ := Finset.mem_map.mp hu
  let P := (B.compressedCompletionsEquiv flags known hW).symm Q
  have hreal := B.complete_realizes P.val I.val
  obtain ⟨t,ht⟩ := EndsAt.exists_of_reachesSink (P.property.1 (.inr a))
  have hlast {x y : B.Label} (h : EndsAt (P.val.next B.graph) x y) :
      P.val.next B.graph y = none := by
    induction h with
    | terminal h => exact h
    | step _ _ ih => exact ih
  have hnone := (B.next_eq_none_iff (P := P.val)).mp (hlast ht)
  obtain ⟨b,rfl,hb⟩ := B.head_eq_none_iff.mp hnone
  let b₀ : B.OutTerminal := ⟨b,hb⟩
  have hp : boxPartner (profileEnvironment V (B.compressedFairProfile flags known hW (Q,I)).1)
        (B.entryTerminal a) = B.exitTerminal b₀.val b₀.property :=
    B.boxPartner_eq_of_endsAt a b hb hreal ht
  rw [Finset.sum_eq_single b₀]
  · simp [Set.indicator,ho,hs,hp,sourceTerminalPayoff,exitTerminal]
  · intro c _ hcb
    apply Set.indicator_of_notMem
    intro h
    exact hcb (B.exitTerminal_injective (h.2.2.symm.trans hp))
  · simp

/-- The integrated physical source payoff is precisely the weighted
finite sum of all labelled conditional exit coefficients. -/
theorem fairFibre_sourceTerminalPayoff (p : ℝ) (cost : BoxTerminal V cuts → ℝ) (a : B.Entry)
    (hpos : fairProfileLaw V cuts p (B.endpointFibre flags known hW) ≠ 0) :
    let C := B.physicalCompression flags known hW
    (∫ u, B.sourceTerminalPayoff cost a u
      ∂ProbabilityTheory.cond (fairProfileLaw V cuts p) (B.endpointFibre flags known hW)) =
      ∑ b : B.OutTerminal,
        C.graph.supportGraph.connectionValue (B.compressedSource flags known hW a).val
          (B.compressedSink flags known hW b.val b.property).val *
            cost (B.exitTerminal b.val b.property) := by
  intro C
  let F := B.endpointFibre flags known hW
  let μ := ProbabilityTheory.cond (fairProfileLaw V cuts p) F
  let g (b : B.OutTerminal) (u : FairProfile V cuts) :=
    ({u | B.ObservedProfile flags known u.1 ∧ B.SignsAgree u ∧
      boxPartner (profileEnvironment V u.1) (B.entryTerminal a) =
        B.exitTerminal b.val b.property} : Set (FairProfile V cuts)).indicator
        (fun _ => cost (B.exitTerminal b.val b.property)) u
  have hf : ∀ᵐ u ∂ μ, u ∈ F := by
    exact ae_cond_mem F.toFinite.measurableSet
  rw [integral_congr_ae (hf.mono fun u hu => B.sourceTerminalPayoff_eq_sum_on_fibre flags known hW cost a u hu)]
  change (∫ u, ∑ b, g b u ∂μ) = _
  have hi (b : B.OutTerminal) : Integrable (g b) μ :=
    (SimpleFunc.ofFinite (g b)).integrable_of_isFiniteMeasure
  rw [integral_finsetSum Finset.univ (fun b _ => hi b)]
  apply Finset.sum_congr rfl
  intro b _
  unfold g
  rw [integral_indicator (by exact Set.toFinite _ |>.measurableSet), setIntegral_const, smul_eq_mul]
  congr 1
  exact B.fairPhysicalExit_connectionValue flags known hW a b.val b.property p hpos

end LorentzMirror.Retention.BoxOrientation
