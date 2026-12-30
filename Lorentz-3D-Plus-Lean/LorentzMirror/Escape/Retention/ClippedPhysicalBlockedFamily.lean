import LorentzMirror.Escape.Retention.ClippedRetiredWordRows

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- All finite chronological prefixes through the probe clock. -/
noncomputable def probeWordsAtMost (d M : ℕ) : Finset (List (Port d)) :=
  (Finset.range (M+1)).biUnion fun n => Finset.univ.image (ProbeWords.ports (d := d) (n := n))

theorem mem_probeWordsAtMost {M : ℕ} {w : List (Port d)} :
    w ∈ probeWordsAtMost d M ↔ w.length ≤ M := by
  constructor
  · intro h
    obtain ⟨n,hn,hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    have hn' := Finset.mem_range.mp hn
    simpa using (Nat.le_of_lt_succ hn')
  · intro h
    exact Finset.mem_biUnion.mpr ⟨w.length,Finset.mem_range.mpr (Nat.lt_succ_of_le h),
      Finset.mem_image.mpr ⟨ProbeWords.ofPorts w,Finset.mem_univ _,ProbeWords.ports_ofPorts w⟩⟩

/-- The actual physical prefix family for all paid blocked turns,
partitioned by the completed flight count. This finite set has
no multiplicity within a given flight count. -/
noncomputable def physicalBlockedFamily (C cap F M : ℕ) (x : FlightVelocity width)
    (old : Finset (ClippedProbeRow (d := d) width)) (n : ℕ) : Finset (List (Port d)) :=
  (probeWordsAtMost d M).filter fun w => Nonempty
    (report.PhysicalBlockedWord C cap n x (fun h => old ∪ report.wordRetiredRows C F x h none) w)

theorem physicalBlockedFamily_mem_of_witness {C cap F M n : ℕ} {x : FlightVelocity width}
    {old : Finset (ClippedProbeRow (d := d) width)} {w : List (Port d)}
    (hlen : w.length ≤ M)
    (hw : report.PhysicalBlockedWord C cap n x (fun h => old ∪ report.wordRetiredRows C F x h none) w) :
    w ∈ report.physicalBlockedFamily C cap F M x old n :=
  Finset.mem_filter.mpr ⟨mem_probeWordsAtMost.mpr hlen,⟨hw⟩⟩

theorem PhysicalBlockedWord.live {C cap n : ℕ} {x : FlightVelocity width} {w : List (Port d)}
    {rows : List (Port d) → Finset (ClippedProbeRow (d := d) width)}
    (h : report.PhysicalBlockedWord C cap n x rows w) :
    report.exteriorLinks.wordArrival w x = some (h.next.1,h.next.2.opposite) := by
  conv_lhs => rw [h.reconstruct,List.append_assoc,report.wordArrival_append_tape]
  rw [LiveFlightTape.wordArrival report h.tape,Option.bind_some,report.wordArrival_append_tape,
    report.straightWord_wordArrival _ _ _ _ h.straightReplay]
  simp [wordArrival,h.move]

theorem sum_biUnion_le_of_nonneg {J B : Type*} [DecidableEq B]
    (S : Finset J) (W : J → Finset B) (cost : B → ℝ) (hcost : ∀ b, 0 ≤ cost b) :
    (∑ b ∈ S.biUnion W, cost b) ≤ ∑ j ∈ S, ∑ b ∈ W j, cost b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
      rw [Finset.biUnion_insert,Finset.sum_insert hj]
      have he : W j ∪ S.biUnion W = W j ∪ (S.biUnion W \ W j) := by
        ext b
        simp
      have hd : Disjoint (W j) (S.biUnion W \ W j) := by
        exact Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁
      rw [he,Finset.sum_union hd]
      exact add_le_add le_rfl
        ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun b _ _ => hcost b)).trans ih)

/-- The union of all actual blocked turn prefixes has the original
geometric charge, independently of the probe decision horizon. -/
theorem physicalBlockedFamily_union_mass_le
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C cap F M : ℕ) (hC : ∀ j i, C ≤ width j i) (hcap : ∀ j i, cap ≤ width j i)
    (hrev : ∀ a b, report.link a = some b → report.link b = some a)
    (x : FlightVelocity width)
    (old : Finset (ClippedProbeRow (d := d) width)) :
    (∑ w ∈ (Finset.range F).biUnion (report.physicalBlockedFamily C cap F M x old),
      report.exteriorLinks.wordPayoff p (fun _ => 1) w x) ≤
      (F : ℝ)*(6*((old.card+(F+1)*(d+2) : ℕ) : ℝ)*freshTransverseProb d p) := by
  refine (sum_biUnion_le_of_nonneg (Finset.range F) _ _
    (fun w => report.exteriorLinks.wordPayoff_nonneg hp _ (fun _ => zero_le_one) w x)).trans ?_
  exact report.physicalBlockedWords_budget_le hd hp C cap F hC hcap hrev x old
    (report.physicalBlockedFamily C cap F M x old)
    (fun n _ w hw => (Finset.mem_filter.mp hw).2)

end LorentzMirror.Retention.ClippedUnionExterior
