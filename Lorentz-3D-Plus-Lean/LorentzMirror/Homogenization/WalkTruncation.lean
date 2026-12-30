import LorentzMirror.Escape.Retention.CompressReports
import LorentzMirror.Moments.ActualAssignment
import LorentzMirror.Escape.Retention.PathMass
import LorentzMirror.Moments.DurationLimit

open Filter
open scoped BigOperators Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

section Finite

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

/-- The first moment of the live sampled length is nondecreasing in the
tape horizon, since the additional choices only append live jumps. -/
theorem sampledFirstLength_monotone (hs : G.ReachesSink) (a : Option I) :
    Monotone (fun n => G.sampledDuration (fun k => (k : ℝ)) n a) := by
  have h : ∀ n x, G.sampledDuration (fun k => (k : ℝ)) n (some x) ≤
      G.sampledDuration (fun k => (k : ℝ)) (n + 1) (some x) := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [G.sampledDuration_zero, G.sampledDuration_one_succ hs]
      simp [DirectedNetwork.walkPayoff, G.sampledDuration_zero]
    | succ n ih =>
      intro x
      rw [G.sampledDuration_one_succ hs, G.sampledDuration_one_succ hs]
      apply add_le_add_right
      unfold DirectedNetwork.walkPayoff
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y)
        (G.killedTransition_nonneg x y)
  cases a with
  | none => simp [G.sampledDuration_cemetery hs, Monotone]
  | some x => exact monotone_nat_of_le_succ fun n => h n x

/-- The finite sampled walk probability of using more than the specified
number of arrows from one source, with the initial arrow included. -/
noncomputable def sourceTail (G : DirectedNetwork I T E) (e : E) (M n : ℕ) : ℝ :=
  G.sampledDuration (fun k => if M < 1 + k then 1 else 0) n
    (DirectedNetwork.interiorOption (G.head e))

omit [Fintype I] in
/-- Every finite sampled source contributes a nonnegative duration-tail
probability. -/
theorem sourceTail_nonneg (hs : G.ReachesSink) (e : E) (M n : ℕ) :
    0 ≤ sourceTail G e M n := by
  unfold sourceTail DirectedNetwork.sampledDuration
  refine Finset.sum_nonneg fun z _ => mul_nonneg ?_ (by dsimp only; split <;> norm_num)
  exact ChoiceTape.weight_nonneg G.outgoingStep G.outgoingChoiceWeight
    (G.outgoingChoiceWeight_nonneg hs) _ _ _

/-- First-moment tail bound summed over any selected set of actual source
arrows, without replacing their different terminal positions. -/
theorem sourceTail_sum_le [DecidableEq E] (hg : G.ReachesGround) (hb : G.Balanced)
    (S : Finset E) (hS : S ⊆ G.sourceArrows) (M n : ℕ) :
    (∑ e ∈ S, sourceTail G e M n) ≤ (Fintype.card E : ℝ) / (M + 1) := by
  let hs := G.reachesSink_of_balanced hb hg
  have hMono : Monotone (G.sourceDuration (fun k => (k : ℝ))) := by
    intro j k hjk
    unfold DirectedNetwork.sourceDuration
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [Nat.cast_add, Nat.cast_one, G.sampledDuration_add, G.sampledDuration_const hs]
    exact add_le_add_right (sampledFirstLength_monotone G hs _ hjk) _
  obtain ⟨_, _, hlim, _⟩ := G.sourceDuration_limits hg hb
  have hCount (j : ℕ) : G.sourceDuration (fun k => (k : ℝ)) j ≤ Fintype.card E := by
    rw [G.sourceCount_add_sum_outDegree] at hlim
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_atTop.mpr ⟨j, fun _ h => hMono h⟩)
  have hM : 0 < (M : ℝ) + 1 := by positivity
  have hOne (e : E) :
      sourceTail G e M n ≤
        G.sampledDuration (fun k => ((1 + k : ℕ) : ℝ)) n
          (DirectedNetwork.interiorOption (G.head e)) / (M + 1) := by
    unfold sourceTail DirectedNetwork.sampledDuration
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (ChoiceTape.weight_nonneg G.outgoingStep
      G.outgoingChoiceWeight (G.outgoingChoiceWeight_nonneg hs) _ _ _)
    dsimp only
    split
    · rename_i h
      rw [le_div_iff₀ hM, one_mul]
      exact_mod_cast (show M + 1 ≤ 1 + G.outgoingLiveLength n
        (DirectedNetwork.interiorOption (G.head e)) z by omega)
    · positivity
  calc
    _ ≤ ∑ e ∈ G.sourceArrows, sourceTail G e M n :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun e _ _ => sourceTail_nonneg G hs e M n
    _ ≤ G.sourceDuration (fun k => (k : ℝ)) n / (M + 1) := by
      unfold DirectedNetwork.sourceDuration
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun e _ => hOne e
    _ ≤ _ := div_le_div_of_nonneg_right (hCount n) hM.le

end Finite

/-- Uniform aggregate tail bound for the actual oriented cut walk.
Selecting a subset permits counting a fixed offset at most once per
retained cell before dividing by the number of cells. -/
theorem physical_sourceTail_sum_le {d : ℕ} (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (s : V.PathSigns ω) (M n : ℕ) :
    let O := V.orientationFromSigns ω core s
    let G := V.directed ω core O
    ∀ S : Finset (V.Arrow ω core O), S ⊆ G.sourceArrows →
      (∑ e ∈ S, sourceTail G e M n) ≤ (4 * (d : ℝ) * V.sites.card) / (M + 1) := by
  classical
  dsimp only
  intro S hS
  let O := V.orientationFromSigns ω core s
  let G := V.directed ω core O
  apply (sourceTail_sum_le G (V.reachesGround ω core O)
    (V.orientationFromSigns_balanced ω core s) S hS M n).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast V.arrow_count_le ω core O

/-- A uniform cell root and a fixed candidate label per cell obey the
same tail bound after summing only the roots where the candidate exists.
The source-label map must be injective on those roots. -/
theorem physical_root_walk_tail_le {d : ℕ} (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (s : V.PathSigns ω) (M n : ℕ) {R : Type*}
    (cells good : Finset R)
    (source : R → V.Arrow ω core (V.orientationFromSigns ω core s))
    (hinj : Set.InjOn source good)
    (hsource : ∀ r ∈ good, source r ∈
      (V.directed ω core (V.orientationFromSigns ω core s)).sourceArrows) :
    (∑ r ∈ good, sourceTail (V.directed ω core (V.orientationFromSigns ω core s)) (source r) M n) / cells.card ≤
      (4 * (d : ℝ) * V.sites.card / (M + 1)) / cells.card := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_image (f := fun e => sourceTail
    (V.directed ω core (V.orientationFromSigns ω core s)) e M n) hinj]
  apply physical_sourceTail_sum_le V ω core s M n
  intro e he
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
  exact hsource r hr

section Assigned

open LorentzMirror.Retention

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  (G : ArrowGraph V E) (P : G.AcyclicAssignments)

/-- The actual finite first-return arrow labels followed from a source. -/
noncomputable def assignedWalkArrows (a : E) : Finset E := by
  classical
  exact Finset.univ.filter (P.val.Follows G a)

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
private theorem follows_source_eq {a b : E} (hb : G.tail b = none)
    (h : P.val.Follows G a b) : a = b := by
  unfold ArrowGraph.DirectedAssignment.Follows at h
  cases h with
  | refl => rfl
  | @tail x b _ hx =>
    unfold ArrowGraph.DirectedAssignment.next at hx
    split at hx
    · contradiction
    · exact ((P.val.pair _).property (by rw [Option.some.inj hx, hb])).elim

/-- Distinct source paths use disjoint labelled jumps. Acyclicity and
uniqueness of the predecessor give this even for sources with a common
interior entrance. -/
theorem assignedWalkArrows_pairwise_disjoint (S : Finset E)
    (hS : ∀ a ∈ S, G.tail a = none) :
    (S : Set E).PairwiseDisjoint (assignedWalkArrows G P) := by
  classical
  intro a ha b hb hab
  change Disjoint (assignedWalkArrows G P a) (assignedWalkArrows G P b)
  rw [Finset.disjoint_left]
  intro e he hf
  have h₁ := (Finset.mem_filter.mp he).2
  have h₂ := (Finset.mem_filter.mp hf).2
  have hEnd := ((G.terminalOf_eq_iff P.val P.property).mpr (Or.inl h₁)).trans
    ((G.terminalOf_eq_iff P.val P.property).mpr (Or.inl h₂)).symm
  rcases (G.terminalOf_eq_iff P.val P.property).mp hEnd with ht | ht
  · exact hab (follows_source_eq G P (hS b hb) ht)
  · exact hab (follows_source_eq G P (hS a ha) ht).symm

/-- True labelled trajectories with more than M jumps can occur at no
more than the total arrow count divided by M+1 selected sources. -/
theorem assignedWalk_tail_card_le (S : Finset E) (hS : ∀ a ∈ S, G.tail a = none) (M : ℕ) :
    ((S.filter (fun a => M < (assignedWalkArrows G P a).card)).card : ℝ) ≤
      (Fintype.card E : ℝ) / (M + 1) := by
  classical
  let large := S.filter fun a => M < (assignedWalkArrows G P a).card
  have hdisj := assignedWalkArrows_pairwise_disjoint G P large
    (fun a ha => hS a (Finset.mem_filter.mp ha).1)
  have hsum : large.card * (M + 1) ≤ Fintype.card E := by
    calc
      _ = ∑ _ ∈ large, (M + 1) := by simp
      _ ≤ ∑ a ∈ large, (assignedWalkArrows G P a).card :=
        Finset.sum_le_sum fun a ha => Nat.succ_le_of_lt (Finset.mem_filter.mp ha).2
      _ = (large.biUnion (assignedWalkArrows G P)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_univ _
  change (large.card : ℝ) ≤ _
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hsum

end Assigned

/-- The true-route tail bound for the physical assignment of the signed
cut graph. Arrows are counted on the actual first-return network. -/
theorem physical_assignedWalk_tail_card_le {d : ℕ} (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (s : V.PathSigns ω) (M : ℕ) :
    let O := V.orientationFromSigns ω core s
    let G := V.physicalGraph ω core s
    let P : G.AcyclicAssignments := ⟨V.physicalAssignment ω core s,
      V.physicalAssignment_acyclic ω core s⟩
    ∀ S : Finset (V.Arrow ω core O), (∀ a ∈ S, G.tail a = none) →
      ((S.filter (fun a => M < (assignedWalkArrows G P a).card)).card : ℝ) ≤
        (4 * (d : ℝ) * V.sites.card) / (M + 1) := by
  classical
  dsimp only
  intro S hS
  let O := V.orientationFromSigns ω core s
  let G := V.physicalGraph ω core s
  let P : G.AcyclicAssignments := ⟨V.physicalAssignment ω core s, V.physicalAssignment_acyclic ω core s⟩
  apply (assignedWalk_tail_card_le G P S hS M).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast V.arrow_count_le ω core O

end LorentzMirror.Homogenization
