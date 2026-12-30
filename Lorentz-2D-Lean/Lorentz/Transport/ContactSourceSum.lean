module

public import Lorentz.Transport.ContactSourceCatalog
public import Lorentz.Transport.ContactOutputBudget

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Function
open scoped Classical

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "I" => Center q hq n j

namespace ContactSourceLane

variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

/-- Score the two physical axis energies of a selected actual output
lane. The charged field is switched, while the old active mask is
preserved by the checked clock edit on the source event. -/
noncomputable def twoAxisCharge (x : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (s : ℝ) (count : ℕ) (small : Bool) (t : I ⊕ I → ℝ)
    (B : Bool → ℕ) (hweak : 0 < (energyGeometry q hq n input.anchor j).weak) : ℝ :=
  if t ∈ x.sourceEvent hv s count small then
    ∑ axis : Bool, (x.contact hv).outputScore (square input.anchor (energyRadius n j))
      (chosenInsertionAtomSample input s x.1.source t).active (energyGeometry q hq n input.anchor j)
      axis hweak (depthScoreCap (moderate q hq n j)) (B axis) Set.univ x.2.2.2.2
  else 0

theorem twoAxisCharge_nonneg (x : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (s : ℝ) (count : ℕ) (small : Bool) (t : I ⊕ I → ℝ)
    (B : Bool → ℕ) (hweak : 0 < (energyGeometry q hq n input.anchor j).weak) :
    0 ≤ x.twoAxisCharge hv s count small t B hweak := by
  unfold twoAxisCharge
  split
  · apply Finset.sum_nonneg
    intro axis _
    unfold RetainedContactChart.SlabContact.outputScore
    dsimp only
    apply add_nonneg (add_nonneg _ (add_nonneg (completedDepthStubScore_nonneg ..) (completedDepthStubScore_nonneg ..)))
    · exact Finset.sum_nonneg fun _ _ ↦ completedResponseHeadScore_nonneg ..
    · apply Finset.sum_nonneg
      intro y _
      unfold activeStar stepSq
      positivity
  · rfl

theorem measurable_twoAxisCharge (x : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ) (small : Bool)
    (B : Bool → ℕ) (hweak : 0 < (energyGeometry q hq n input.anchor j).weak) :
    Measurable (fun t ↦ x.twoAxisCharge hv s count small t B hweak) := by
  let cost (a : SquareSample (square input.anchor (energyRadius n j))) :=
    ∑ axis : Bool, (x.contact hv).outputScore (square input.anchor (energyRadius n j)) a.active
      (energyGeometry q hq n input.anchor j) axis hweak (depthScoreCap (moderate q hq n j)) (B axis) Set.univ x.2.2.2.2
  exact ((measurable_of_finite cost).comp (measurable_chosenInsertionAtomSample input hs hM x.1.source)).ite
    (x.measurableSet_sourceEvent hv s hs hM count small) measurable_const

end ContactSourceLane

set_option maxHeartbeats 700000 in
/-- The complete pointwise source sum for one contributing good
circuit. The actual retained returns at a successful unit embed in
the finite lane catalogue, and each embeds with precisely two
physical output directions. -/
theorem contactSourceChart_charge_le_finite_lanes
    (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (v count : ℕ) (hanchor : input.anchor = 0)
    (x : ContactSourceChart input code v) (s : ℝ) (t : I ⊕ I → ℝ) (small : Bool)
    (ht : t ∈ x.source.clockFiber (startTime q hq n j))
    (hv : 530 ≤ v) (hL : mesh q hq n j ≤ blockSide q hq n j s) (hvL : (2 : ℝ)^v ≤ blockSide q hq n j s)
    (hm : 0 < count) (hcap : (depthScoreCap (moderate q hq n j) : ℝ) ≤ (count : ℝ) / 4)
    (htile : Pairwise fun i j ↦ Disjoint (input.tile i).sites (input.tile j).sites)
    (htag : x.tag ∈ transportCircuits code (square input.anchor (energyRadius n j))
      (chosenInsertionAtomSample input s x.source t).active (fill input.sites input.exterior x.source.field)
      (depthScoreCap (moderate q hq n j)))
    (hgood : ¬ circuitHasBadContactBox input code s v count (x.source.chart t)
      (circuitTrace (fill input.sites input.exterior x.source.field) x.tag))
    (hMark : if small then
      let D := chosenContactClockTest input s (x.source.chart t)
      ∃ i, circuitActiveNominee D.nomination
        ((circuitTrace (fill input.sites input.exterior x.source.field) x.tag).map Dart.head).toFinset (D.observe t).active = some i ∧
        D.nomination i = some x.mark
      else x.mark = 0)
    (B : Bool → ℕ) (hweak : 0 < (energyGeometry q hq n input.anchor j).weak)
    (hB : ∀ axis η, ∀ i l : Network.ExposedVertex (square input.anchor (energyRadius n j))
      (chosenInsertionAtomSample input s x.source t).active,
      32 * (1 + responseResistance (energyGeometry q hq n input.anchor j) axis η hweak i l) ≤ responseBinScale (B axis)) :
    let ω := fill input.sites input.exterior x.source.field
    let inside := square input.anchor (energyRadius n j)
    let active := (chosenInsertionAtomSample input s x.source t).active
    let geo := energyGeometry q hq n input.anchor j
    (count : ℝ) * circuitStarCharge (inside := inside) (active := active) geo ω x.tag ≤
      42498432 * ∑ lane : ContactSourceLane input code v hanchor,
        if lane.1 = x then lane.twoAxisCharge hv s count small t B hweak else 0 := by
  classical
  intro ω inside active geo
  let C := x.chart hanchor
  let cap := depthScoreCap (moderate q hq n j)
  let D := chosenContactClockTest input s (x.source.chart t)
  let P := contactArcHeads inside active (circuitTrace ω x.tag)
  obtain ⟨k,hCount⟩ := x.retainedCount_of_good hanchor s count cap t active
    hL hvL hm hcap htile htag hgood
  obtain ⟨_,_,hIn,hUnique,hPositive,hCap⟩ := Finset.mem_filter.mp htag
  let returns := C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
    (startTime q hq n j) t (active.image (rotateVertex^[C.turn.val]))
  let U (ret : (C.returns k).returns) := Classical.choice (C.exists_slabContact x.circuitInBin hv k ret)
  let smallEdit : InsertionAtomAction I :=
    if h : ∃ i, circuitActiveNominee D.nomination ((circuitTrace ω x.tag).map Dart.head).toFinset (D.observe t).active =
      some i ∧ D.nomination i = some x.mark then .shift h.choose else .unchanged
  let edit (ret : (C.returns k).returns) : InsertionAtomAction I :=
    if small then smallEdit else largeContactAtomAction (rejectedContactNominees D (fun i ↦ t (.inl i))
      (fun i ↦ t (.inr i)) (U ret).physicalSite)
  let lane (p : (C.returns k).returns × Bool) : ContactSourceLane input code v hanchor :=
    ⟨x,k,p.1,edit p.1,p.2⟩
  have hAction (ret : (C.returns k).returns) :
      if small then ∃ i, circuitActiveNominee D.nomination ((circuitTrace ω x.tag).map Dart.head).toFinset
          (D.observe t).active = some i ∧ D.nomination i = some x.mark ∧ edit ret = .shift i
      else x.mark = 0 ∧ edit ret = largeContactAtomAction (rejectedContactNominees D
        (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) (U ret).physicalSite) := by
    by_cases hSmall : small = true
    · rw [if_pos hSmall]
      have h : ∃ i, circuitActiveNominee D.nomination ((circuitTrace ω x.tag).map Dart.head).toFinset (D.observe t).active =
          some i ∧ D.nomination i = some x.mark := by simpa only [hSmall,ite_true] using hMark
      refine ⟨h.choose,h.choose_spec.1,h.choose_spec.2,?_⟩
      unfold edit
      rw [if_pos hSmall]
      exact dite_eq_left h
    · rw [if_neg hSmall]
      refine ⟨by simpa only [if_neg hSmall] using hMark,?_⟩
      exact if_neg hSmall
  have hLane (ret : (C.returns k).returns) (hr : ret ∈ returns) (dir : Bool) :
      t ∈ (lane (ret,dir)).sourceEvent hv s count small :=
    ⟨ht,htag,hgood,hr,hAction ret⟩
  have hin (e : Dart) (he : e ∈ circuitTrace ω x.tag) : e.head ∈ inside ∧ e.tail ∈ inside :=
    ((mem_windowDarts _ _).mp (hIn e he)).symm
  let score (ret : (C.returns k).returns) (axis dir : Bool) :=
    (U ret).outputScore inside active geo axis hweak cap (B axis) Set.univ dir
  have hEach (axis : Bool) := C.retainedCircuitCharge_average input.tile (startTime q hq n j) t
    x.circuitInBin hv hin hUnique hPositive geo axis hweak cap hCap Set.univ (fun _ _ _ _ ↦ Set.mem_univ _)
      (B axis) (hB axis) k count hCount
  have hCost : (count : ℝ) * circuitStarCharge (inside := inside) (active := active) geo ω x.tag ≤
      42498432 * ∑ ret ∈ returns, ∑ axis : Bool, (score ret axis false + score ret axis true) := by
    have he : circuitStarCharge (inside := inside) (active := active) geo ω x.tag = ∑ y ∈ P, H geo ω y := by
      unfold circuitStarCharge P contactArcHeads
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      simp only [mem_circuitActiveHeads,(Finset.mem_inter.mp y.property).2,true_and]
    rw [he]
    unfold H
    rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_comm (s := returns),Finset.mul_sum]
    exact Finset.sum_le_sum fun axis _ ↦ (hEach axis).2
  let pairs := returns ×ˢ (Finset.univ : Finset Bool)
  let lanes := (Finset.univ : Finset (ContactSourceLane input code v hanchor)).filter (fun l ↦ l.1 = x)
  let charge (l : ContactSourceLane input code v hanchor) := l.twoAxisCharge hv s count small t B hweak
  have hInject : Function.Injective lane := by
    intro a b he
    have h₁ := Sigma.mk.inj_iff.mp he
    have h₂ := Sigma.mk.inj_iff.mp (eq_of_heq h₁.2)
    have h₃ := eq_of_heq h₂.2
    exact Prod.ext (congrArg (fun p : (C.returns k).returns × InsertionAtomAction I × Bool ↦ p.1) h₃)
      (congrArg (fun p : (C.returns k).returns × InsertionAtomAction I × Bool ↦ p.2.2) h₃)
  have hSubset : pairs.image lane ⊆ lanes := by
    intro l hl
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hLocal (ret : (C.returns k).returns) (hr : ret ∈ returns) (dir : Bool) :
      charge (lane (ret,dir)) = ∑ axis : Bool, score ret axis dir := by
    unfold charge ContactSourceLane.twoAxisCharge
    rw [if_pos (hLane ret hr dir)]
    rfl
  have hSum : (∑ ret ∈ returns, ∑ axis : Bool, (score ret axis false + score ret axis true)) =
      ∑ l ∈ pairs.image lane, charge l := by
    rw [Finset.sum_image hInject.injOn,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro ret hr
    simp only [hLocal ret hr,Fintype.sum_bool]
    ring
  change _ ≤ 42498432 * ∑ l : ContactSourceLane input code v hanchor, if l.1 = x then charge l else 0
  rw [← Finset.sum_filter]
  exact hCost.trans (mul_le_mul_of_nonneg_left
    (hSum.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hSubset
      (fun l _ _ ↦ l.twoAxisCharge_nonneg hv s count small t B hweak))) (by norm_num))

end Lorentz.Transport
