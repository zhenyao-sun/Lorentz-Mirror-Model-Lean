import LorentzMirror.Homogenization.MarkedCellStability

open MeasureTheory Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d B : ℕ} [NeZero B]

local instance {X : Type*} : MeasurableSpace (Finset X) := ⊤
local instance {X : Type*} : MeasurableSingletonClass (Finset X) := ⟨fun _ => trivial⟩

/-- The finite set defined by measurable membership tests is measurable. -/
theorem measurable_filter_observations {Ω X : Type*} [MeasurableSpace Ω] [Countable X]
    (s : Finset X) (p : Ω → X → Prop)
    (hp : ∀ x ∈ s, MeasurableSet {z | p z x}) :
    Measurable (fun z => s.filter (p z)) := by
  apply measurable_to_countable'
  intro t
  have he : (fun z => s.filter (p z)) ⁻¹' {t} =
      ⋂ x : X, {z | x ∈ s ∧ p z x ↔ x ∈ t} := by
    ext z
    simp [Finset.ext_iff]
  rw [he]
  refine MeasurableSet.iInter fun x => ?_
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t
  · simpa [hs,ht] using hp x hs
  · simpa [hs,ht,Set.compl_def] using (hp x hs).compl
  · simp [hs,ht]
  · simp [hs,ht]

private instance (n : ℕ) : Countable (MarkedTestTrail (fun _ : Site d => true) n) :=
  Function.Injective.countable (f := fun w : MarkedTestTrail (fun _ : Site d => true) n => (w.site,w.port)) (by
    intro a b h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    cases a
    cases b
    cases h₁
    cases h₂
    rfl)

set_option maxHeartbeats 1000000 in
/-- At fixed cell geometry each of the four actual base tests is a
measurable event in the joint mark and activity observations. The trail
test quantifies over countably many physical trails with fixed geometry. -/
theorem measurableSet_markedCellGood {Ω : Type*} [MeasurableSpace Ω]
    (lineCap trailCap incompleteCap expansion : ℝ) (box : Finset (Site d)) (corner : Site d)
    (mark : Ω → Site d → Bool) (active : Ω → State d → Prop)
    (hm : ∀ x, Measurable (fun z => mark z x))
    (ha : ∀ a, MeasurableSet {z | active z a}) :
    MeasurableSet {z | MarkedCellGood B lineCap trailCap incompleteCap expansion
      (mark z) box corner (active z)} := by
  have markEvent (x : Site d) (v : Bool) : MeasurableSet {z | mark z x = v} :=
    hm x (measurableSet_singleton v)
  have countMarks {X : Type} [Fintype X] (site : X → Site d) (cap : ℝ) :
      MeasurableSet {z | ((Finset.univ.filter fun i => mark z (site i) = true).card : ℝ) ≤ cap} := by
    let snap (z : Ω) : Finset X := Finset.univ.filter fun i => mark z (site i) = true
    have hSnap : Measurable snap := by
      convert measurable_filter_observations (Finset.univ : Finset X)
        (fun z i => mark z (site i) = true) (fun i _ => markEvent (site i) true) using 1
      funext z
      ext i
      simp [snap]
    exact hSnap (show MeasurableSet {s : Finset X | (s.card : ℝ) ≤ cap} from trivial)
  have complete : Measurable (fun z => completeMarkedLines B corner (active z)) := by
    let p (z : Ω) (L : CutVolume.CellLine d B) :=
      ∀ (k : Fin B) (side : Bool), active z (L.site corner k,L.axis,side)
    have hp (L : CutVolume.CellLine d B) : MeasurableSet {z | p z L} := by
      have he : {z | p z L} = ⋂ k : Fin B, ⋂ side : Bool,
          {z | active z (L.site corner k,L.axis,side)} := by
        ext z
        simp [p]
      rw [he]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun side =>
        ha (L.site corner k,L.axis,side)
    convert measurable_filter_observations (Finset.univ : Finset (CutVolume.CellLine d B)) p
      (fun L _ => hp L) using 1
    funext z
    ext L
    simp [completeMarkedLines,p]
  have contacts : Measurable (fun z => markedCellContacts B corner (mark z)) := by
    convert measurable_filter_observations Finset.univ
      (fun z (e : CutVolume.CellLine.FullContact d B) =>
        mark z (fun j => corner j + (e.2 j).val) = true)
      (fun e _ => markEvent _ true) using 1
    funext z
    ext L
    simp [markedCellContacts]
  have trailform (z : Ω) (n : ℕ) :
      (∀ w : MarkedTestTrail (mark z) n, (∀ i, w.site i ∈ box ∩ markedCellTriple B corner) →
        ((Finset.univ.filter fun i : Fin n => mark z (w.site i.succ) = true).card : ℝ) ≤ trailCap) ↔
      (∀ w : MarkedTestTrail (fun _ : Site d => true) n,
        (∀ i : Fin n, mark z (w.site i.succ) = false → w.port i.succ = w.port i.castSucc) →
        (∀ i, w.site i ∈ box ∩ markedCellTriple B corner) →
        ((Finset.univ.filter fun i : Fin n => mark z (w.site i.succ) = true).card : ℝ) ≤ trailCap) := by
    constructor
    · intro h w hstraight hins
      exact h ⟨w.site,w.port,w.step,w.distinct,hstraight⟩ hins
    · intro h w hw
      exact h ⟨w.site,w.port,w.step,w.distinct,by simp⟩ w.straight hw
  have hLine : MeasurableSet (⋂ L : CutVolume.CellLine d B, {z |
      ((Finset.univ.filter fun k : Fin B => mark z (L.site corner k) = true).card : ℝ) ≤ lineCap}) :=
    MeasurableSet.iInter fun (L : CutVolume.CellLine d B) => countMarks (L.site corner) lineCap
  have hTrail : MeasurableSet {z | ∀ n ≤ B, ∀ w : MarkedTestTrail (mark z) n,
      (∀ i, w.site i ∈ box ∩ markedCellTriple B corner) →
        ((Finset.univ.filter fun i : Fin n => mark z (w.site i.succ) = true).card : ℝ) ≤ trailCap} := by
    have he :
        {z | ∀ n ≤ B, ∀ w : MarkedTestTrail (mark z) n,
          (∀ i, w.site i ∈ box ∩ markedCellTriple B corner) →
            ((Finset.univ.filter fun i : Fin n => mark z (w.site i.succ) = true).card : ℝ) ≤ trailCap} =
        ⋂ n : ℕ, ⋂ _ : n ≤ B, ⋂ w : MarkedTestTrail (fun _ : Site d => true) n,
          {z | (∀ i : Fin n, mark z (w.site i.succ) = false → w.port i.succ = w.port i.castSucc) →
            (∀ i, w.site i ∈ box ∩ markedCellTriple B corner) →
            ((Finset.univ.filter fun i : Fin n => mark z (w.site i.succ) = true).card : ℝ) ≤ trailCap} := by
      ext z
      simp only [mem_ofPred_eq,mem_iInter,trailform]
    rw [he]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun w => ?_
    have hs₀ (i : Fin n) :
        MeasurableSet {z | mark z (w.site i.succ) = false → w.port i.succ = w.port i.castSucc} := by
      by_cases hp : w.port i.succ = w.port i.castSucc
      · simp [hp]
      · simpa [hp,Set.compl_def] using (markEvent (w.site i.succ) false).compl
    let S₀ : Set Ω := {z | ∀ i : Fin n,
      mark z (w.site i.succ) = false → w.port i.succ = w.port i.castSucc}
    have hs : MeasurableSet S₀ := by
      have he : S₀ = ⋂ i : Fin n, {z |
          mark z (w.site i.succ) = false → w.port i.succ = w.port i.castSucc} := by
        ext z
        simp [S₀]
      rw [he]
      exact MeasurableSet.iInter hs₀
    by_cases hi : ∀ i, w.site i ∈ box ∩ markedCellTriple B corner
    · have ht : {z | (∀ i : Fin n, mark z (w.site i.succ) = false → w.port i.succ = w.port i.castSucc) →
          (∀ i, w.site i ∈ box ∩ markedCellTriple B corner) →
          ((Finset.univ.filter fun i : Fin n => mark z (w.site i.succ) = true).card : ℝ) ≤ trailCap} =
        S₀ᶜ ∪ {z | ((Finset.univ.filter fun i : Fin n => mark z (w.site i.succ) = true).card : ℝ) ≤ trailCap} := by
        ext z
        simp only [S₀,mem_ofPred_eq,mem_compl_iff,mem_union]
        tauto
      rw [ht]
      exact hs.compl.union (countMarks (fun i : Fin n => w.site i.succ) trailCap)
    · have ht : {z | (∀ i : Fin n, mark z (w.site i.succ) = false → w.port i.succ = w.port i.castSucc) →
          (∀ i, w.site i ∈ box ∩ markedCellTriple B corner) →
          ((Finset.univ.filter fun i : Fin n => mark z (w.site i.succ) = true).card : ℝ) ≤ trailCap} = univ := by
        ext z
        exact ⟨fun _ => mem_univ _, fun _ _ h => (hi h).elim⟩
      rw [ht]
      exact MeasurableSet.univ
  let plane : Set (Finset (CutVolume.CellLine d B)) := {S |
    ∀ (i j : Fin d), i ≠ j → ∀ offset : Fin d → Fin B,
      ((Finset.univ.filter fun L => cellPlaneLine i j offset L ∧ L ∉ S).card : ℝ) ≤ incompleteCap}
  let expand : Set (Finset (CutVolume.CellLine d B) × Finset (CutVolume.CellLine.FullContact d B)) :=
    {q | ∀ U : Finset (CutVolume.CellLine d B), q.1 ⊆ U →
      ∀ S ⊆ U, 2 * S.card ≤ U.card →
        expansion * S.card ≤
          (contactsCut q.2 CutVolume.CellLine.fullContactTail CutVolume.CellLine.fullContactHead U S).card}
  have hp : MeasurableSet plane := trivial
  have hx : MeasurableSet expand :=
    (Set.to_countable expand).measurableSet
  have he : {z | MarkedCellGood B lineCap trailCap incompleteCap expansion (mark z) box corner (active z)} =
      (⋂ L : CutVolume.CellLine d B, {z |
        ((Finset.univ.filter fun k : Fin B => mark z (L.site corner k) = true).card : ℝ) ≤ lineCap}) ∩
      {z | ∀ n ≤ B, ∀ w : MarkedTestTrail (mark z) n,
        (∀ i, w.site i ∈ box ∩ markedCellTriple B corner) →
        ((Finset.univ.filter fun i : Fin n => mark z (w.site i.succ) = true).card : ℝ) ≤ trailCap} ∩
      (fun z => completeMarkedLines B corner (active z)) ⁻¹' plane ∩
      (fun z => (completeMarkedLines B corner (active z), markedCellContacts B corner (mark z))) ⁻¹' expand := by
    ext z
    simp only [MarkedCellGood,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_preimage,plane,expand]
    tauto
  rw [he]
  exact ((hLine.inter hTrail).inter (complete hp)).inter ((complete.prodMk contacts) hx)

end LorentzMirror.Homogenization
