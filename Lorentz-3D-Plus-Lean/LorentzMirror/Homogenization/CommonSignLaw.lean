import LorentzMirror.Homogenization.CommonPathSigns
import Mathlib.Probability.UniformOn

open Filter MeasureTheory ProbabilityTheory Function
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- One independent fair bit per globally named physical terminal, used
to sample the common path orientations on all volumes. -/
noncomputable def commonSignLaw (d : ℕ) : Measure (State d → Bool) :=
  Measure.infinitePi (fun _ : State d => uniformOn (Set.univ : Set Bool))

private theorem boolUniform_singleton (b : Bool) :
    uniformOn (Set.univ : Set Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_bool, one_div]
  rfl

/-- Prescribing one bit at each of a finite collection of distinct named
terminals has the exact fair product probability. -/
theorem commonSignLaw_injective_pattern {R : Type*} [Fintype R]
    (key : R ↪ State d) (v : R → Bool) :
    commonSignLaw d {bits | ∀ r, bits (key r) = v r} =
      ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card R := by
  let names := Finset.univ.map key
  let values (a : State d) : Bool :=
    if h : ∃ r, key r = a then v (Classical.choose h) else false
  have hValue (r : R) : values (key r) = v r := by
    unfold values
    let h : ∃ s, key s = key r := ⟨r,rfl⟩
    rw [dite_eq_left h]
    exact congrArg v (key.injective (Classical.choose_spec h))
  have hEvent : {bits : State d → Bool | ∀ r, bits (key r) = v r} =
      Set.pi (names : Set (State d)) (fun a => {values a}) := by
    ext bits
    constructor
    · intro h a ha
      obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp ha
      exact (h r).trans (hValue r).symm
    · intro h r
      have he := h (key r) (Finset.mem_map.mpr ⟨r,Finset.mem_univ _,rfl⟩)
      exact he.trans (hValue r)
  rw [hEvent, commonSignLaw,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [boolUniform_singleton, names, Finset.prod_const, Finset.card_map, Finset.card_univ]

/-- Representatives chosen by the common physical terminal rank,
rather than by an enumeration that can change between boxes. -/
def commonPathRep (V : CutVolume d) (ω : Environment d) (rank : State d → ℕ) :=
  {e : V.Jump ω ∅ // rank (fullJumpTerminalName V ω e) <
    rank (fullJumpTerminalName V ω (V.reverseJump ω ∅ e))}

noncomputable instance (V : CutVolume d) (ω : Environment d) (rank : State d → ℕ) :
    Fintype (commonPathRep V ω rank) := by
  classical
  unfold commonPathRep
  infer_instance

private noncomputable def commonPathKey (V : CutVolume d) (ω : Environment d) (rank : State d → ℕ) :
    commonPathRep V ω rank ↪ State d :=
  ⟨fun r => fullJumpTerminalName V ω r.val,
    fun _ _ h => Subtype.ext (fullJumpTerminalName_injective V ω h)⟩

private theorem pathSigns_eq_of_forward {V : CutVolume d} {ω : Environment d}
    (a b : V.PathSigns ω) (h : a.forward = b.forward) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem sharedPhysicalPathSigns_pattern (V : CutVolume d) (ω : Environment d)
    (rank : State d → ℕ) (hr : Function.Injective rank) (s : V.PathSigns ω) :
    {bits | sharedPhysicalPathSigns V ω rank hr bits = s} =
      {bits | ∀ r : commonPathRep V ω rank,
        bits (commonPathKey V ω rank r) = s.forward r.val} := by
  let key := commonPathKey V ω rank
  ext bits
  constructor
  · intro h r
    have he := congrArg (fun z : V.PathSigns ω => z.forward r.val) h
    exact (ite_eq_left r.property).symm.trans he
  · intro h
    let a := sharedPhysicalPathSigns V ω rank hr bits
    have he : a.forward = s.forward := by
      funext e
      by_cases hlt : rank (fullJumpTerminalName V ω e) <
          rank (fullJumpTerminalName V ω (V.reverseJump ω ∅ e))
      · change sharedPathForward rank bits (fullJumpTerminalName V ω e) _ = _
        rw [sharedPathForward, ite_eq_left hlt]
        exact h ⟨e,hlt⟩
      · have hne : rank (fullJumpTerminalName V ω (V.reverseJump ω ∅ e)) ≠
            rank (fullJumpTerminalName V ω e) :=
          fun he => V.reverseJump_ne ω ∅ e (fullJumpTerminalName_injective V ω (hr he))
        have hlt' := lt_of_le_of_ne (le_of_not_gt hlt) hne
        let r : commonPathRep V ω rank := ⟨V.reverseJump ω ∅ e, by
          rw [V.reverseJump_reverseJump]
          exact hlt'⟩
        change sharedPathForward rank bits (fullJumpTerminalName V ω e) _ = _
        rw [sharedPathForward, ite_eq_right hlt]
        exact (congrArg Bool.not (h r)).trans (by simp [r,s.opposite_forward])
    exact pathSigns_eq_of_forward a s he

theorem measurableSet_sharedPhysicalPathSigns (V : CutVolume d) (ω : Environment d)
    (rank : State d → ℕ) (hr : Function.Injective rank) (s : V.PathSigns ω) :
    MeasurableSet {bits | sharedPhysicalPathSigns V ω rank hr bits = s} := by
  rw [sharedPhysicalPathSigns_pattern V ω rank hr s]
  have h : {bits : State d → Bool | ∀ r : commonPathRep V ω rank,
      bits (commonPathKey V ω rank r) = s.forward r.val} =
      ⋂ r : commonPathRep V ω rank, (fun bits => bits (commonPathKey V ω rank r)) ⁻¹'
        {s.forward r.val} := by ext bits; simp
  rw [h]
  exact MeasurableSet.iInter fun r => measurable_pi_apply _ (measurableSet_singleton _)

/-- Shared bits produce exactly the uniform finite path-sign law. Each
oriented physical path uses one distinct shared bit, so the common
coupling does not impose extra constraints on the finite orientations. -/
theorem sharedPhysicalPathSigns_atom (V : CutVolume d) (ω : Environment d)
    (rank : State d → ℕ) (hr : Function.Injective rank) (s : V.PathSigns ω) :
    commonSignLaw d {bits | sharedPhysicalPathSigns V ω rank hr bits = s} =
      ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card (commonPathRep V ω rank) := by
  rw [sharedPhysicalPathSigns_pattern V ω rank hr s]
  exact commonSignLaw_injective_pattern (commonPathKey V ω rank) (fun r => s.forward r.val)

end LorentzMirror.Homogenization
