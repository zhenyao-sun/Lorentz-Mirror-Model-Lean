import LorentzMirror.Escape.Retention.PlaneProbePhysicalAtom
import LorentzMirror.Escape.Retention.PlaneProbeParse

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- Integer coordinates adapted to an actual two-plane. Both plane
coordinates and all transverse coordinates are retained. -/
def probePlaneFrame {d k : ℕ} (axis : Fin k ⊕ Bool ≃ Fin d) :
    PlanePosition k →+ Site d where
  toFun z i :=
    match axis.symm i with
    | .inl j => z.2.2 j
    | .inr true => z.1
    | .inr false => z.2.1
  map_zero' := by funext i; cases hi : axis.symm i <;> first | rfl | rename_i b; cases b <;> rfl
  map_add' x y := by funext i; cases hi : axis.symm i <;> simp [Pi.add_apply,hi] <;> rename_i b <;> cases b <;> rfl

theorem probePlaneFrame_injective {d k : ℕ} (axis : Fin k ⊕ Bool ≃ Fin d) :
    Function.Injective (probePlaneFrame axis) := by
  intro x y h
  apply Prod.ext
  · simpa [probePlaneFrame] using congrFun h (axis (.inr true))
  · apply Prod.ext
    · simpa [probePlaneFrame] using congrFun h (axis (.inr false))
    · funext j
      simpa [probePlaneFrame] using congrFun h (axis (.inl j))

def probePlaneCoordinates {d k : ℕ} (axis : Fin k ⊕ Bool ≃ Fin d)
    (x : Site d) : PlanePosition k :=
  (x (axis (.inr true)),x (axis (.inr false)),fun j => x (axis (.inl j)))

theorem probePlaneFrame_coordinates {d k : ℕ} (axis : Fin k ⊕ Bool ≃ Fin d) (x : Site d) :
    probePlaneFrame axis (probePlaneCoordinates axis x) = x := by
  funext i
  have hi := axis.apply_symm_apply i
  cases h : axis.symm i with
  | inl j => simpa [probePlaneFrame,probePlaneCoordinates,h] using congrFun (congrArg (fun q : Fin d => fun _ : Unit => x q) ((congrArg axis h).symm.trans hi)) ()
  | inr b =>
    cases b <;> simpa [probePlaneFrame,probePlaneCoordinates,h] using
      congrArg x ((congrArg axis h).symm.trans hi)

theorem probePlaneCoordinates_normal {d k : ℕ} (axis : Fin k ⊕ Bool ≃ Fin d)
    (i : Fin k) (s : Bool) :
    probePlaneCoordinates axis (Port.displacement (axis (.inl i),s)) =
      (0,0,fun l => if l = i then if s then 1 else -1 else 0) := by
  cases s <;> ext j <;> simp [probePlaneCoordinates,Port.displacement,axis.injective.eq_iff]

theorem probePlaneCoordinates_tangent {d k : ℕ} (axis : Fin k ⊕ Bool ≃ Fin d) (s : Bool) :
    probePlaneCoordinates axis (Port.displacement (axis (.inr true),s)) =
      (if s then 1 else -1,0,0) := by
  cases s <;> ext j <;> simp [probePlaneCoordinates,Port.displacement,axis.injective.eq_iff]

namespace PlaneProbeSeed.ClockPlan

/-- Form the clock plan from the actual chosen departure ports.
The order lists the normal and first tangent selections separately
from all unselected completed flights. The suffix is the actual
fixed word after the completed candidate flights. -/
def fromPhysical {d k u N : ℕ} (axis : Fin k ⊕ Bool ≃ Fin d)
    (order : Fin N ≃ Fin k ⊕ (Unit ⊕ Fin u))
    (depart : Fin N → Port d) (fixedLength : Fin u → ℕ) (tail : List (Port d)) :
    ClockPlan k u N where
  order := order
  normalSign i := (depart (order.symm (.inl i))).2
  tangentSign := (depart (order.symm (.inr (.inl ()) ))).2
  fixedVelocity i := probePlaneCoordinates axis (depart (order.symm (.inr (.inr i)))).displacement
  fixedLength := fixedLength
  tail := tail.map (fun b => probePlaneCoordinates axis b.displacement)

theorem fromPhysical_velocity {d k u N : ℕ} (axis : Fin k ⊕ Bool ≃ Fin d)
    (order : Fin N ≃ Fin k ⊕ (Unit ⊕ Fin u))
    (depart : Fin N → Port d) (fixedLength : Fin u → ℕ) (tail : List (Port d))
    (hn : ∀ i, (depart (order.symm (.inl i))).1 = axis (.inl i))
    (ht : (depart (order.symm (.inr (.inl ())))).1 = axis (.inr true))
    (j : Fin N) :
    (fromPhysical axis order depart fixedLength tail).velocityAt j =
      probePlaneCoordinates axis (depart j).displacement := by
  have hj := order.symm_apply_apply j
  cases h : order j with
  | inl i =>
    have he := (congrArg order.symm h).symm.trans hj
    have hport : depart j = (axis (.inl i),(depart j).2) := by
      apply Prod.ext
      · exact (congrArg (fun z => (depart z).1) he).symm.trans (hn i)
      · rfl
    have hv := probePlaneCoordinates_normal axis i (depart j).2
    conv_rhs => rw [hport]
    rw [hv]
    simp [velocityAt,fromPhysical,h,he]
  | inr v =>
    cases v with
    | inl i =>
      cases i
      have he := (congrArg order.symm h).symm.trans hj
      have hport : depart j = (axis (.inr true),(depart j).2) := by
        apply Prod.ext
        · exact (congrArg (fun z => (depart z).1) he).symm.trans ht
        · rfl
      have hv := probePlaneCoordinates_tangent axis (depart j).2
      conv_rhs => rw [hport]
      rw [hv]
      simp [velocityAt,fromPhysical,h,he]
    | inr i =>
      have he := (congrArg order.symm h).symm.trans hj
      simp [velocityAt,fromPhysical,h,he]

/-- The exact physical word from the plan, read at a deterministic
decision horizon. Frame coordinates commute with cutting the word
at that horizon. -/
def physicalWord {d k u N B M : ℕ} (P : ClockPlan k u N)
    (depart : Fin N → Port d) (tail : List (Port d))
    (s : PlaneProbeSeed k B M) (R : ℕ) : List (Port d) :=
  (((List.ofFn fun j : Fin N => List.replicate (P.lengthAt s j) (depart j)).flatten) ++ tail).take R

theorem fromPhysical_word_displacement {d k u N B M : ℕ}
    (axis : Fin k ⊕ Bool ≃ Fin d) (order : Fin N ≃ Fin k ⊕ (Unit ⊕ Fin u))
    (depart : Fin N → Port d) (fixedLength : Fin u → ℕ) (tail : List (Port d))
    (hn : ∀ i, (depart (order.symm (.inl i))).1 = axis (.inl i))
    (ht : (depart (order.symm (.inr (.inl ())))).1 = axis (.inr true))
    (s : PlaneProbeSeed k B M) (R : ℕ) :
    let P := fromPhysical axis order depart fixedLength tail
    (P.physicalWord depart tail s R).map Port.displacement =
      ((P.flightPrefix s ++ P.tail).take R).map (probePlaneFrame axis) := by
  intro P
  have hv := fromPhysical_velocity axis order depart fixedLength tail hn ht
  have hmap : ∀ j, probePlaneFrame axis (P.velocityAt j) = (depart j).displacement := by
    intro j
    rw [show P.velocityAt j = probePlaneCoordinates axis (depart j).displacement from hv j,
      probePlaneFrame_coordinates]
  simp only [physicalWord,flightPrefix,List.map_take,List.map_append,List.map_flatten,List.map_ofFn,
    List.map_replicate]
  change _ = List.take R (_ ++ (tail.map (fun b => probePlaneCoordinates axis b.displacement)).map _)
  simp [List.map_map,Function.comp_def,probePlaneFrame_coordinates,hmap]

end PlaneProbeSeed.ClockPlan

namespace ClippedUnionExterior

open PlaneProbeSeed ExteriorLinks

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

/-- A physical plane atom for an actual schedule of departure ports.
The clock-plan positions and physical clipped trajectories are
related by the physical coordinate frame, including either sign. -/
theorem classified_clock_schedule_atom_le {k u N B M : ℕ}
    (report : ClippedUnionExterior (width := width) lower positive)
    (axis : Fin k ⊕ Bool ≃ Fin d) (order : Fin N ≃ Fin k ⊕ (Unit ⊕ Fin u))
    (depart : Fin N → Port d) (fixedLength : Fin u → ℕ) (tail : List (Port d))
    (hn : ∀ i, (depart (order.symm (.inl i))).1 = axis (.inl i))
    (j : I) (origin : I → Site d) (offset : Site d)
    (hface : ∀ {a y : (Σ j, ClippedGrid (width j)) × Port d}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    (start : Fin B × Fin B → (Σ j, ClippedGrid (width j)) × Port d)
    (hstart : ∀ a, unionPhysicalSite (lower := lower) (positive := positive) (start a).1 =
      offset + probePlaneFrame axis ((a.1.val : ℤ),(a.2.val : ℤ),0))
    (hcentral : ∀ a, (start a).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (htan : (depart (order.symm (.inr (.inl ())))).1 = axis (.inr true))
    (R : ℕ) (hR : R ≤ B) (eligible : Finset (PlaneProbeSeed k B M))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (t c : ℝ) (ht : t ∈ Set.Ioc 0 1) (hc : 0 ≤ c)
    (target : Site d) :
    let phys := clippedPort (positive j)
    let P := ClockPlan.fromPhysical axis order (fun j => phys (depart j)) fixedLength (tail.map phys)
    let word (s : PlaneProbeSeed k B M) := P.physicalWord depart tail s R
    (∀ s ∈ eligible, P.fixedTime+s.extraLength ≤ R) →
    (∀ s ∈ eligible, freeWordWeight p (word s) (start s.1).2 ≤ c*t^(k+1)*(1-t)^s.extraLength) →
    (∑ s ∈ eligible, (1/(B : ℝ)^2) *
      report.exteriorLinks.wordPayoff p
        (fun x => if unionPhysicalSite (lower := lower) (positive := positive) x.1 = target then 1 else 0)
        (word s) (start s.1)) ≤ c*((1/(B : ℝ)^2)*t^k) := by
  intro phys P word hfinish hweight
  have hn' (i : Fin k) : (phys (depart (order.symm (.inl i)))).1 = axis (.inl i) := hn i
  have hmap (s : PlaneProbeSeed k B M) :
      (word s).map phys = P.physicalWord (fun i => phys (depart i)) (tail.map phys) s R := by
    simp only [word,ClockPlan.physicalWord,List.map_take,List.map_append,List.map_flatten,
      List.map_ofFn,Function.comp_def,List.map_replicate]
  apply report.classified_plane_atom_le P R hR origin hface j offset (probePlaneFrame axis)
    (probePlaneFrame_injective axis) start hstart hcentral word eligible
    (fun s _ => List.length_take_le ..) hfinish _ hp t c ht hc hweight target
  intro s _
  change (word s).map (Port.displacement ∘ phys) = _
  rw [← List.map_map,hmap]
  exact ClockPlan.fromPhysical_word_displacement axis order (fun i => phys (depart i)) fixedLength
    (tail.map phys) hn' htan s R

end ClippedUnionExterior

end LorentzMirror.Retention
