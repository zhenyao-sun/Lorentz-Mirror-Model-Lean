module

public import Lorentz.Transport.ResponseGraph

@[expose] public section

namespace Lorentz.Transport

open Exposure Network Network.ExposedWire Network.PhysicalEnergy

variable {inside active : Finset Vertex}

private theorem groundVoltage_split {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (hG : IsGrounded G) (a b : V) (fa fb : V → ℝ)
    (ha : IsResponse G (fun g ↦ g a) fa) (hb : IsResponse G (fun g ↦ g b) fb) :
    effectiveResistance G hG a b = (fa a - fa b) + (fb b - fb a) := by
  let u := unitVoltage G hG a b
  have hu := unitVoltage_isUnitCurrent G hG a b
  have hea : u a = fa a - fa b :=
    (ha u).symm.trans ((form_symm G fa u).trans (hu fa))
  have heb : u b = fb a - fb b :=
    (hb u).symm.trans ((form_symm G fb u).trans (hu fb))
  rw [effectiveResistance, hu.energy_eq]
  change u a - u b = _
  linarith only [hea, heb]

/-- The directed walk starts on the fixed incoming wire, before the
first active pairing is read. -/
noncomputable def responseArrival (ω : Config) (d : Incidence (Wires inside active ω))
    (color : ExposedVertex inside active → Fin 3) (k : ℕ) : ExposedVertex inside active :=
  (exterior ω).arrive ((portTrace ω).trace.run ⟨d, ∅⟩ color k).dart

/-- The two directed realizations of a listed physical arc. Its initial
costs are the fixed entering wires, and each reverse walk reaches the
opposite endpoint. -/
structure PhysicalResponseArc (ω : Config) (color : ExposedVertex inside active → Fin 3) where
  left : Incidence (Wires inside active ω)
  right : Incidence (Wires inside active ω)
  length : ℕ
  leftActive : ((exterior ω).arrive left).isLeft = true
  rightActive : ((exterior ω).arrive right).isLeft = true
  leftFinish : responseArrival ω left color length = (exterior ω).arrive right
  rightFinish : responseArrival ω right color length = (exterior ω).arrive left
  reverseArrival : ∀ j ≤ length,
    responseArrival ω left color j = responseArrival ω right color (length - j)

noncomputable def responseResistance (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) (a b : ExposedVertex inside active) : ℝ :=
  effectiveResistance (responseGraph geo axis ω) (responseGraph_isGrounded geo axis ω hweak)
    (.inl a) (.inl b)

noncomputable def responseStep (geo : Geometry) (axis : Bool) (ω : Config)
    (d : Incidence (Wires inside active ω)) : ℝ :=
  let u := minimizer (inside := inside) (active := active) geo axis ω
  u (.inl ((exterior ω).arrive d)) - u (.inl ((exterior ω).depart d))

theorem responseStep_sq_eq_cost_of_active (geo : Geometry) (axis : Bool) (ω : Config)
    (d : Incidence (Wires inside active ω)) (hd : ((exterior ω).arrive d).isLeft = true) :
    responseStep geo axis ω d ^ 2 = responseStartCost geo axis ω d := by
  rcases d with ⟨e, s⟩
  unfold responseStartCost responseStep stepSq
  rw [ite_eq_left hd]
  cases s
  · change (minimizer geo axis ω (.inl (headVertex ω e)) -
        minimizer geo axis ω (.inl (tailVertex ω e))) ^ 2 = _
    ring
  · rfl

noncomputable def physicalArcResponse (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) {color : ExposedVertex inside active → Fin 3}
    (arc : PhysicalResponseArc ω color) (Y : ℝ) : ℝ :=
  responseCharge Y
    (responseResistance geo axis ω hweak ((exterior ω).arrive arc.left) ((exterior ω).arrive arc.right))
    (responseStep geo axis ω arc.left) (responseStep geo axis ω arc.right)

theorem physicalArcResponse_small_le (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) {color : ExposedVertex inside active → Fin 3}
    (arc : PhysicalResponseArc ω color) {Y : ℝ} (hY : 0 ≤ Y) (hsmall : Y ≤ 2048) :
    physicalArcResponse geo axis ω hweak arc Y ≤
      4096 * (responseStartCost geo axis ω arc.left + responseStartCost geo axis ω arc.right) := by
  unfold physicalArcResponse
  exact (small_responseCharge_le hY hsmall).trans_eq (by rw [
    responseStep_sq_eq_cost_of_active geo axis ω _ arc.leftActive,
    responseStep_sq_eq_cost_of_active geo axis ω _ arc.rightActive])

/-- A large realized charge is assigned to the two fixed directed starts
of its actual physical arc. The response witnesses may depend on the
whole output, but both dominating events use only fixed-start walks. -/
theorem physicalArcResponse_large_le (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) {color : ExposedVertex inside active → Fin 3}
    (arc : PhysicalResponseArc ω color) {Y z : ℝ} (n : ℕ) (hlen : arc.length ≤ n + 1)
    (hz : 64 ≤ z) (hY : z ≤ Y) (hbin : Y ≤ 2 * z)
    (hleft : ∃ j ≤ arc.length, Y ≤ 32 * (1 + responseResistance geo axis ω hweak
      ((exterior ω).arrive arc.left) (responseArrival ω arc.left color j)))
    (hright : ∃ j ≤ arc.length, Y ≤ 32 * (1 + responseResistance geo axis ω hweak
      ((exterior ω).arrive arc.right) (responseArrival ω arc.right color j))) :
    physicalArcResponse geo axis ω hweak arc Y ≤ 4 * z *
      (eventWeight (physicalResponseEvent geo axis ω hweak arc.left n z color)
        (responseStartCost geo axis ω arc.left) +
       eventWeight (physicalResponseEvent geo axis ω hweak arc.right n z color)
        (responseStartCost geo axis ω arc.right)) := by
  let G := responseGraph (inside := inside) (active := active) geo axis ω
  let R := effectiveResistance G (responseGraph_isGrounded geo axis ω hweak)
  let a := (Sum.inl ((exterior ω).arrive arc.left) : ResponseVertex geo inside active)
  let b := (Sum.inl ((exterior ω).arrive arc.right) : ResponseVertex geo inside active)
  let fl := responseGroundVoltage geo axis ω hweak arc.left
  let fr := responseGroundVoltage geo axis ω hweak arc.right
  let P (d : Incidence (Wires inside active ω)) : Set (ResponseVertex geo inside active) :=
    {y | ∃ j ≤ arc.length, Sum.inl (responseArrival ω d color j) = y}
  have hsplit : R a b = (fl a - fl b) + (fr b - fr a) :=
    groundVoltage_split G _ a b fl fr (responseGroundVoltage_isResponse geo axis ω hweak _)
      (responseGroundVoltage_isResponse geo axis ω hweak _)
  have hsym (x y : ResponseVertex geo inside active) : R x y = R y x :=
    Exterior.PortTrace.effectiveResistance_symm_local G _ x y
  have hdom (d : Incidence (Wires inside active ω)) (endp : ResponseVertex geo inside active)
      (hend : Sum.inl (responseArrival ω d color arc.length) = endp) :
      let x := (Sum.inl ((exterior ω).arrive d) : ResponseVertex geo inside active)
      let f := responseGroundVoltage geo axis ω hweak d
      incidenceBinEvent (P d) R x z Y (R x endp) (f x - f endp) →
        physicalResponseEvent geo axis ω hweak d n z color := by
    intro x f h
    rw [← hend] at h
    exact (portTrace ω).incidenceBinEvent_imp_largeIncidenceEvent G Sum.inl
      (responseGraph_isGrounded geo axis ω hweak) ⟨d, ∅⟩ n z Y arc.length hlen f color h
  have hbound (P₀ Q₀ : Prop) (hPQ : P₀ → Q₀) {w : ℝ} (hw : 0 ≤ w) :
      eventWeight P₀ w ≤ eventWeight Q₀ w := by
    classical
    by_cases hp : P₀
    · simp [eventWeight, hp, hPQ hp]
    · by_cases hq : Q₀ <;> simp [eventWeight, hp, hq, hw]
  have hfoldl : ∃ y ∈ P arc.left, Y ≤ 32 * (1 + R a y) := by
    obtain ⟨j,hj,hy⟩ := hleft
    exact ⟨_, ⟨j,hj,rfl⟩, hy⟩
  have hfoldr : ∃ y ∈ P arc.right, Y ≤ 32 * (1 + R b y) := by
    obtain ⟨j,hj,hy⟩ := hright
    exact ⟨_, ⟨j,hj,rfl⟩, hy⟩
  have hsame : P arc.left = P arc.right := by
    ext y
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨arc.length - j, Nat.sub_le _ _, (congrArg Sum.inl (arc.reverseArrival j hj)).symm.trans he⟩
    · rintro ⟨j,hj,he⟩
      refine ⟨arc.length - j, Nat.sub_le _ _, ?_⟩
      rw [arc.reverseArrival _ (Nat.sub_le _ _), Nat.sub_sub_self hj]
      exact he
  rw [← hsame] at hfoldr
  have hand := responseCharge_dominated_by_incidence_bin (P arc.left) R a b
    (I := responseStep geo axis ω arc.left) (J := responseStep geo axis ω arc.right)
    hz hY hbin hsplit hfoldl hfoldr
  rw [responseStep_sq_eq_cost_of_active geo axis ω _ arc.leftActive,
    responseStep_sq_eq_cost_of_active geo axis ω _ arc.rightActive] at hand
  refine hand.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith))
  · exact hbound _ _ (hdom arc.left b (congrArg Sum.inl arc.leftFinish))
      (responseStartCost_nonneg geo axis ω _)
  · apply hbound _ _ _ (responseStartCost_nonneg geo axis ω _)
    rw [hsame, hsym a b]
    exact hdom arc.right a (congrArg Sum.inl arc.rightFinish)

end Lorentz.Transport
