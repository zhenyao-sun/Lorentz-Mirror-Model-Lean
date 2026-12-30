module

public import Lorentz.Transport.ResponseCompletedLaw

@[expose] public section

namespace Lorentz.Transport

open Exposure Network Network.ExposedWire Network.PhysicalEnergy Adaptive
open scoped Classical

variable {inside active : Finset Vertex} {ω η : Config}

/-- The same physical incoming port, named in the other completion of
the inactive wire graph. -/
noncomputable def responseIncidenceEquiv (h : ∀ x ∈ spliceInterior inside active, ω x = η x) :
    Incidence (Wires inside active ω) ≃ Incidence (Wires inside active η) :=
  (outputWireEquiv h).prodCongr (Equiv.refl Bool)

theorem responseIncidenceEquiv_end (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (d : Incidence (Wires inside active ω)) : endEquiv η (responseIncidenceEquiv h d) = endEquiv ω d :=
  outputWireEquiv_end h d.1 d.2

theorem responseIncidenceEquiv_arrive (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (d : Incidence (Wires inside active ω)) :
    (exterior η).arrive (responseIncidenceEquiv h d) = (exterior ω).arrive d := by
  rw [arrive_exterior,arrive_exterior,responseIncidenceEquiv_end,other_agree_inactive _ h]

private theorem responseIncidenceEquiv_head (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (d : Incidence (Wires inside active ω)) :
    activeHead η (responseIncidenceEquiv h d) = activeHead ω d := by
  unfold activeHead
  rw [responseIncidenceEquiv_arrive]

private theorem responseIncidenceEquiv_forward (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (d : Incidence (Wires inside active ω)) (c : Fin 3) :
    actualForward η (responseIncidenceEquiv h d) c = responseIncidenceEquiv h (actualForward ω d c) := by
  unfold actualForward
  rw [responseIncidenceEquiv_arrive,responseIncidenceEquiv_end,other_agree_inactive _ h]
  cases ha : (exterior ω).arrive d with
  | inr a => rfl
  | inl a =>
    apply (endEquiv η).injective
    rw [Equiv.apply_symm_apply,responseIncidenceEquiv_end,Equiv.apply_symm_apply]

private theorem responseIncidenceEquiv_run (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (d : Incidence (Wires inside active ω)) (color : ExposedVertex inside active → Fin 3) (n : ℕ) :
    (portTrace η).trace.run ⟨responseIncidenceEquiv h d,∅⟩ color n =
      ⟨responseIncidenceEquiv h ((portTrace ω).trace.run ⟨d,∅⟩ color n).dart,
        ((portTrace ω).trace.run ⟨d,∅⟩ color n).seen⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let s := (portTrace ω).trace.run ⟨d,∅⟩ color n
    let t : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active η)) :=
      ⟨responseIncidenceEquiv h s.dart,s.seen⟩
    change (portTrace η).trace.step ((portTrace η).trace.run ⟨responseIncidenceEquiv h d,∅⟩ color n) color = _
    rw [ih]
    change (portTrace η).trace.step t color =
      ⟨responseIncidenceEquiv h ((portTrace ω).trace.step s color).dart,
        ((portTrace ω).trace.step s color).seen⟩
    have hf : (portTrace η).trace.freshHead t = (portTrace ω).trace.freshHead s := by
      change (activeHead η (responseIncidenceEquiv h s.dart)).filter _ = (activeHead ω s.dart).filter _
      rw [responseIncidenceEquiv_head]
    unfold TraceNetwork.step TraceNetwork.advance
    rw [hf]
    cases hh : (portTrace ω).trace.freshHead s with
    | none => rfl
    | some y =>
      simp only [chosenColor]
      exact congrArg (fun dart ↦ TraceNetwork.State.mk dart (insert y s.seen))
        (responseIncidenceEquiv_forward h s.dart (color y))

private theorem responseGraph_form_eq_of_visible (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (f g : ResponseVertex geo inside active → ℝ) :
    form (responseGraph geo axis ω) f g = form (responseGraph geo axis η) f g := by
  let e : WireIndex geo inside active ω ≃ WireIndex geo inside active η :=
    (((outputWireEquiv h).prodCongr (Equiv.refl (Fin 3))).sumCongr (Equiv.refl (GridWire geo inside))).sumCongr
      (Equiv.refl (Active inside active))
  have he k : responseGraph geo axis η (e k) = responseGraph geo axis ω k := by
    rcases k with (⟨p,i⟩ | p) | a
    · have ht : (exterior η).tail (outputWireEquiv h p) = (exterior ω).tail p :=
        congrArg endVertex (outputWireEquiv_end h p false)
      have hh : (exterior η).head (outputWireEquiv h p) = (exterior ω).head p :=
        congrArg endVertex (outputWireEquiv_end h p true)
      change responseOrdinaryBlock geo axis η (outputWireEquiv h p,i) = responseOrdinaryBlock geo axis ω (p,i)
      simp only [responseOrdinaryBlock,tailVertex,headVertex,ht,hh]
    · rfl
    · rfl
  unfold form
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [he]

private theorem canonicalResponse_of_eq {A : Type*} {P Q : A → Prop} (h : P = Q)
    (a : ∃ x, P x) (b : ∃ x, Q x) : a.choose = b.choose := by
  subst Q
  rfl

theorem responseResistance_eq_of_visible (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) (x y : ExposedVertex inside active) :
    responseResistance geo axis ω hweak x y = responseResistance geo axis η hweak x y := by
  have hu : unitVoltage (responseGraph geo axis ω) (responseGraph_isGrounded geo axis ω hweak) (.inl x) (.inl y) =
      unitVoltage (responseGraph geo axis η) (responseGraph_isGrounded geo axis η hweak) (.inl x) (.inl y) := by
    unfold unitVoltage
    apply canonicalResponse_of_eq
    funext f
    simp only [IsUnitCurrent,IsResponse,responseGraph_form_eq_of_visible h geo axis]
  unfold responseResistance effectiveResistance
  rw [hu,← form_self,← form_self,responseGraph_form_eq_of_visible h geo axis]

private theorem responseGroundVoltage_eq_of_visible (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) (d : Incidence (Wires inside active ω)) :
    responseGroundVoltage geo axis ω hweak d =
      responseGroundVoltage geo axis η hweak (responseIncidenceEquiv h d) := by
  unfold responseGroundVoltage
  apply canonicalResponse_of_eq
  funext f
  simp only [IsResponse,responseIncidenceEquiv_arrive,responseGraph_form_eq_of_visible h geo axis]

private theorem responseStartCost_eq_of_visible (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (d : Incidence (Wires inside active ω)) :
    responseStartCost geo axis ω d = responseStartCost geo axis η (responseIncidenceEquiv h d) := by
  unfold responseStartCost
  rw [responseIncidenceEquiv_arrive,outputEnergy_minimizer_eq_of_visible h geo axis]
  have ht : (exterior η).tail (outputWireEquiv h d.1) = (exterior ω).tail d.1 :=
    congrArg endVertex (outputWireEquiv_end h d.1 false)
  have hh : (exterior η).head (outputWireEquiv h d.1) = (exterior ω).head d.1 :=
    congrArg endVertex (outputWireEquiv_end h d.1 true)
  change (if ((exterior ω).arrive d).isLeft then stepSq ω (minimizer geo axis η) d.1 else 0) =
    (if ((exterior ω).arrive d).isLeft then stepSq η (minimizer geo axis η) (outputWireEquiv h d.1) else 0)
  simp only [stepSq,tailVertex,headVertex,ht,hh]

/-- The full response event is independent of how active pairings are
stored in the reference field. They are read only from the completion
colors of the named incoming path. -/
theorem physicalResponseEvent_eq_of_visible (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) (d : Incidence (Wires inside active ω))
    (n : ℕ) (z : ℝ) (color : ExposedVertex inside active → Fin 3) :
    physicalResponseEvent geo axis ω hweak d n z color ↔
      physicalResponseEvent geo axis η hweak (responseIncidenceEquiv h d) n z color := by
  have hRes (a b : ExposedVertex inside active) :
      effectiveResistance (responseGraph geo axis ω) (responseGraph_isGrounded geo axis ω hweak)
        (.inl a) (.inl b) =
      effectiveResistance (responseGraph geo axis η) (responseGraph_isGrounded geo axis η hweak)
        (.inl a) (.inl b) := responseResistance_eq_of_visible h geo axis hweak a b
  unfold physicalResponseEvent Exterior.PortTrace.largeIncidenceEvent
  simp only [responseIncidenceEquiv_run h d color,responseIncidenceEquiv_arrive,
    ← responseGroundVoltage_eq_of_visible h geo axis hweak d, ← hRes]

/-- Charge a response at a marked physical port to the same score used
in the finite output law's active-erased reference field. -/
theorem responseEnvelope_eq_of_visible (h : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) (n B : ℕ)
    (d : Incidence (Wires inside active ω)) (color : ExposedVertex inside active → Fin 3) :
    responseEnvelope geo axis ω hweak n B d color =
      responseEnvelope geo axis η hweak n B (responseIncidenceEquiv h d) color := by
  unfold responseEnvelope
  rw [responseStartCost_eq_of_visible h geo axis d]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold responseEnvelopeCharge
  rw [responseStartCost_eq_of_visible h geo axis d,
    propext (physicalResponseEvent_eq_of_visible h geo axis hweak d n _ color)]

/-- Sum the fixed-port envelopes entering this marked active head.
The output clock atom can read the head even when its active mask
varies across that atom's clock fiber. -/
noncomputable def completedResponseHeadScore (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) (n B : ℕ)
    (ω : Config) (y : Vertex) : ℝ :=
  let base := depthReference (inside ∩ active) ω
  ∑ d : Incidence (Wires inside active base),
    if ∃ a : ↥(inside ∩ active), a.val = y ∧ (exterior base).arrive d = .inl a then
      responseEnvelope geo axis base hweak n B d (completionColors ω)
    else 0

theorem completedResponseHeadScore_nonneg (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) (n B : ℕ)
    (ω : Config) (y : Vertex) : 0 ≤ completedResponseHeadScore inside active geo axis hweak n B ω y := by
  unfold completedResponseHeadScore
  apply Finset.sum_nonneg
  intro d _
  split
  · exact responseEnvelope_nonneg _ _ _ _ _ _ _ _
  · rfl

theorem sum_completedResponseHeadScores_le (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) (n B : ℕ) (ω : Config) :
    (∑ y ∈ inside, completedResponseHeadScore inside active geo axis hweak n B ω y) ≤
      responseFillingScore inside active geo axis hweak n B (depthReference (inside ∩ active) ω)
        (fun x ↦ ω x.val) := by
  let base := depthReference (inside ∩ active) ω
  let portCost (d : Incidence (Wires inside active base)) :=
    responseEnvelope geo axis base hweak n B d (completionColors ω)
  unfold completedResponseHeadScore responseFillingScore
  rw [fill_depthReference_self,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  change (∑ y ∈ inside, if ∃ a : ↥(inside ∩ active), a.val = y ∧ (exterior base).arrive d = .inl a then
    portCost d else 0) ≤ portCost d
  cases hd : (exterior base).arrive d with
  | inr a =>
    simp only [Sum.inr_ne_inl, and_false, exists_false, if_false, Finset.sum_const_zero]
    exact responseEnvelope_nonneg _ _ _ _ _ _ _ _
  | inl a =>
    have hy : a.val ∈ inside := (Finset.mem_inter.mp a.property).1
    have hs (y : Vertex) : (∃ b : ↥(inside ∩ active), b.val = y ∧ .inl a = (.inl b : ExposedVertex inside active)) ↔
        y = a.val := by
      constructor
      · rintro ⟨b,hb,he⟩
        exact hb.symm.trans (congrArg Subtype.val (Sum.inl.inj he).symm)
      · rintro rfl
        exact ⟨a,rfl,rfl⟩
    simp only [hs,Finset.sum_ite_eq',hy,if_true,le_rfl]

/-- A registered physical response uses the fixed scores of its
arrival heads in the completed output measure. -/
theorem physicalArcResponse_le_completedHeads (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (hweak : 0 < geo.weak) (n B : ℕ)
    (P : PhysicalResponseArc (inside := inside) (active := active) ω (completionColors ω))
    (l r : Active inside active) (hl : (exterior ω).arrive P.left = .inl l)
    (hr : (exterior ω).arrive P.right = .inl r)
    {Y : ℝ} (hY : 0 ≤ Y) (hupper : Y ≤ responseBinScale B) (horizon : P.length ≤ n + 1)
    (hfoldL : ∃ i ≤ P.length, Y ≤ 32 * (1 + responseResistance geo axis ω hweak
      ((exterior ω).arrive P.left) (responseArrival ω P.left (completionColors ω) i)))
    (hfoldR : ∃ i ≤ P.length, Y ≤ 32 * (1 + responseResistance geo axis ω hweak
      ((exterior ω).arrive P.right) (responseArrival ω P.right (completionColors ω) i))) :
    physicalArcResponse geo axis ω hweak P Y ≤
      completedResponseHeadScore inside active geo axis hweak n B ω l.val +
      completedResponseHeadScore inside active geo axis hweak n B ω r.val := by
  let base := depthReference (inside ∩ active) ω
  have hag (x : Vertex) (hx : x ∈ spliceInterior inside active) : ω x = base x :=
    (fill_visible _ _ _ (fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).2)).symm
  have hport (d : Incidence (Wires inside active ω)) (a : Active inside active)
      (ha : (exterior ω).arrive d = .inl a) :
      responseEnvelope geo axis ω hweak n B d (completionColors ω) ≤
        completedResponseHeadScore inside active geo axis hweak n B ω a.val := by
    rw [responseEnvelope_eq_of_visible hag]
    let e := responseIncidenceEquiv hag d
    let cost (k : Incidence (Wires inside active base)) := if ∃ x : ↥(inside ∩ active),
      x.val = a.val ∧ (exterior base).arrive k = .inl x then
      responseEnvelope geo axis base hweak n B k (completionColors ω) else 0
    change responseEnvelope geo axis base hweak n B e (completionColors ω) ≤ ∑ k, cost k
    have h := Finset.single_le_sum (f := cost) (fun k (_ : k ∈ Finset.univ) ↦ by
      unfold cost
      split
      · exact responseEnvelope_nonneg _ _ _ _ _ _ _ _
      · rfl) (Finset.mem_univ e)
    have he : ∃ x : ↥(inside ∩ active), x.val = a.val ∧ (exterior base).arrive e = .inl x :=
      ⟨a,rfl,(responseIncidenceEquiv_arrive hag d).trans ha⟩
    simpa only [cost,if_pos he] using h
  exact (physicalArcResponse_le_envelopes geo axis ω hweak n B P hY hupper horizon hfoldL hfoldR).trans
    (add_le_add (hport _ _ hl) (hport _ _ hr))

end Lorentz.Transport
