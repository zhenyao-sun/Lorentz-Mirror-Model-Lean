module

public import Lorentz.Transport.ResponseGraph
public import Lorentz.NetworkFourPort

@[expose] public section

namespace Lorentz.Transport

open Exposure Network Network.ExposedWire Network.PhysicalEnergy

variable {inside active : Finset Vertex}

noncomputable def activeArcIncidences (ω : Config) (P : Finset (Active inside active)) :
    Finset (Incidence (Wires inside active ω)) :=
  open Classical in Finset.univ.filter fun i ↦
    ∃ a ∈ P, (exterior ω).depart i = .inl a

noncomputable def activeArcResponseIncidences (geo : Geometry) (ω : Config) (P : Finset (Active inside active)) :
    Finset (Incidence (WireIndex geo inside active ω)) :=
  (activeArcIncidences ω P).map
    ((responseOrdinaryWire geo ω).prodMap (Function.Embedding.refl Bool))

private theorem activeArcIncidence_indicator {P : Finset (Active inside active)}
    (a : ExposedVertex inside active) (z : ℝ) :
    (if ∃ k ∈ P, a = .inl k then z else 0) = ∑ k ∈ P, if a = .inl k then z else 0 := by
  classical
  cases a with
  | inl k =>
    by_cases hk : k ∈ P
    · simp [hk, Finset.sum_ite_eq]
    · simp [hk, Finset.sum_ite_eq]
  | inr k => simp

/-- The active stars of the physical arc count exactly its departing
ordinary incidences. Loops contribute both named ends. -/
theorem activeArc_responseEnergy_eq (geo : Geometry) (axis : Bool) (ω : Config)
    (P : Finset (Active inside active)) (u : LabelVertex inside active → ℝ) :
    incidenceEnergy (responseGraph geo axis ω) (activeArcResponseIncidences geo ω P)
      (u ∘ responseVertexLabel geo) = ∑ a ∈ P, activeStar ω u a := by
  classical
  unfold incidenceEnergy activeArcResponseIncidences
  rw [Finset.sum_map]
  unfold activeArcIncidences
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hfalse (e : Wires inside active ω) :
      directedStep (responseGraph geo axis ω) (u ∘ responseVertexLabel geo)
        ⟨responseOrdinaryWire geo ω e,false⟩ ^ 2 = stepSq ω u e := by
    unfold directedStep stepSq
    rw [responseGraph_ordinary]
    rfl
  have htrue (e : Wires inside active ω) :
      directedStep (responseGraph geo axis ω) (u ∘ responseVertexLabel geo)
        ⟨responseOrdinaryWire geo ω e,true⟩ ^ 2 = stepSq ω u e := by
    unfold directedStep stepSq
    rw [responseGraph_ordinary]
    simp only [ite_true, neg_sq]
    rfl
  unfold activeStar
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Fintype.sum_bool, Function.Embedding.coe_prodMap, Prod.map_apply, Function.Embedding.refl_apply]
  change ((if ∃ a ∈ P, headVertex ω e = .inl a then _ else 0) +
    (if ∃ a ∈ P, tailVertex ω e = .inl a then _ else 0)) = _
  rw [hfalse,htrue,activeArcIncidence_indicator,activeArcIncidence_indicator,Finset.sum_add_distrib]
  exact add_comm _ _

end Lorentz.Transport
