module

public import Lorentz.CanonicalRankGeometry
public import Lorentz.ExtremalWalk
public import Lorentz.BackwardSupportCatalog

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.BackwardMoments

/-- A lost rank has an actual west support at the minimum abscissa of its
circuit. The subwalk from that extreme to the eastern mark uses only the
confined circuit, with each of its vertices on the inner side. -/
theorem rankLoss_west_support {u v cap : ℕ} {ω : Config} {i : Fin cap}
    (hu : 1 ≤ (2 ^ u / 8 : ℕ)) (huv : u ≤ v) (hloss : ω ∈ rankLoss u v cap i) :
    ∃ tag, rankTag u cap ω i = some tag ∧ tag.head ∈ smallCut u ∧ Periodic ω tag ∧
      (∀ d ∈ circuitTrace ω tag, d.head ∈ outerCut v ∧ d.tail ∈ outerCut v) ∧
      ∃ near far : Vertex, near ∈ outerCut v ∧ far ∈ outerCut v ∧
        near.1 ≤ -((2 ^ u : ℕ) : ℤ) - 1 ∧ far.1 = ((2 ^ u : ℕ) : ℤ) + 1 ∧
        (∀ d ∈ circuitTrace ω tag, near.1 ≤ d.tail.1 ∧ near.1 ≤ d.head.1) ∧
        ∃ arc : List Dart, EdgeWalk near arc far ∧
          (∀ d ∈ arc, d ∈ circuitTrace ω tag) ∧
          ∀ d ∈ arc, near.1 ≤ d.tail.1 ∧ near.1 ≤ d.head.1 := by
  obtain ⟨tag,htag,hsmall,hp,hconf,first,hfirst,last,hlast,hx₁,hx₂⟩ :=
    rankLoss_circuit_spans_middle hu huv hloss
  let l := circuitTrace ω tag
  have hwalk : EdgeWalk tag.tail l tag.tail := circuitTrace_walk hp
  have hm : first.tail ∈ walkVertices tag.tail l :=
    (hwalk.dart_endpoints_mem_walkVertices hfirst).1
  have hf : last.head ∈ walkVertices tag.tail l :=
    (hwalk.dart_endpoints_mem_walkVertices hlast).2
  obtain ⟨near,hn,_,_,_,hmin,_⟩ := hwalk.min_coordinate_suffix Prod.fst
  have hNear : near ∈ outerCut v := by
    rcases List.mem_cons.mp hn with rfl | hn
    · have ht : tag ∈ l := List.mem_of_head? (circuitTrace_head hp)
      exact (hconf tag ht).2
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hn
      exact (hconf d hd).1
  obtain ⟨arc,ha,hd,hi⟩ := hwalk.closed_supporting_arc Prod.fst near last.head hn hf hmin
  refine ⟨tag,htag,hsmall,hp,hconf,near,last.head,hNear,(hconf last hlast).1,
    hx₁ ▸ hmin first.tail hm,hx₂,?_,arc,ha,hd,hi⟩
  intro d h
  exact (hwalk.dart_endpoints_mem_walkVertices h).imp (hmin _) (hmin _)

end Lorentz.Geometry
