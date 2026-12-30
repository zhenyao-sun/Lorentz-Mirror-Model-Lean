module

public import Lorentz.Transport.RemovalWire
public import Lorentz.NetworkPhysicalCircuit

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire
open Network.PhysicalEnergy (Active)
open scoped Classical

variable {inside active : Finset Vertex}

/-- The stopped endpoints after removal are exactly the old physical
endpoints whose tails survive. Their names remain directed bonds. -/
noncomputable def removalWireEndEquiv (x : Active inside active) :
    WireEnd inside (active.erase x.val) ≃ {a : WireEnd inside active // a.dart.tail ≠ x.val} where
  toFun e :=
    ⟨⟨e.dart, fun h ↦ e.atStop ((spliceInterior_erase_mem_iff (Finset.mem_inter.mp x.property).1).mpr
        (Or.inl h)), e.crossesOrInside⟩,
      fun h ↦ e.atStop (h.symm ▸ (spliceInterior_erase_mem_iff
        (Finset.mem_inter.mp x.property).1).mpr (Or.inr rfl))⟩
  invFun e := survivingWireEnd x.val e.val e.property
  left_inv e := WireEnd.dart_injective rfl
  right_inv e := Subtype.ext (WireEnd.dart_injective rfl)

/-- The actual label vertices of the post-removal graph retain every
surviving active site and every named terminal. -/
noncomputable def removalVertexEquiv (x : Active inside active) :
    ExposedVertex inside (active.erase x.val) ≃ RemainingVertex x where
  toFun
  | .inl y => ⟨.inl ⟨y.val, Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp y.property).1, (Finset.mem_erase.mp (Finset.mem_inter.mp y.property).2).2⟩⟩,
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_inter.mp y.property).2).1
        (congrArg Subtype.val (Sum.inl.inj h))⟩
  | .inr y => ⟨.inr ⟨(removalWireEndEquiv x y.val).val, y.property⟩,by intro h; cases h⟩
  invFun y := match hy : y.val with
    | .inl z => .inl ⟨z.val, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp z.property).1,
        Finset.mem_erase.mpr ⟨fun h ↦ y.property (hy.trans (congrArg Sum.inl (Subtype.ext h))),
          (Finset.mem_inter.mp z.property).2⟩⟩⟩
    | .inr z => .inr ⟨survivingWireEnd x.val z.val
        (fun h ↦ z.property (h.symm ▸ (Finset.mem_inter.mp x.property).1)), z.property⟩
  left_inv e := by
    rcases e with z | z
    · rfl
    · exact congrArg Sum.inr (Subtype.ext (WireEnd.dart_injective rfl))
  right_inv e := by
    rcases e with ⟨z | z,h⟩
    · rfl
    · exact Subtype.ext (congrArg Sum.inr (Subtype.ext (WireEnd.dart_injective rfl)))

theorem removalVertexEquiv_endVertex (x : Active inside active)
    (a : WireEnd inside active) (ha : a.dart.tail ≠ x.val) :
    (removalVertexEquiv x (endVertex (survivingWireEnd x.val a ha))).val = endVertex a := by
  unfold endVertex
  have htail : (survivingWireEnd x.val a ha).dart.tail = a.dart.tail := rfl
  split
  · rename_i h
    rw [dif_pos (htail ▸ h)]
    exact congrArg Sum.inl (Subtype.ext rfl)
  · rename_i h
    rw [dif_neg (htail ▸ h)]
    exact congrArg Sum.inr (Subtype.ext (WireEnd.dart_injective rfl))

/-- The outside end of a nonloop spoke is detected by the actual
exposed destination and keeps its name when the central vertex goes. -/
theorem removalSpokeEnd_survives (ω : Config) (x : Active inside active)
    (i : Fin 4) (hi : (exterior ω).arrive (spoke ω x i) ≠ .inl x) :
    ((activeEnd x (directionIndex i)).other ω).dart.tail ≠ x.val := by
  intro he
  apply hi
  rw [arrive_exterior, spoke, Equiv.apply_symm_apply, endVertex_eq_inl_iff]
  exact he

/-- With no loop at a vertex, one real removal pairs the four surviving
outer ends according to the actual local color. This uses the physical
cut traces and the selected pairing of the removed site. -/
theorem removalSpoke_other_pair (ω : Config) (x : Active inside active)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (p : Fin 3) (i : Fin 4) :
    let η := switch ω x.val (pairingColor p)
    let outer (j : Fin 4) := survivingWireEnd x.val ((activeEnd x (directionIndex j)).other ω)
      (removalSpokeEnd_survives ω x j (hloop j))
    (outer i).other η = outer (partner p i) := by
  intro η outer
  let port (j : Fin 4) := activeEnd x (directionIndex j)
  let start := (port i).other ω
  let finish := port (partner p i)
  have hstill (a : WireEnd inside active) : a.other η = a.other ω := by
    apply other_agree_inactive
    intro y hy
    have hne : y ≠ x.val := by
      intro he
      exact (Finset.mem_sdiff.mp hy).2 (he.symm ▸ (Finset.mem_inter.mp x.property).2)
    exact switch_eq_of_ne ω x.val y _ hne
  have hstart : start.other η = port i := (hstill start).trans (WireEnd.other_other (port i) ω)
  have hhead : (start.lastDart η).head = x.val :=
    congrArg (fun a : WireEnd inside active ↦ a.dart.tail) hstart
  have hdir : (start.lastDart η).direction.opposite = directionIndex i :=
    congrArg (fun a : WireEnd inside active ↦ a.dart.direction) hstart
  have hnext : finish.dart = successor η (start.lastDart η) := by
    apply Dart.ext hhead.symm
    change directionIndex (partner p i) = (η (start.lastDart η).head).mate (start.lastDart η).direction.opposite
    rw [hhead, hdir, direction_partner]
    change _ = (switch ω x.val (pairingColor p) x.val).mate _
    rw [switch_at]
  have hfinish : (finish.lastDart η).head ≠ x.val := by
    have h := removalSpokeEnd_survives ω x (partner p i) (hloop (partner p i))
    change (finish.other η).dart.tail ≠ x.val
    rwa [hstill finish]
  have hsp := survivingWireEnd_other_splice η x.val (Finset.mem_inter.mp x.property).1
    start finish (removalSpokeEnd_survives ω x i (hloop i)) hhead hnext hfinish
  change _ = survivingWireEnd x.val (finish.other η) hfinish at hsp
  rw [hsp]
  apply WireEnd.dart_injective
  change (finish.other η).dart = (finish.other ω).dart
  exact congrArg WireEnd.dart (hstill finish)

end Lorentz.Transport
