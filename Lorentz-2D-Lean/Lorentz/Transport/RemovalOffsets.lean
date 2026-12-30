module

public import Lorentz.Transport.RemovalOrdinary
public import Lorentz.NetworkEnergyCrossings

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

private theorem isolatedConstant_sum_end (geo : Geometry) (axis : Bool) (ω : Config) :
    (∑ e : Wires inside active ω, wireConstant geo axis ω e) =
      (∑ a : WireEnd inside active, isolatedConstant geo axis (endVertex a) (endVertex (a.other ω))) / 2 := by
  rw [← (endEquiv ω).sum_comp (fun a ↦ isolatedConstant geo axis (endVertex a) (endVertex (a.other ω))),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ← wireConstant_eq_terminalEnds]
  rw [Finset.sum_add_distrib]
  ring

private theorem isolatedConstant_removalVertex (geo : Geometry) (axis : Bool) (x : Active inside active)
    (v w : ExposedVertex inside (active.erase x.val)) :
    isolatedConstant geo axis v w =
      isolatedConstant geo axis (removalVertexEquiv x v).val (removalVertexEquiv x w).val := by
  cases v <;> cases w <;> rfl

/-- Subtracting the physical isolated-terminal constants can only
decrease the upper bound from the trial at a removal. -/
theorem removal_isolated_sum_mono (geo : Geometry) (axis : Bool) (ω : Config) (x : Active inside active)
    (p : Fin 3) :
    let η := switch ω x.val (pairingColor p)
    (∑ e : Wires inside active ω, wireConstant geo axis ω e) ≤
      ∑ e : Wires inside (active.erase x.val) η, wireConstant geo axis η e := by
  intro η
  let C (a : WireEnd inside active) := isolatedConstant geo axis (endVertex a) (endVertex (a.other ω))
  let C' (a : WireEnd inside (active.erase x.val)) :=
    isolatedConstant geo axis (endVertex a) (endVertex (a.other η))
  rw [isolatedConstant_sum_end, isolatedConstant_sum_end]
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  change (∑ a, C a) ≤ ∑ a, C' a
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun a : WireEnd inside active ↦ a.dart.tail ≠ x.val) C
  have hzero : (∑ a : {a : WireEnd inside active // ¬a.dart.tail ≠ x.val}, C a.val) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have he : endVertex a.val = .inl x := (endVertex_eq_inl_iff _ _).mpr (not_ne_iff.mp a.property)
    simp [C,he,isolatedConstant]
  rw [hzero,add_zero] at hsplit
  rw [← hsplit, ← (removalWireEndEquiv x).symm.sum_comp]
  apply Finset.sum_le_sum
  intro a _
  have hagree (e : WireEnd inside active) : e.other η = e.other ω := by
    apply other_agree_inactive
    intro y hy
    have hne : y ≠ x.val := fun he ↦
      (Finset.mem_sdiff.mp hy).2 (he.symm ▸ (Finset.mem_inter.mp x.property).2)
    exact switch_eq_of_ne ω x.val y _ hne
  by_cases hend : (a.val.other ω).dart.tail = x.val
  · have he : endVertex (a.val.other ω) = .inl x := (endVertex_eq_inl_iff _ _).mpr hend
    have hc : C a.val = 0 := by
      unfold C
      rw [he]
      cases endVertex a.val <;> rfl
    rw [hc]
    exact isolatedConstant_nonneg geo axis (endVertex ((removalWireEndEquiv x).symm a))
      (endVertex (((removalWireEndEquiv x).symm a).other η))
  · have hη : (a.val.lastDart η).head ≠ x.val := by
      change (a.val.other η).dart.tail ≠ x.val
      rwa [hagree]
    apply le_of_eq
    unfold C C'
    rw [isolatedConstant_removalVertex geo axis x]
    change _ = isolatedConstant geo axis
      (removalVertexEquiv x (endVertex (survivingWireEnd x.val a.val a.property))).val
      (removalVertexEquiv x (endVertex ((survivingWireEnd x.val a.val a.property).other η))).val
    rw [removalVertexEquiv_endVertex x a.val a.property,
      survivingWireEnd_other_eq η x.val (Finset.mem_inter.mp x.property).1 a.val a.property hη]
    rw [show (removalVertexEquiv x (endVertex (survivingWireEnd x.val (a.val.other η) hη))).val =
      endVertex (a.val.other η) from removalVertexEquiv_endVertex x _ hη, hagree]

end Lorentz.Transport
