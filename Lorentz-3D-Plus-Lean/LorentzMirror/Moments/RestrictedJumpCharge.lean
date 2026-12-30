import LorentzMirror.Moments.OldSubnetworkGeometry

namespace LorentzMirror.Moments.CutVolume

open scoped BigOperators Classical
variable {d : ℕ} {V : CutVolume d} {ω : Environment d} {core : Finset (Site d)}

/-- The directed energy restricted to the physically certified old
straight subnetwork. -/
noncomputable def oldStraightEnergy (mark : Site d → Bool)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) : ℝ :=
  ∑ e ∈ oldStraightEdges O mark,
    ((V.directed ω core O).gradient (DirectedNetwork.zeroExtend u) e)^2

theorem oldStraightEnergy_nonneg (mark : Site d → Bool)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    0 ≤ oldStraightEnergy mark O u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem oldStraightEnergy_double (mark : Site d → Bool)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    (∑ e : V.Jump ω core, if OldSubnetworkEdge mark e then (V.jumpDrop ω core u e)^2 else 0) =
      2 * oldStraightEnergy mark O u := by
  classical
  let E := V.orientedJumpPairEquiv ω core O
  rw [← E.sum_comp, Fintype.sum_prod_type, oldStraightEnergy, oldStraightEdges, Finset.mul_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  have hrev : OldSubnetworkEdge mark (V.reverseJump ω core e.val) ↔
      OldSubnetworkEdge mark e.val := by
    constructor
    · intro h
      simpa only [reverseJump_reverseJump] using h.reverse
    · exact OldSubnetworkEdge.reverse
  have ht : E (e,true) = e.val := rfl
  have hf : E (e,false) = V.reverseJump ω core e.val := rfl
  rw [Fintype.sum_bool]
  simp only [ht,hf,hrev,V.jumpDrop_reverse, neg_sq]
  change _ = if OldSubnetworkEdge mark e.val then 2 * (V.jumpDrop ω core u e.val)^2 else 0
  by_cases h : OldSubnetworkEdge mark e.val <;> simp [h] <;> ring

/-- A finite family of certified labels can only charge the restricted
straight energy. The factor is two because both signs may appear. -/
theorem oldStraightEnergy_charge {F : Type*} [Fintype F] (mark : Site d → Bool)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ)
    (tag : F → V.Jump ω core) (inj : Function.Injective tag)
    (geom : ∀ i, OldSubnetworkEdge mark (tag i)) :
    (∑ i, (V.jumpDrop ω core u (tag i))^2) ≤ 2 * oldStraightEnergy mark O u := by
  classical
  let cost (e : V.Jump ω core) := if OldSubnetworkEdge mark e then (V.jumpDrop ω core u e)^2 else 0
  calc
    _ = ∑ i, cost (tag i) :=
      Finset.sum_congr rfl (fun i _ => (ite_eq_left (geom i)).symm)
    _ = ∑ e ∈ Finset.univ.image tag, cost e :=
      (Finset.sum_image (fun _ _ _ _ h => inj h)).symm
    _ ≤ ∑ e, cost e := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun e _ _ => by by_cases h : OldSubnetworkEdge mark e <;> simp [cost,h] <;> positivity)
    _ = _ := oldStraightEnergy_double mark O u

theorem oldStraightJumpCharge (mark : Site d → Bool)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    V.JumpCharge ω core u (OldSubnetworkEdge mark) (oldStraightEnergy mark O u) := by
  classical
  intro edges geom
  have hs := oldStraightEnergy_charge mark O u (fun e : edges => e.val) Subtype.val_injective
    (fun e => geom e.val e.property)
  exact (le_of_eq (Finset.sum_subtype edges (fun _ => Iff.rfl) _)).trans hs

end LorentzMirror.Moments.CutVolume
