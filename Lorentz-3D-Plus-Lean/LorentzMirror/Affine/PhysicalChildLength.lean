import LorentzMirror.Affine.ExteriorSignBridge
import LorentzMirror.Affine.RawErasedEdges
import LorentzMirror.Affine.FiniteTrial
import LorentzMirror.Affine.IdealKernel

open scoped Classical

namespace LorentzMirror.Affine

open Moments DirectedNetwork

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))

private theorem coordinate_activeTail_inl (e : V.Jump ω core) (x : V.PortAt)
    (hx : e.val.val = .inl x) (axis : Fin d) :
    V.coordinate ω core axis (V.activeTail ω core e) = x.1.val axis := by
  have h : V.tail ω core e = .inl x.1 := congrArg V.endpoint hx
  unfold Moments.CutVolume.activeTail
  split
  · rename_i y he
    rw [h] at he
    exact congrArg (fun z : V.sites => (z.val axis : ℝ)) (Sum.inl.inj he).symm
  · rename_i y he
    rw [h] at he
    contradiction

/-- The physical displacement from the two actual endpoint darts,
including for an arrow selected in the reverse of the raw scan. -/
theorem displacement_of_site_darts (O : V.Orientation ω core) (e : V.Arrow ω core O) (x y : V.PortAt)
    (hx : e.val.val.val = .inl x) (hy : (V.reverseJump ω core e.val).val.val = .inl y)
    (axis : Fin d) :
    V.displacement ω core O axis e = (y.1.val axis : ℝ) - x.1.val axis := by
  change V.coordinate ω core axis (V.activeTail ω core (V.reverseJump ω core e.val)) -
    V.coordinate ω core axis (V.activeTail ω core e.val) = _
  rw [coordinate_activeTail_inl V ω core _ y hy,coordinate_activeTail_inl V ω core _ x hx]

end CutVolume

namespace Raw

variable {d : ℕ}

/-- Every accepted live child discovery is the true labelled jump of that
geometric length through the retained core. Its signed orientation is
the one used by the actual physical layer, and its increment is the
kinetically scaled raw length in the corresponding direction. -/
theorem physical_child_scan_arrow (V : Moments.CutVolume d) (cutoff : ℕ) (s₀ : SearchState d)
    (base : List Bool) (task : RayTask d) (rest : List (RayTask d))
    (hp : (replay cutoff s₀ base).pending = task :: rest) (hd : task.distance = 1)
    (n : ℕ) (hn : 1 + n < cutoff)
    (η : Site d → Bool × Matching d) (core : Finset (Site d))
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hcore : ∀ x ∈ core, (η x).1 = true)
    (hreport : PhysicalReport (query cutoff s₀) (fun x => (η x).1)
      (base ++ List.replicate n false ++ [true]))
    (hvol : ∀ i ≤ n + 1, raySite task.anchor task.direction i ∈ V.sites)
    (hcut : ∀ (i : ℕ) (hi : i < n + 1),
      ¬ V.IsTerminated (⟨raySite task.anchor task.direction i, hvol i hi.le⟩, task.direction))
    (hparent : raySite task.anchor task.direction 0 ∈ core)
    (hchild : raySite task.anchor task.direction (n + 1) ∈ core)
    (hactive : V.Active (fun x => (η x).2)
      (.inl (⟨raySite task.anchor task.direction 0,hvol 0 (Nat.zero_le _)⟩,task.direction)))
    (signs : V.PathSigns (fun x => (η x).2)) (axis : Fin d) (p : ℝ) :
    let ω := fun x => (η x).2
    let O := V.orientationFromSigns ω core signs
    let left : V.PortAt := (⟨raySite task.anchor task.direction 0,hvol 0 (Nat.zero_le _)⟩,task.direction)
    let right : V.PortAt :=
      (⟨raySite task.anchor task.direction (n+1),hvol _ le_rfl⟩,task.direction.opposite)
    ∃ e : V.Arrow ω core O,
      (V.alternating ω core).length e.val = n+1 ∧
      ((e.val.val.val = .inl left ∧ (V.reverseJump ω core e.val).val.val = .inl right ∧
          CutVolume.increment V ω core signs axis p e = p * (n+1) * portCoordinate axis task.direction) ∨
       (e.val.val.val = .inl right ∧ (V.reverseJump ω core e.val).val.val = .inl left ∧
          CutVolume.increment V ω core signs axis p e = -(p * (n+1) * portCoordinate axis task.direction))) := by
  let ω := fun x => (η x).2
  let O := V.orientationFromSigns ω core signs
  let left : V.PortAt := (⟨raySite task.anchor task.direction 0,hvol 0 (Nat.zero_le _)⟩,task.direction)
  let right : V.PortAt :=
    (⟨raySite task.anchor task.direction (n+1),hvol _ le_rfl⟩,task.direction.opposite)
  obtain ⟨e,he,ho,hlen⟩ := erased_child_scan_length V cutoff s₀ base task rest hp hd n hn
    η core hfield hcore hreport hvol hcut hparent hchild
  obtain ⟨j,hj,hjlen,hjo,_⟩ := CutVolume.activeJump_of_erasedTrace V ω core e (he.symm ▸ hactive)
  have hl : j.val.val = .inl left := hj.trans he
  have hr : (V.reverseJump ω core j).val.val = .inl right := hjo.trans ho
  have hlen' := hjlen.trans hlen
  have hs : (right.1.val axis : ℝ) - left.1.val axis = (n+1 : ℝ) * portCoordinate axis task.direction := by
    change (raySite task.anchor task.direction (n+1) axis : ℝ) -
      raySite task.anchor task.direction 0 axis = _
    unfold raySite portCoordinate Port.displacement
    by_cases h : axis = task.direction.1 <;> cases ht : task.direction.2 <;> simp [h,ht] <;> ring
  by_cases h : O.forward j = true
  · let a : V.Arrow ω core O := ⟨j,h⟩
    refine ⟨a,hlen',Or.inl ⟨hl,hr,?_⟩⟩
    change p * V.displacement ω core O axis a = _
    rw [CutVolume.displacement_of_site_darts V ω core O a left right hl hr axis,hs]
    ring
  · let j' := V.reverseJump ω core j
    have hf : O.forward j' = true := by
      rw [O.reverse_forward,Bool.eq_false_iff.mpr h]
      rfl
    let a : V.Arrow ω core O := ⟨j',hf⟩
    have ha : (V.reverseJump ω core j').val.val = .inl left := by
      rw [V.reverseJump_reverseJump]
      exact hl
    refine ⟨a,?_,Or.inr ⟨hr,ha,?_⟩⟩
    · exact ((V.alternating ω core).length_opposite j).trans hlen'
    · change p * V.displacement ω core O axis a = _
      rw [CutVolume.displacement_of_site_darts V ω core O a right left hr ha axis]
      linarith only [congrArg (fun z : ℝ => p*z) hs]

end Raw
end LorentzMirror.Affine
