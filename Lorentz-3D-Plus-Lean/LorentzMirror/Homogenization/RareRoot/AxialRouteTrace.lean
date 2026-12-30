import LorentzMirror.Homogenization.RareRoot.InterruptedIntervalLoads

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d : ℕ} {V : CutVolume d} {ω : Environment d} {C : Finset (Site d)}
  {mark : Site d → Bool}

/-- An axial comparison on the original retained geometry with its
actual two signed endpoint darts. -/
def axialCoreStep (V : CutVolume d) (ω : Environment d) (C : Finset (Site d))
    (mark : Site d → Bool) (x y : Site d) : Prop :=
  ∃ (I : OriginalAxialInterval mark) (cert : AxialIntervalInVolume V ω C I),
    V.reverseJump ω C cert.left = cert.right ∧
      ((x = I.start ∧ y = I.site I.gap) ∨ (y = I.start ∧ x = I.site I.gap))

theorem axialCoreStep_symm {x y : Site d} (h : axialCoreStep V ω C mark x y) :
    axialCoreStep V ω C mark y x := by
  obtain ⟨I,cert,hj,he⟩ := h
  exact ⟨I,cert,hj,he.symm⟩

theorem axialCoreStep_reachable_symm {x y : Site d}
    (h : Relation.ReflTransGen (axialCoreStep V ω C mark) x y) :
    Relation.ReflTransGen (axialCoreStep V ω C mark) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hj ih => exact (Relation.ReflTransGen.single (axialCoreStep_symm hj)).trans ih

/-- A checked uncut finite axial trace records the original
interval, the physical endpoint port labels, and its ordered endpoints. -/
theorem axialCoreStep_of_trace (e f : V.Jump ω C)
    (x : ℕ → {x : Site d // x ∈ V.sites}) (axis : Fin d) (N : ℕ)
    (hstart : e.val.val = .inl (x 0,(axis,true)))
    (hend : f.val.val = .inl (x (N+1),(axis,false)))
    (hnext : ∀ j ≤ N, (x (j+1)).val = (x j).val + Port.displacement (axis,true))
    (hl : mark (x 0).val = true) (hr : mark (x (N+1)).val = true)
    (hblank : ∀ j < N, mark (x (j+1)).val = false)
    (hjoin : V.reverseJump ω C e = f) :
    axialCoreStep V ω C mark (x 0).val (x (N+1)).val := by
  let v := Port.displacement (axis,true)
  have hpos (n : ℕ) (hn : n ≤ N+1) : (x n).val = (x 0).val + (n : ℤ) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hnext n (by omega),ih (by omega),Nat.cast_succ,add_smul,one_smul,add_assoc]
  let I : OriginalAxialInterval mark := {
    start := (x 0).val
    axis := axis
    gap := N+1
    gap_pos := Nat.succ_pos _
    first_mark := hl
    last_mark := by rw [← hpos (N+1) le_rfl]; exact hr
    inner_blank := by
      intro n h₁ h₂
      cases n with
      | zero => omega
      | succ n =>
        rw [← hpos (n+1) h₂.le]
        exact hblank n (by omega)
  }
  have hsite (n : ℕ) (hn : n ≤ N+1) : I.site n = (x n).val := (hpos n hn).symm
  let a : AxialIntervalInVolume V ω C I := {
    left := e
    right := f
    left_name := by rw [hstart]; rfl
    right_name := by
      rw [hend]
      change Sum.inl ((x (N+1)).val,axis,false) = Sum.inl (I.site (N+1),axis,false)
      rw [hsite (N+1) le_rfl]
    contained := fun n hn => (hsite n hn).symm ▸ (x n).property
  }
  exact ⟨I,a,hjoin,Or.inl ⟨rfl,(hsite (N+1) le_rfl).symm⟩⟩

end LorentzMirror.Homogenization
