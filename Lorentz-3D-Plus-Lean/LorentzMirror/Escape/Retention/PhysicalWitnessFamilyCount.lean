import LorentzMirror.Escape.Retention.PhysicalTiling

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- Specify only the two bad-child indices at each internal node of
a complete binary witness tree. Good siblings and routing paths
are irrelevant to the family of defective leaf cells. -/
def BadWitnessCode (b d : ℕ) : ℕ → Type
  | 0 => Unit
  | h+1 => ((Fin d → Fin b) × (Fin d → Fin b)) × (BadWitnessCode b d h × BadWitnessCode b d h)

instance (b d : ℕ) (h : ℕ) : Fintype (BadWitnessCode b d h) := by
  induction h with
  | zero =>
    change Fintype Unit
    infer_instance
  | succ h ih =>
    letI := ih
    change Fintype (((Fin d → Fin b) × (Fin d → Fin b)) ×
      (BadWitnessCode b d h × BadWitnessCode b d h))
    infer_instance

theorem card_badWitnessCode (b d h : ℕ) :
    Fintype.card (BadWitnessCode b d h) = (b^(2*d))^(2^h-1) := by
  induction h with
  | zero =>
    change Fintype.card Unit = _
    simp
  | succ h ih =>
    change Fintype.card (((Fin d → Fin b) × (Fin d → Fin b)) ×
      (BadWitnessCode b d h × BadWitnessCode b d h)) = _
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ih]
    rw [← pow_add,← pow_add,show d+d = 2*d by omega]
    rw [← pow_succ']
    have hp : 0 < 2^h := by positivity
    congr 1
    rw [pow_succ]
    omega

private def witnessChild {b d : ℕ} (root : Site d) (offset : Fin d → Fin b) : Site d :=
  fun i => root i*b+(offset i).val

/-- The deterministic physical leaf family described by the code. -/
noncomputable def BadWitnessCode.leaves {b d : ℕ} : (h : ℕ) → Site d →
    BadWitnessCode b d h → Finset (Site d)
  | 0, root, _ => {root}
  | h+1, root, w => w.2.1.leaves h (witnessChild root w.1.1) ∪
      w.2.2.leaves h (witnessChild root w.1.2)

theorem exists_badWitnessCode_join {b d h : ℕ} (hb : 0 < b)
    (root a c : Site d) (ha : tileParent b a = root) (hc : tileParent b c = root)
    (u v : BadWitnessCode b d h) :
    ∃ w : BadWitnessCode b d (h+1), w.leaves (h+1) root = u.leaves h a ∪ v.leaves h c := by
  have hm₁ := (mem_physicalChildren hb root a).mpr ha
  have hm₂ := (mem_physicalChildren hb root c).mpr hc
  obtain ⟨ia,_,rfl⟩ := Finset.mem_image.mp hm₁
  obtain ⟨ic,_,rfl⟩ := Finset.mem_image.mp hm₂
  exact ⟨((ia,ic),(u,v)),rfl⟩

/-- The complete list of possible bad leaf families is deterministic.
Its size is at most one pair of child indices per internal node. -/
theorem card_possible_badWitnessFamilies_le {b d : ℕ} (h : ℕ) (root : Site d) :
    (Finset.univ.image fun w : BadWitnessCode b d h => w.leaves h root).card ≤
      (b^(2*d))^(2^h-1) := by
  exact Finset.card_image_le.trans
    (by rw [Finset.card_univ,card_badWitnessCode])


/-- The leaf locations of any code may coincide, but there are never
more locations than leaves of the binary tree. -/
theorem BadWitnessCode.leaves_card_le {b d h : ℕ} (root : Site d) (code : BadWitnessCode b d h) :
    (code.leaves h root).card ≤ 2^h := by
  induction h generalizing root with
  | zero => simp [BadWitnessCode.leaves]
  | succ h ih =>
    rcases code with ⟨⟨i,j⟩,x,y⟩
    have hx := ih (witnessChild root i) x
    have hy := ih (witnessChild root j) y
    change ((x.leaves h (witnessChild root i)) ∪ (y.leaves h (witnessChild root j))).card ≤ 2^(h+1)
    rw [pow_succ]
    exact (Finset.card_union_le _ _).trans (by omega)

end LorentzMirror.Retention
