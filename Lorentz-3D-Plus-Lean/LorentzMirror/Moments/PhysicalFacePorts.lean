import LorentzMirror.Moments.SharedFaceEnergy

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ}

/-- For the exact intersection of complete physical ports of two
neighboring cells, the nearest marks already provide the required
line-jump endpoints. -/
theorem sharedPhysicalFacePorts_mark_energy (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (c : Site d) (axis : Fin d) (hc : c ∈ corners)
    (hc' : faceNeighbor c axis B ∈ corners)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (O : V.Orientation ω (V.retainedCore ω mark corners hcell))
    (u : V.Interior ω (V.retainedCore ω mark corners hcell) → ℝ) :
    let P := V.completeFacePorts ω (hcell _ hc) axis ∩ V.completeFacePorts ω (hcell _ hc') axis
    ∀ (hl : ∀ p : P, (lineMarks (c := c) p.val.val mark).Nonempty)
      (hr : ∀ p : P, (lineMarks (c := faceNeighbor c axis B) p.val.val mark).Nonempty),
    (∑ p : P,
      (u (V.markedLineVertex ω mark corners hcell hc p.val.val
        ((V.mem_completeFacePorts ω _ _ _).mp (Finset.mem_inter.mp p.property).1)
        (outerMark p.val.val mark (hl p) true) (outerMark_isMarked p.val.val mark (hl p) true)) -
       u (V.markedLineVertex ω mark corners hcell hc' p.val.val
        ((V.mem_completeFacePorts ω _ _ _).mp (Finset.mem_inter.mp p.property).2)
        (outerMark p.val.val mark (hr p) false) (outerMark_isMarked p.val.val mark (hr p) false)))^2) ≤
      4 * (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  classical
  intro P hl hr
  let line (p : P) := p.val.val
  have hL (p : P) : V.CompleteLine ω (hcell _ hc) (line p) :=
    (V.mem_completeFacePorts ω _ _ _).mp (Finset.mem_inter.mp p.property).1
  have hR (p : P) : V.CompleteLine ω (hcell _ hc') (line p) :=
    (V.mem_completeFacePorts ω _ _ _).mp (Finset.mem_inter.mp p.property).2
  have haxis (p : P) : (line p).axis = axis := p.val.property
  have hi : Function.Injective (fun p : P => (c, line p)) :=
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg Prod.snd h))
  let left (p : P) := outerMark (line p) mark (hl p) true
  let right (p : P) := outerMark (line p) mark (hr p) false
  have hrc (p : P) : faceNeighbor c (line p).axis B ∈ corners := by simpa only [haxis] using hc'
  have hcR (p : P) : V.CompleteLine ω (hcell _ (hrc p)) (line p) := by
    simpa only [haxis] using hR p
  have hmr (p : P) : mark ((line p).site (faceNeighbor c (line p).axis B) (right p)) = true := by
    simpa only [haxis] using outerMark_isMarked (line p) mark (hr p) false
  have hbr (p : P) (k : Fin B) (hk : k < right p) :
      mark ((line p).site (faceNeighbor c (line p).axis B) k) = false := by
    simpa only [haxis] using outerMark_blank_negative (line p) mark (hr p) k hk
  have h := V.sharedFaces_mark_comparison_sum ω mark corners hcell (fun _ : P => c) line hi
    (fun _ => hc) hrc disjoint hL hcR left right
    (fun p => outerMark_isMarked (line p) mark (hl p) true) hmr
    (fun p => outerMark_blank_positive (line p) mark (hl p)) hbr blank O u
  simpa only [haxis] using h

/-- Starting at the outermost mark, the remaining physical row
runs by consecutive blank steps to the selected face. -/
theorem outerMark_boundaryInterval {c : Site d} (L : CellLine d B)
    (mark : Site d → Bool) (h : (lineMarks (c := c) L mark).Nonempty)
    (side : Bool) :
    ∃ (idx : ℕ → Fin B) (N : ℕ), idx 0 = outerMark L mark h side ∧
      (if side then (idx N).val + 1 = B else (idx N).val = 0) ∧
      (∀ j < N, AxialStep side (idx j) (idx (j + 1))) ∧
      (∀ j < N, mark (L.site c (idx (j + 1))) = false) := by
  cases side with
  | false =>
    let k := outerMark L mark h false
    let idx (j : ℕ) : Fin B := ⟨k.val - j, (Nat.sub_le _ _).trans_lt k.isLt⟩
    refine ⟨idx, k.val, Fin.ext (Nat.sub_zero _), Nat.sub_self _, ?_, ?_⟩
    · intro j hj
      change k.val - j = k.val - (j + 1) + 1
      omega
    · intro j hj
      apply outerMark_blank_negative L mark h
      change k.val - (j + 1) < k.val
      omega
  | true =>
    let k := outerMark L mark h true
    let N := B - (k.val + 1)
    let idx (j : ℕ) : Fin B := if hj : j ≤ N then ⟨k.val + j, by
      have hk := k.isLt
      dsimp [N] at hj
      omega⟩ else k
    have hidx (j : ℕ) (hj : j ≤ N) : (idx j).val = k.val + j := by simp only [idx, dite_eq_left hj]
    refine ⟨idx, N, Fin.ext (by rw [hidx 0 (Nat.zero_le _)]; exact Nat.add_zero _), ?_, ?_, ?_⟩
    · change (idx N).val + 1 = B
      rw [hidx N le_rfl]
      have hk := k.isLt
      dsimp [N]
      omega
    · intro j hj
      change (idx (j + 1)).val = (idx j).val + 1
      rw [hidx _ (Nat.succ_le_of_lt hj), hidx _ hj.le, Nat.add_assoc]
    · intro j hj
      apply outerMark_blank_positive L mark h
      change k.val < (idx (j+1)).val
      rw [hidx _ (Nat.succ_le_of_lt hj)]
      omega

end LorentzMirror.Moments.CutVolume
