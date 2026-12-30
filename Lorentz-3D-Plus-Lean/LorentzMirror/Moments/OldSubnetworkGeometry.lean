import LorentzMirror.Moments.OldSubnetworkEnergy
import LorentzMirror.Moments.SharedFaceEnergy

namespace LorentzMirror.Moments.CutVolume

open scoped Classical BigOperators

variable {d B : ℕ} {V : CutVolume d} {ω : Environment d} {core : Finset (Site d)}
variable {mark : Site d → Bool} {e : V.Jump ω core}

/-- The old straight-edge certificate is independent of the orientation
chosen for the energy of the old network. -/
theorem OldSubnetworkEdge.reverse (h : OldSubnetworkEdge mark e) :
    OldSubnetworkEdge mark (V.reverseJump ω core e) := by
  rcases h with ⟨x, v, N, h₀, h₁, hstep, hmark⟩ | ⟨b, x, v, N, t, h₀, h₁, hstep, hmark, he⟩
  · let y := fun j => x (N + 1 - j)
    apply OldSubnetworkEdge.interval y v.opposite N
    · simpa [y] using h₁
    · simpa [y, Port.opposite_opposite, reverseJump_reverseJump] using h₀
    · intro j hj
      have h₁ : N + 1 - (j + 1) = N - j := by omega
      have h₂ : N + 1 - j = N - j + 1 := by omega
      rw [show y (j+1) = x (N-j) by simp [y, h₁],
        show y j = x (N-j+1) by simp [y, h₂], hstep _ (Nat.sub_le _ _),
        Port.displacement_opposite, add_neg_cancel_right]
    · intro j hj
      have h₁ : N + 1 - (j + 1) = (N-j-1)+1 := by omega
      simpa only [y, h₁] using hmark (N-j-1) (by omega)
  · cases b
    · exact OldSubnetworkEdge.ground true x v N t
        (by simpa [reverseJump_reverseJump] using h₀) h₁ hstep hmark he
    · exact OldSubnetworkEdge.ground false x v N t h₀
        (by simpa [reverseJump_reverseJump] using h₁) hstep hmark he

/-- The canonical straight subnetwork consists of the old labels
admitting a physical blank run between marks or to ground. -/
noncomputable def oldStraightEdges (O : V.Orientation ω core) (mark : Site d → Bool) :
    Finset (V.Arrow ω core O) := Finset.univ.filter fun e => OldSubnetworkEdge mark e.val

/-- Every certified mark-to-mark or mark-to-ground run has its
physical representative in the canonical straight subnetwork. -/
theorem oldStraightEdges_contains (O : V.Orientation ω core) (h : OldSubnetworkEdge mark e) :
    (∃ p ∈ oldStraightEdges O mark, p.val = e) ∨
      ∃ p ∈ oldStraightEdges O mark, p.val = V.reverseJump ω core e := by
  classical
  by_cases hf : O.forward e = true
  · exact Or.inl ⟨⟨e, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  · right
    have hfalse : O.forward e = false := by
      cases he : O.forward e
      · rfl
      · exact (hf he).elim
    have hr : O.forward (V.reverseJump ω core e) = true := by rw [O.reverse_forward, hfalse]; rfl
    exact ⟨⟨V.reverseJump ω core e, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.reverse⟩, rfl⟩

variable (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
variable (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)

local notation "retCore" => V.retainedCore ω mark corners hcell

private theorem retainedCore_excludes_blank {z : Site d} (hz : mark z = false) : z ∉ retCore := by
  intro h
  have hm := (Finset.mem_filter.mp h).2.1
  rw [hz] at hm
  contradiction

/-- A consecutive marked interval on an old complete line is a
physical straight subnetwork edge in the uncut box. -/
theorem oldStraightEdges_from_line_pair (c : Site d) (hc : c ∈ corners) (L : CellLine d B)
    (hL : V.CompleteLine ω (hcell c hc) L) (N : ℕ) (idx : ℕ → Fin B)
    (h : MarkedInterval (corner := c) ω mark L N idx) (hcut : ∀ b, V.cut b = false) :
    OldSubnetworkEdge mark (V.lineMarkJump ω mark corners hcell hc L hL (idx 0) true h.first_mark)
      ∧ OldSubnetworkEdge mark (V.lineMarkJump ω mark corners hcell hc L hL (idx (N + 1)) false h.last_mark) := by
  let e := V.lineMarkJump ω mark corners hcell hc L hL (idx 0) true h.first_mark
  let f := V.lineMarkJump ω mark corners hcell hc L hL (idx (N + 1)) false h.last_mark
  let x (j : ℕ) : {x : Site d // x ∈ V.sites} :=
    ⟨L.site c (idx j), hcell c hc (L.site_mem_cell c (idx j))⟩
  have hs (j : ℕ) (hj : j ≤ N) :
      (x (j+1)).val = (x j).val + Port.displacement (L.axis, true) :=
    (L.succ_site c (idx j) (idx (j+1)) (h.next j hj)).symm
  have hclear (j : ℕ) (hj : j ≤ N) : ¬ V.IsTerminated (x j, (L.axis, true)) := by
    rintro (hout | hc')
    · apply hout
      change (x j).val + Port.displacement (L.axis, true) ∈ V.sites
      rw [← hs j hj]
      exact (x (j+1)).property
    · rw [hcut] at hc'
      contradiction
  have hjoin : V.reverseJump ω retCore e = f :=
    (V.lineMarked_axial_jump_to_next_mark ω mark corners hcell hc L hL true N idx
      h.first_mark h.last_mark h.next hclear h.blank h.straight).2
  have he : OldSubnetworkEdge mark e := by
    refine OldSubnetworkEdge.interval x (L.axis, true) N rfl ?_ hs h.blank
    rw [hjoin]
    rfl
  refine ⟨he, ?_⟩
  have hr := he.reverse
  rw [hjoin] at hr
  exact hr

theorem oldStraightEdges_from_line (c : Site d) (hc : c ∈ corners) (L : CellLine d B)
    (hL : V.CompleteLine ω (hcell c hc) L) (N : ℕ) (idx : ℕ → Fin B)
    (h : MarkedInterval (corner := c) ω mark L N idx) (hcut : ∀ b, V.cut b = false) :
    OldSubnetworkEdge mark (V.lineMarkJump ω mark corners hcell hc L hL (idx 0) true h.first_mark) := by
  exact (V.oldStraightEdges_from_line_pair ω mark corners hcell c hc L hL N idx h hcut).1

/-- The nearest marked ends on a shared completed port in the uncut
box form an edge of the old straight subnetwork. -/
theorem oldStraightEdges_from_face_pair (c : Site d) (L : CellLine d B)
    (hc : c ∈ corners) (hc' : faceNeighbor c L.axis B ∈ corners)
    (hL : V.CompleteLine ω (hcell c hc) L) (hR : V.CompleteLine ω (hcell _ hc') L)
    (l r : Fin B) (hl : mark (L.site c l) = true)
    (hr : mark (L.site (faceNeighbor c L.axis B) r) = true)
    (leftBlank : ∀ k : Fin B, l < k → mark (L.site c k) = false)
    (rightBlank : ∀ k : Fin B, k < r → mark (L.site (faceNeighbor c L.axis B) k) = false)
    (blank : ∀ z, mark z = false → ω z = Matching.straight d)
    (hcut : ∀ b, V.cut b = false) :
    OldSubnetworkEdge mark (V.lineMarkJump ω mark corners hcell hc L hL l true hl)
      ∧ OldSubnetworkEdge mark (V.lineMarkJump ω mark corners hcell hc' L hR r false hr) := by
  let e := V.lineMarkJump ω mark corners hcell hc L hL l true hl
  let f := V.lineMarkJump ω mark corners hcell hc' L hR r false hr
  obtain ⟨N, x, h₀, h₁, hstep, hm⟩ :=
    V.sharedFace_axial_points mark corners hcell c L hc hc' l r leftBlank rightBlank
  have he : e.val.val = .inl (x 0, (L.axis, true)) :=
    congrArg Sum.inl (Prod.ext (Subtype.ext h₀.symm) rfl)
  have hf : f.val.val = .inl (x (N+1), Port.opposite (L.axis, true)) :=
    congrArg Sum.inl (Prod.ext (Subtype.ext h₁.symm) rfl)
  have hc' (j : ℕ) (hj : j ≤ N) : ¬ V.IsTerminated (x j, (L.axis, true)) := by
    rintro (hout | hflag)
    · apply hout
      change (x j).val + Port.displacement (L.axis, true) ∈ V.sites
      rw [← hstep j hj]
      exact (x (j+1)).property
    · rw [hcut] at hflag
      contradiction
  have hj := V.axial_interval_uncut ω retCore e f x (L.axis, true) N he hf hstep hc'
    (fun j hj => ⟨V.retainedCore_excludes_blank ω mark corners hcell (hm j hj), blank _ (hm j hj)⟩)
  have hs : OldSubnetworkEdge mark e := OldSubnetworkEdge.interval x (L.axis, true) N he (hj.symm ▸ hf) hstep hm
  refine ⟨hs, ?_⟩
  have hr' := hs.reverse
  rw [hj] at hr'
  exact hr'

theorem oldStraightEdges_from_face (c : Site d) (L : CellLine d B)
    (hc : c ∈ corners) (hc' : faceNeighbor c L.axis B ∈ corners)
    (hL : V.CompleteLine ω (hcell c hc) L) (hR : V.CompleteLine ω (hcell _ hc') L)
    (l r : Fin B) (hl : mark (L.site c l) = true)
    (hr : mark (L.site (faceNeighbor c L.axis B) r) = true)
    (leftBlank : ∀ k : Fin B, l < k → mark (L.site c k) = false)
    (rightBlank : ∀ k : Fin B, k < r → mark (L.site (faceNeighbor c L.axis B) k) = false)
    (blank : ∀ z, mark z = false → ω z = Matching.straight d)
    (hcut : ∀ b, V.cut b = false) :
    OldSubnetworkEdge mark (V.lineMarkJump ω mark corners hcell hc L hL l true hl) := by
  exact (V.oldStraightEdges_from_face_pair ω mark corners hcell c L hc hc' hL hR l r hl hr
    leftBlank rightBlank blank hcut).1

/-- A complete boundary row from its nearest mark provides the old
ground edge. The same certificate covers an interval terminated
earlier by an existing cut. -/
theorem oldStraightEdges_from_boundary (c : Site d) (L : CellLine d B)
    (hc : c ∈ corners) (hL : V.CompleteLine ω (hcell c hc) L)
    (side : Bool) (idx : ℕ → Fin B) (N : ℕ)
    (hm : mark (L.site c (idx 0)) = true)
    (hnext : ∀ j < N, AxialStep side (idx j) (idx (j + 1)))
    (hblank : ∀ j < N, mark (L.site c (idx (j + 1))) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hend : V.IsTerminated (V.lineDart (hcell c hc) L (idx N) side)) :
    OldSubnetworkEdge mark (V.lineMarkJump ω mark corners hcell hc L hL (idx 0) side hm) := by
  let e := V.lineMarkJump ω mark corners hcell hc L hL (idx 0) side hm
  let x (j : ℕ) : {x : Site d // x ∈ V.sites} := ⟨L.site c (idx j), hcell c hc (L.site_mem_cell c (idx j))⟩
  obtain ⟨t, ht⟩ := V.boundaryFace_mark_to_terminal ω mark corners hcell c L hc hL side idx N hm
    hnext hblank blank hend
  have hfinish : (V.reverseJump ω retCore e).val.val = .inr t := congrArg
    (fun f : V.Jump ω retCore => f.val.val) ht
  refine OldSubnetworkEdge.ground false x (L.axis, side) N t rfl hfinish ?_ hblank hend
  intro j hj
  have hs := hnext j hj
  cases side with
  | true =>
    exact (L.succ_site c _ _ hs).symm
  | false =>
    change (x (j+1)).val = (x j).val + Port.displacement (L.axis, false)
    have he : (x (j+1)).val + Port.displacement (L.axis, true) = (x j).val :=
      L.succ_site c _ _ hs
    rw [show Port.displacement (L.axis, false) = -Port.displacement (L.axis, true) from
      Port.displacement_opposite (L.axis, true), ← he, add_neg_cancel_right]

end LorentzMirror.Moments.CutVolume
