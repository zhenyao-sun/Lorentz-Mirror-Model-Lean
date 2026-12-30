import LorentzMirror.Moments.RetainedCell
import LorentzMirror.Moments.DirectedCutGraph

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} {corner : Site d} (V : CutVolume d)
variable (ω : Environment d) (mark : Site d → Bool)
variable (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
variable (hc : corner ∈ corners) (L : CellLine d B)
variable (hcomplete : V.CompleteLine ω (hcell corner hc) L)

local notation "core" => V.retainedCore ω mark corners hcell
local notation "Alt" => V.alternating ω core

noncomputable def activeLineDart (k : Fin B) (side : Bool) : V.ActiveDart ω :=
  ⟨.inl (V.lineDart (hcell corner hc) L k side), hcomplete k side⟩

include hc hcomplete

/-- At a mark on a complete retained line, both orientations of the
axial dart are stopping labels of the actual cut graph. -/
noncomputable def lineMarkJump (k : Fin B) (side : Bool)
    (hk : mark (L.site corner k) = true) : V.Jump ω core := by
  classical
  let a := V.activeLineDart ω corners hcell hc L hcomplete k side
  refine ⟨a, Subtype.ext ?_⟩
  change V.exposedTurn ω core a.val = a.val
  have hm := V.line_mark_mem_retainedCore ω mark corners hcell hc L k hcomplete hk
  simp [a, activeLineDart, exposedTurn, lineDart, hm]

/-- The actual interior vertex at a retained mark, independent of
which outward port witnesses that the vertex is occupied. -/
noncomputable def markedLineVertex (k : Fin B) (hk : mark (L.site corner k) = true) :
    V.Interior ω core :=
  ⟨⟨L.site corner k, hcell corner hc (L.site_mem_cell corner k)⟩,
    ⟨V.lineMarkJump ω mark corners hcell hc L hcomplete k true hk, rfl⟩⟩

theorem activeTail_lineMarkJump (k : Fin B) (side : Bool) (hk : mark (L.site corner k) = true) :
    V.activeTail ω core (V.lineMarkJump ω mark corners hcell hc L hcomplete k side hk) =
      .inl (V.markedLineVertex ω mark corners hcell hc L hcomplete k hk) := by
  have he : V.tail ω core (V.lineMarkJump ω mark corners hcell hc L hcomplete k side hk) =
      .inl ⟨L.site corner k, hcell corner hc (L.site_mem_cell corner k)⟩ := rfl
  unfold activeTail
  split
  · rename_i x hx
    have hh := Sum.inl.inj (hx.symm.trans he)
    cases hh
    rfl
  · rename_i t ht
    have hx := ht.symm.trans he
    cases hx

/-- An actual axial cut at a retained mark joins that mark to the ground
terminal on its own side of the cut. -/
theorem lineMarkJump_to_ground (k : Fin B) (side : Bool)
    (hk : mark (L.site corner k) = true)
    (hcut : V.IsTerminated (V.lineDart (hcell corner hc) L k side)) :
    let e := V.lineMarkJump ω mark corners hcell hc L hcomplete k side hk
    (Alt).length e = 1 ∧ V.reverseJump ω core e =
      V.terminalJump ω core ⟨V.lineDart (hcell corner hc) L k side, hcut⟩ := by
  classical
  intro e
  let t : V.Terminal := ⟨V.lineDart (hcell corner hc) L k side, hcut⟩
  let f := V.terminalJump ω core t
  have he : (Alt).step e.val = f.val := by
    apply Subtype.ext
    change V.exposedTurn ω core (V.cross (.inl (V.lineDart (hcell corner hc) L k side))) = .inr t
    rw [cross, dite_eq_left hcut]
    rfl
  have hhit : (Alt).turn ((Alt).step^[1] e.val) = (Alt).step^[1] e.val := by
    rw [Function.iterate_one, he]
    exact f.property
  have hlen : (Alt).length e = 1 :=
    le_antisymm ((Alt).length_le_of_hit e (by norm_num) hhit) ((Alt).length_pos e)
  refine ⟨hlen, Subtype.ext ?_⟩
  change (Alt).step^[(Alt).length e] e.val = f.val
  simpa only [hlen, Function.iterate_one] using he

/-- Crossing an uncut consecutive bond and reading the blank site
continues the same signed line in the exposed alternating system. -/
theorem activeLineDart_axial_blank (side : Bool) (k l : Fin B) (hl : AxialStep side k l)
    (hcut : ¬ V.IsTerminated (V.lineDart (hcell corner hc) L k side))
    (hblank : mark (L.site corner l) = false)
    (hs : ω (L.site corner l) = Matching.straight d) :
    (Alt).step (V.activeLineDart ω corners hcell hc L hcomplete k side) =
      V.activeLineDart ω corners hcell hc L hcomplete l side := by
  apply Subtype.ext
  change V.exposedTurn ω core (V.cross (.inl (V.lineDart (hcell corner hc) L k side))) =
    .inl (V.lineDart (hcell corner hc) L l side)
  rw [V.lineDart_cross_axial (hcell corner hc) L side k l hl hcut]
  simpa only [Bool.not_not] using V.exposedTurn_line_blank ω mark corners hcell hc L l (!side) hblank hs

/-- Along a retained complete line, the part preceding the first cut
is exactly the sequence of uncut straight elementary crossings. -/
theorem lineMarked_axial_run_before_cut (side : Bool) (N : ℕ) (idx : ℕ → Fin B)
    (hfirst : mark (L.site corner (idx 0)) = true)
    (hnext : ∀ j < N, AxialStep side (idx j) (idx (j + 1)))
    (hkept : ∀ j < N, ¬ V.IsTerminated (V.lineDart (hcell corner hc) L (idx j) side))
    (hblank : ∀ j < N, mark (L.site corner (idx (j + 1))) = false)
    (hstraight : ∀ j < N, ω (L.site corner (idx (j + 1))) = Matching.straight d) :
    ∀ j ≤ N, (Alt).step^[j] (V.lineMarkJump ω mark corners hcell hc L hcomplete (idx 0) side hfirst).val =
      V.activeLineDart ω corners hcell hc L hcomplete (idx j) side := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hj' : j < N := by omega
    rw [Function.iterate_succ_apply', ih hj'.le]
    exact V.activeLineDart_axial_blank ω mark corners hcell hc L hcomplete side
      (idx j) (idx (j + 1)) (hnext j hj') (hkept j hj') (hblank j hj') (hstraight j hj')

private theorem lineMarked_axial_no_early_stop (side : Bool) (N : ℕ) (idx : ℕ → Fin B)
    (hfirst : mark (L.site corner (idx 0)) = true)
    (hnext : ∀ j < N, AxialStep side (idx j) (idx (j + 1)))
    (hkept : ∀ j < N, ¬ V.IsTerminated (V.lineDart (hcell corner hc) L (idx j) side))
    (hblank : ∀ j < N, mark (L.site corner (idx (j + 1))) = false)
    (hstraight : ∀ j < N, ω (L.site corner (idx (j + 1))) = Matching.straight d) :
    let e := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx 0) side hfirst
    N < (Alt).length e := by
  intro e
  by_contra! hle
  have hp := V.lineMarked_axial_run_before_cut ω mark corners hcell hc L hcomplete side N idx hfirst
    hnext hkept hblank hstraight
  let n := (Alt).length e
  have hn : 0 < n := (Alt).length_pos e
  have hn' : n ≤ N := hle
  have hturn := ((Alt).opposite e).property
  change (Alt).turn ((Alt).step^[n] e.val) = (Alt).step^[n] e.val at hturn
  rw [hp n hn'] at hturn
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk'] at hn' hturn
  have hk : k < N := by omega
  have hd := congrArg Subtype.val hturn
  change V.exposedTurn ω core (.inl (V.lineDart (hcell corner hc) L (idx (k + 1)) side)) =
    .inl (V.lineDart (hcell corner hc) L (idx (k + 1)) side) at hd
  rw [V.exposedTurn_line_blank ω mark corners hcell hc L (idx (k + 1)) side
    (hblank k hk) (hstraight k hk)] at hd
  cases side <;> cases hd

/-- With a cut at the end of the blank run, the nearest cut terminates
the labelled jump. This is the grounding leg of a split line interval. -/
theorem lineMarked_axial_jump_to_first_cut (side : Bool) (N : ℕ) (idx : ℕ → Fin B)
    (hfirst : mark (L.site corner (idx 0)) = true)
    (hnext : ∀ j < N, AxialStep side (idx j) (idx (j + 1)))
    (hkept : ∀ j < N, ¬ V.IsTerminated (V.lineDart (hcell corner hc) L (idx j) side))
    (hblank : ∀ j < N, mark (L.site corner (idx (j + 1))) = false)
    (hstraight : ∀ j < N, ω (L.site corner (idx (j + 1))) = Matching.straight d)
    (hcut : V.IsTerminated (V.lineDart (hcell corner hc) L (idx N) side)) :
    let e := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx 0) side hfirst
    (Alt).length e = N + 1 ∧ V.reverseJump ω core e =
      V.terminalJump ω core ⟨V.lineDart (hcell corner hc) L (idx N) side, hcut⟩ := by
  classical
  intro e
  let f := V.terminalJump ω core ⟨V.lineDart (hcell corner hc) L (idx N) side, hcut⟩
  have hp := V.lineMarked_axial_run_before_cut ω mark corners hcell hc L hcomplete side N idx hfirst
    hnext hkept hblank hstraight
  have he : (Alt).step^[N + 1] e.val = f.val := by
    rw [Function.iterate_succ_apply', hp N le_rfl]
    apply Subtype.ext
    change V.exposedTurn ω core (V.cross (.inl (V.lineDart (hcell corner hc) L (idx N) side))) = _
    rw [cross, dite_eq_left hcut]
    rfl
  have hle := (Alt).length_le_of_hit e (Nat.succ_pos N) (by rw [he]; exact f.property)
  have hlt := V.lineMarked_axial_no_early_stop ω mark corners hcell hc L hcomplete side N idx hfirst
    hnext hkept hblank hstraight
  have hlen : (Alt).length e = N + 1 := le_antisymm hle hlt
  refine ⟨hlen, Subtype.ext ?_⟩
  change (Alt).step^[(Alt).length e] e.val = f.val
  rwa [hlen]

/-- If the interval has no cut, the forward marked dart reaches the
oppositely oriented dart of the next mark before any other stop. -/
theorem lineMarked_axial_jump_to_next_mark (side : Bool) (N : ℕ) (idx : ℕ → Fin B)
    (hfirst : mark (L.site corner (idx 0)) = true)
    (hlast : mark (L.site corner (idx (N + 1))) = true)
    (hnext : ∀ j ≤ N, AxialStep side (idx j) (idx (j + 1)))
    (hkept : ∀ j ≤ N, ¬ V.IsTerminated (V.lineDart (hcell corner hc) L (idx j) side))
    (hblank : ∀ j < N, mark (L.site corner (idx (j + 1))) = false)
    (hstraight : ∀ j < N, ω (L.site corner (idx (j + 1))) = Matching.straight d) :
    let e := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx 0) side hfirst
    (Alt).length e = N + 1 ∧ V.reverseJump ω core e =
      V.lineMarkJump ω mark corners hcell hc L hcomplete (idx (N + 1)) (!side) hlast := by
  classical
  intro e
  let f := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx (N + 1)) (!side) hlast
  have hp := V.lineMarked_axial_run_before_cut ω mark corners hcell hc L hcomplete side N idx hfirst
    (fun j hj => hnext j hj.le) (fun j hj => hkept j hj.le) hblank hstraight
  have he : (Alt).step^[N + 1] e.val = f.val := by
    rw [Function.iterate_succ_apply', hp N le_rfl]
    apply Subtype.ext
    change V.exposedTurn ω core (V.cross (.inl (V.lineDart (hcell corner hc) L (idx N) side))) = _
    rw [V.lineDart_cross_axial (hcell corner hc) L side (idx N) (idx (N + 1))
      (hnext N le_rfl) (hkept N le_rfl)]
    exact congrArg Subtype.val f.property
  have hle := (Alt).length_le_of_hit e (Nat.succ_pos N) (by rw [he]; exact f.property)
  have hlt := V.lineMarked_axial_no_early_stop ω mark corners hcell hc L hcomplete side N idx hfirst
    (fun j hj => hnext j hj.le) (fun j hj => hkept j hj.le) hblank hstraight
  have hlen : (Alt).length e = N + 1 := le_antisymm hle hlt
  refine ⟨hlen, Subtype.ext ?_⟩
  change (Alt).step^[(Alt).length e] e.val = f.val
  rwa [hlen]

theorem lineMarked_jump_to_first_cut (N : ℕ) (idx : ℕ → Fin B)
    (hfirst : mark (L.site corner (idx 0)) = true)
    (hnext : ∀ j < N, (idx (j + 1) : ℕ) = idx j + 1)
    (hkept : ∀ j < N, ¬ V.IsTerminated (V.lineDart (hcell corner hc) L (idx j) true))
    (hblank : ∀ j < N, mark (L.site corner (idx (j + 1))) = false)
    (hstraight : ∀ j < N, ω (L.site corner (idx (j + 1))) = Matching.straight d)
    (hcut : V.IsTerminated (V.lineDart (hcell corner hc) L (idx N) true)) :
    let e := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx 0) true hfirst
    (Alt).length e = N + 1 ∧ V.reverseJump ω core e =
      V.terminalJump ω core ⟨V.lineDart (hcell corner hc) L (idx N) true, hcut⟩ :=
  V.lineMarked_axial_jump_to_first_cut ω mark corners hcell hc L hcomplete true N idx hfirst hnext hkept hblank hstraight hcut

theorem lineMarked_jump_to_next_mark (N : ℕ) (idx : ℕ → Fin B)
    (hfirst : mark (L.site corner (idx 0)) = true)
    (hlast : mark (L.site corner (idx (N + 1))) = true)
    (hnext : ∀ j ≤ N, (idx (j + 1) : ℕ) = idx j + 1)
    (hkept : ∀ j ≤ N, ¬ V.IsTerminated (V.lineDart (hcell corner hc) L (idx j) true))
    (hblank : ∀ j < N, mark (L.site corner (idx (j + 1))) = false)
    (hstraight : ∀ j < N, ω (L.site corner (idx (j + 1))) = Matching.straight d) :
    let e := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx 0) true hfirst
    (Alt).length e = N + 1 ∧ V.reverseJump ω core e =
      V.lineMarkJump ω mark corners hcell hc L hcomplete (idx (N + 1)) false hlast :=
  V.lineMarked_axial_jump_to_next_mark ω mark corners hcell hc L hcomplete true N idx hfirst hlast hnext hkept hblank hstraight

end LorentzMirror.Moments.CutVolume
