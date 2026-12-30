import LorentzMirror.Moments.LineComparison

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} {corner : Site d} (V : CutVolume d)
variable (ω : Environment d) (mark : Site d → Bool)
variable (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
variable (hc : corner ∈ corners) (L : CellLine d B)
variable (hcomplete : V.CompleteLine ω (hcell corner hc) L)

local notation "core" => V.retainedCore ω mark corners hcell
local notation "Alt" => V.alternating ω core

/-- A positive coordinate interval with consecutive marked ends.
Internal sites are blank, and the interval is allowed to meet arbitrary
realizations of the independent bond cuts. -/
structure MarkedInterval (N : ℕ) (idx : ℕ → Fin B) : Prop where
  first_mark : mark (L.site corner (idx 0)) = true
  last_mark : mark (L.site corner (idx (N + 1))) = true
  next : ∀ j ≤ N, (idx (j + 1) : ℕ) = idx j + 1
  blank : ∀ j < N, mark (L.site corner (idx (j + 1))) = false
  straight : ∀ j < N, ω (L.site corner (idx (j + 1))) = Matching.straight d

/-- The two marked endpoint darts either join each other directly, or
each joins the terminal at the nearest cut seen from that endpoint. -/
theorem markedInterval_jumps (N : ℕ) (idx : ℕ → Fin B)
    (h : MarkedInterval ω mark L N idx) :
    let e := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx 0) true h.first_mark
    let f := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx (N + 1)) false h.last_mark
    V.reverseJump ω core e = f ∨
      ∃ t t' : V.Terminal, V.reverseJump ω core e = V.terminalJump ω core t ∧
        V.reverseJump ω core f = V.terminalJump ω core t' := by
  classical
  intro e f
  by_cases hcut : ∃ j ≤ N, V.IsTerminated (V.lineDart (hcell corner hc) L (idx j) true)
  · right
    let cut (j : ℕ) := V.IsTerminated (V.lineDart (hcell corner hc) L (idx j) true)
    let left := Nat.find hcut
    have hleft : left ≤ N ∧ cut left := Nat.find_spec hcut
    have hbefore (j : ℕ) (hj : j < left) : ¬ cut j := by
      intro hjc
      exact (Nat.find_min hcut hj) ⟨by omega, hjc⟩
    have hrightEx : ∃ j ≤ N, cut (N - j) := by
      obtain ⟨j, hj, hjc⟩ := hcut
      refine ⟨N - j, by omega, ?_⟩
      rwa [show N - (N - j) = j by omega]
    let right := Nat.find hrightEx
    have hright : right ≤ N ∧ cut (N - right) := Nat.find_spec hrightEx
    have hafter (j : ℕ) (hj : j < right) : ¬ cut (N - j) := by
      intro hjc
      exact (Nat.find_min hrightEx hj) ⟨by omega, hjc⟩
    have hel : V.reverseJump ω core e =
        V.terminalJump ω core ⟨V.lineDart (hcell corner hc) L (idx left) true, hleft.2⟩ :=
      (V.lineMarked_axial_jump_to_first_cut ω mark corners hcell hc L hcomplete
        true left idx h.first_mark (fun j hj => h.next j (by omega))
        hbefore (fun j hj => h.blank j (by omega)) (fun j hj => h.straight j (by omega)) hleft.2).2
    let ridx (j : ℕ) := idx (N + 1 - j)
    have hrfirst : mark (L.site corner (ridx 0)) = true := by simpa [ridx] using h.last_mark
    have hrnext (j : ℕ) (hj : j < right) : AxialStep false (ridx j) (ridx (j + 1)) := by
      change (idx (N + 1 - j) : ℕ) = idx (N + 1 - (j + 1)) + 1
      rw [show N + 1 - (j + 1) = N - j by omega, show N + 1 - j = N - j + 1 by omega]
      exact h.next (N - j) (by omega)
    have hrkept (j : ℕ) (hj : j < right) : ¬ V.IsTerminated (V.lineDart (hcell corner hc) L (ridx j) false) := by
      have he := V.lineDart_internal_cut_iff (hcell corner hc) L (ridx (j + 1)) (ridx j) (hrnext j hj)
      exact fun ht => hafter j hj (by simpa only [ridx, show N + 1 - (j + 1) = N - j by omega] using he.mpr ht)
    have hrblank (j : ℕ) (hj : j < right) : mark (L.site corner (ridx (j + 1))) = false := by
      have hei : N + 1 - (j + 1) = (N - j - 1) + 1 := by omega
      simpa only [ridx, hei] using h.blank (N - j - 1) (by omega)
    have hrstraight (j : ℕ) (hj : j < right) : ω (L.site corner (ridx (j + 1))) = Matching.straight d := by
      have hei : N + 1 - (j + 1) = (N - j - 1) + 1 := by omega
      simpa only [ridx, hei] using h.straight (N - j - 1) (by omega)
    have hrcut : V.IsTerminated (V.lineDart (hcell corner hc) L (ridx right) false) := by
      have he : (ridx right : ℕ) = idx (N - right) + 1 := by
        dsimp [ridx]
        rw [show N + 1 - right = N - right + 1 by omega]
        exact h.next _ (by omega)
      exact (V.lineDart_internal_cut_iff (hcell corner hc) L (idx (N - right)) (ridx right) he).mp hright.2
    have her := (V.lineMarked_axial_jump_to_first_cut ω mark corners hcell hc L hcomplete
      false right ridx hrfirst hrnext hrkept hrblank hrstraight hrcut).2
    refine ⟨⟨V.lineDart (hcell corner hc) L (idx left) true, hleft.2⟩,
      ⟨V.lineDart (hcell corner hc) L (ridx right) false, hrcut⟩, hel, ?_⟩
    simpa only [ridx, Nat.sub_zero] using her
  · left
    exact (V.lineMarked_axial_jump_to_next_mark ω mark corners hcell hc L hcomplete
      true N idx h.first_mark h.last_mark h.next (fun j hj hc => hcut ⟨j, hj, hc⟩)
      h.blank h.straight).2

/-- Each consecutive-mark comparison is paid by the route joining the
ends or by the two routes to the nearest cuts. -/
theorem markedInterval_comparison (N : ℕ) (idx : ℕ → Fin B)
    (h : MarkedInterval ω mark L N idx) (u : V.Interior ω core → ℝ) :
    let e := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx 0) true h.first_mark
    let f := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx (N + 1)) false h.last_mark
    (DirectedNetwork.zeroExtend u (V.activeTail ω core e) -
      DirectedNetwork.zeroExtend u (V.activeTail ω core f)) ^ 2 ≤
      2 * ((V.jumpDrop ω core u e) ^ 2 + (V.jumpDrop ω core u f) ^ 2) := by
  intro e f
  rcases V.markedInterval_jumps ω mark corners hcell hc L hcomplete N idx h with hjoin | ⟨t, t', he, hf⟩
  · have hdrop : DirectedNetwork.zeroExtend u (V.activeTail ω core e) -
        DirectedNetwork.zeroExtend u (V.activeTail ω core f) = -V.jumpDrop ω core u e := by
      rw [jumpDrop, hjoin, neg_sub]
    rw [hdrop, neg_sq]
    nlinarith [sq_nonneg (V.jumpDrop ω core u e), sq_nonneg (V.jumpDrop ω core u f)]
  · exact V.split_drop_le_grounding_jumps ω core u e f t t' he hf

/-- Whole-line congestion bound for a family of consecutive-mark
intervals with distinct starts and distinct ends. Starts use positive
darts, ends negative darts. Hence no labelled end dart is used twice. -/
theorem markedIntervals_comparison_sum {F : Type*} [Fintype F]
    (N : F → ℕ) (idx : F → ℕ → Fin B)
    (h : ∀ i, MarkedInterval ω mark L (N i) (idx i))
    (hi : Function.Injective (fun i => idx i 0))
    (hj : Function.Injective (fun i => idx i (N i + 1)))
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    let e := fun i => V.lineMarkJump ω mark corners hcell hc L hcomplete (idx i 0) true (h i).first_mark
    let f := fun i => V.lineMarkJump ω mark corners hcell hc L hcomplete (idx i (N i + 1)) false (h i).last_mark
    (∑ i, (DirectedNetwork.zeroExtend u (V.activeTail ω core (e i)) -
      DirectedNetwork.zeroExtend u (V.activeTail ω core (f i))) ^ 2) ≤
      4 * (V.directed ω core O).energy u := by
  classical
  intro e f
  let legs (z : F × Bool) := if z.2 then e z.1 else f z.1
  have hinj : Function.Injective legs := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hlegs
    have he := congrArg (fun z : V.Jump ω core => z.val.val) hlegs
    cases b <;> cases c
    · apply congrArg (fun x => (x, false))
      apply hj
      have hh : L.site corner (idx i (N i + 1)) = L.site corner (idx j (N j + 1)) := by
        have hx : Sum.inl (V.lineDart (hcell corner hc) L (idx i (N i + 1)) false) =
            Sum.inl (V.lineDart (hcell corner hc) L (idx j (N j + 1)) false) := he
        exact congrArg (fun a : V.PortAt => a.1.val) (Sum.inl.inj hx)
      exact L.site_injective corner hh
    · have hx : Sum.inl (V.lineDart (hcell corner hc) L (idx i (N i + 1)) false) =
          Sum.inl (V.lineDart (hcell corner hc) L (idx j 0) true) := he
      have hh := congrArg (fun a : V.PortAt => a.2.2) (Sum.inl.inj hx)
      cases hh
    · have hx : Sum.inl (V.lineDart (hcell corner hc) L (idx i 0) true) =
          Sum.inl (V.lineDart (hcell corner hc) L (idx j (N j + 1)) false) := he
      have hh := congrArg (fun a : V.PortAt => a.2.2) (Sum.inl.inj hx)
      cases hh
    · apply congrArg (fun x => (x, true))
      apply hi
      have hx : Sum.inl (V.lineDart (hcell corner hc) L (idx i 0) true) =
          Sum.inl (V.lineDart (hcell corner hc) L (idx j 0) true) := he
      exact L.site_injective corner (congrArg (fun a : V.PortAt => a.1.val) (Sum.inl.inj hx))
  have hs := V.sum_distinct_jumpDrop_sq_le ω core O u legs hinj
  rw [Fintype.sum_prod_type] at hs
  have hre : (∑ z : F, ∑ b : Bool, V.jumpDrop ω core u (legs (z, b)) ^ 2) =
      ∑ z : F, ((V.jumpDrop ω core u (e z)) ^ 2 + (V.jumpDrop ω core u (f z)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro z _
    simp [Fintype.sum_bool, legs, add_comm]
  rw [hre] at hs
  calc
    _ ≤ ∑ i, 2 * ((V.jumpDrop ω core u (e i)) ^ 2 + (V.jumpDrop ω core u (f i)) ^ 2) :=
      Finset.sum_le_sum (fun i _ =>
        V.markedInterval_comparison ω mark corners hcell hc L hcomplete (N i) (idx i) (h i) u)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

end LorentzMirror.Moments.CutVolume
