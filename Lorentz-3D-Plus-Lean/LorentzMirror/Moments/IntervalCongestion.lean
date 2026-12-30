import LorentzMirror.Moments.MarkedIntervals
import LorentzMirror.Moments.CompletePorts

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
variable (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)

/-- Aligned cells use the same anchor and integer multiples of the side
length. Distinct grid indices give disjoint site sets. -/
theorem cellSites_disjoint_of_grid_indices (anchor : Site d) (B : ℕ)
    (q r : Fin d → ℕ) (hne : q ≠ r) :
    Disjoint (cellSites (fun j => anchor j + (B : ℤ) * q j) B)
      (cellSites (fun j => anchor j + (B : ℤ) * r j) B) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
  have he : ∃ j, q j ≠ r j := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨j, hj⟩ := he
  have hsite := congrFun (ha.trans hb.symm) j
  change anchor j + (B : ℤ) * q j + a j = anchor j + (B : ℤ) * r j + b j at hsite
  have ha₀ : 0 ≤ (a j : ℤ) := Nat.cast_nonneg _
  have hb₀ : 0 ≤ (b j : ℤ) := Nat.cast_nonneg _
  have haB : (a j : ℤ) < B := by exact_mod_cast (a j).isLt
  have hbB : (b j : ℤ) < B := by exact_mod_cast (b j).isLt
  rcases lt_or_gt_of_ne hj with h | h
  · have h' : (q j : ℤ) + 1 ≤ r j := by exact_mod_cast Nat.succ_le_of_lt h
    have hmul := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg B : (0 : ℤ) ≤ B)
    nlinarith
  · have h' : (r j : ℤ) + 1 ≤ q j := by exact_mod_cast Nat.succ_le_of_lt h
    have hmul := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg B : (0 : ℤ) ≤ B)
    nlinarith

local notation "core" => V.retainedCore ω mark corners hcell

/-- A common jump budget for all marked intervals in a family of
physical retained cells. -/
structure LineJumpBudget (u : V.Interior ω core → ℝ) (C : ℝ) where
  selected : V.Jump ω core → Prop
  charge : V.JumpCharge ω core u selected C
  consecutive : ∀ c (hc : c ∈ corners) (L : CellLine d B)
    (hL : V.CompleteLine ω (hcell c hc) L) N idx
    (h : MarkedInterval (corner := c) ω mark L N idx),
    selected (V.lineMarkJump ω mark corners hcell hc L hL (idx 0) true h.first_mark) ∧
    selected (V.lineMarkJump ω mark corners hcell hc L hL (idx (N+1)) false h.last_mark)

noncomputable def totalLineJumpBudget (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    V.LineJumpBudget ω mark corners hcell u ((V.directed ω core O).energy u) where
  selected := fun _ => True
  charge := V.totalJumpCharge ω core O u
  consecutive := fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩

/-- Consecutive marked intervals use only their charged signed
endpoints. This also applies to a restricted physical subnetwork. -/
theorem retainedIntervals_comparison_charge {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B)
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (N : F → ℕ) (idx : F → ℕ → Fin B)
    (h : ∀ i, MarkedInterval (corner := corner i) ω mark (line i) (N i) (idx i))
    (starts : Function.Injective (fun i => (corner i, line i, idx i 0)))
    (ends : Function.Injective (fun i => (corner i, line i, idx i (N i + 1))))
    (u : V.Interior ω core → ℝ) (P : V.Jump ω core → Prop) (C : ℝ)
    (charge : V.JumpCharge ω core u P C) :
    let e := fun i => V.lineMarkJump ω mark corners hcell (mem i) (line i) (complete i)
      (idx i 0) true (h i).first_mark
    let f := fun i => V.lineMarkJump ω mark corners hcell (mem i) (line i) (complete i)
      (idx i (N i + 1)) false (h i).last_mark
    (∀ i, P (e i) ∧ P (f i)) →
    (∑ i, (DirectedNetwork.zeroExtend u (V.activeTail ω core (e i)) -
      DirectedNetwork.zeroExtend u (V.activeTail ω core (f i))) ^ 2) ≤
      4 * C := by
  classical
  intro e f supported
  let pos (i : F) (b : Bool) := if b then idx i 0 else idx i (N i + 1)
  let legs (z : F × Bool) := if z.2 then e z.1 else f z.1
  have hraw (i : F) (b : Bool) : (legs (i, b)).val.val =
      .inl (V.lineDart (hcell (corner i) (mem i)) (line i) (pos i b) b) := by
    cases b <;> rfl
  have hi : Function.Injective legs := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hlegs
    have hdart := congrArg (fun z : V.Jump ω core => z.val.val) hlegs
    rw [hraw, hraw] at hdart
    have hd := Sum.inl.inj hdart
    have hs : (line i).site (corner i) (pos i b) = (line j).site (corner j) (pos j c) :=
      congrArg (fun a : V.PortAt => a.1.val) hd
    have ha : (line i).axis = (line j).axis :=
      congrArg (fun a : V.PortAt => a.2.1) hd
    have hb : b = c := congrArg (fun a : V.PortAt => a.2.2) hd
    subst c
    have hcorner : corner i = corner j := by
      by_contra hn
      have hd := Finset.disjoint_left.mp (disjoint _ (mem i) _ (mem j) hn)
      exact hd ((line i).site_mem_cell (corner i) (pos i b))
        (by rw [hs]; exact (line j).site_mem_cell (corner j) (pos j b))
    have hline : line i = line j :=
      CellLine.eq_of_site_eq_of_axis_eq (by simpa only [hcorner] using hs) ha
    have hpos : pos i b = pos j b := by
      apply (line j).site_injective (corner j)
      simpa only [hcorner, hline] using hs
    have hij : i = j := by
      cases b with
      | false => exact ends (Prod.ext hcorner (Prod.ext hline hpos))
      | true => exact starts (Prod.ext hcorner (Prod.ext hline hpos))
    exact Prod.ext hij rfl
  have hp (z : F × Bool) : P (legs z) := by
    rcases z with ⟨i,b⟩
    cases b
    · exact (supported i).2
    · exact (supported i).1
  have hf := JumpCharge.injective_sum V ω core charge legs hi hp
  rw [Fintype.sum_prod_type] at hf
  have heq : (∑ i : F, ∑ b : Bool, V.jumpDrop ω core u (legs (i, b)) ^ 2) =
      ∑ i : F, ((V.jumpDrop ω core u (e i)) ^ 2 + (V.jumpDrop ω core u (f i)) ^ 2) := by
    exact Finset.sum_congr rfl fun _ _ => by simp [legs]
  rw [heq] at hf
  calc
    _ ≤ ∑ i, 2 * ((V.jumpDrop ω core u (e i)) ^ 2 + (V.jumpDrop ω core u (f i)) ^ 2) :=
      Finset.sum_le_sum (fun i _ => V.markedInterval_comparison ω mark corners hcell
        (mem i) (line i) (complete i) (N i) (idx i) (h i) u)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

/-- All consecutive-mark comparisons across disjoint retained cells
share one global cut energy. Within each line an endpoint can occur once
as a left end and once as a right end. Distinct coordinate lines may
meet at a mark, but their axes use different physical ports. -/
theorem retainedIntervals_comparison_sum {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B)
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (N : F → ℕ) (idx : F → ℕ → Fin B)
    (h : ∀ i, MarkedInterval (corner := corner i) ω mark (line i) (N i) (idx i))
    (starts : Function.Injective (fun i => (corner i, line i, idx i 0)))
    (ends : Function.Injective (fun i => (corner i, line i, idx i (N i + 1))))
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    let e := fun i => V.lineMarkJump ω mark corners hcell (mem i) (line i) (complete i)
      (idx i 0) true (h i).first_mark
    let f := fun i => V.lineMarkJump ω mark corners hcell (mem i) (line i) (complete i)
      (idx i (N i + 1)) false (h i).last_mark
    (∑ i, (DirectedNetwork.zeroExtend u (V.activeTail ω core (e i)) -
      DirectedNetwork.zeroExtend u (V.activeTail ω core (f i))) ^ 2) ≤
      4 * (V.directed ω core O).energy u := by
  exact V.retainedIntervals_comparison_charge ω mark corners hcell corner mem disjoint line complete
    N idx h starts ends u (fun _ => True) ((V.directed ω core O).energy u)
    (V.totalJumpCharge ω core O u) (fun _ => ⟨trivial, trivial⟩)

end LorentzMirror.Moments.CutVolume
