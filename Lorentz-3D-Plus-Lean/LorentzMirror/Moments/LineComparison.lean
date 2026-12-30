import LorentzMirror.Moments.LineJumps
import LorentzMirror.Moments.RouteEnergy

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

noncomputable section

/-- The unoriented drop along a labelled route, with all terminals grounded. -/
def jumpDrop (u : V.Interior ω core → ℝ) (e : V.Jump ω core) : ℝ :=
  DirectedNetwork.zeroExtend u (V.activeTail ω core (V.reverseJump ω core e)) -
    DirectedNetwork.zeroExtend u (V.activeTail ω core e)

theorem jumpDrop_reverse (u : V.Interior ω core → ℝ) (e : V.Jump ω core) :
    V.jumpDrop ω core u (V.reverseJump ω core e) = -V.jumpDrop ω core u e := by
  rw [jumpDrop, V.reverseJump_reverseJump]
  exact (neg_sub _ _).symm

/-- Orientation selects one representative; its squared drop is the same
in both directions. Each such comparison is paid by the actual graph energy. -/
theorem jumpDrop_sq_le_energy (O : V.Orientation ω core)
    (u : V.Interior ω core → ℝ) (e : V.Jump ω core) :
    (V.jumpDrop ω core u e) ^ 2 ≤ (V.directed ω core O).energy u := by
  classical
  have h (f : V.Arrow ω core O) :
      (V.jumpDrop ω core u f.val) ^ 2 ≤ (V.directed ω core O).energy u := by
    unfold DirectedNetwork.energy DirectedNetwork.energyPair
    have hh := Finset.single_le_sum (s := Finset.univ) (a := f)
      (f := fun a => ((V.directed ω core O).gradient (DirectedNetwork.zeroExtend u) a) *
        ((V.directed ω core O).gradient (DirectedNetwork.zeroExtend u) a))
      (fun a _ => mul_self_nonneg _) (Finset.mem_univ _)
    change ((V.directed ω core O).gradient (DirectedNetwork.zeroExtend u) f) ^ 2 ≤ _
    simpa only [pow_two] using hh
  cases he : O.forward e with
  | true => exact h ⟨e, he⟩
  | false =>
    have hf : O.forward (V.reverseJump ω core e) = true := by
      simp [O.reverse_forward, he]
    simpa only [V.jumpDrop_reverse, neg_sq] using h ⟨V.reverseJump ω core e, hf⟩

/-- Each directed representative has exactly two labelled end darts. -/
def orientedJumpPairEquiv (O : V.Orientation ω core) :
    V.Arrow ω core O × Bool ≃ V.Jump ω core where
  toFun a := if a.2 then a.1.val else V.reverseJump ω core a.1.val
  invFun e :=
    if h : O.forward e = true then (⟨e, h⟩, true)
    else (⟨V.reverseJump ω core e, by
      cases he : O.forward e <;> simp_all [O.reverse_forward]⟩, false)
  left_inv := by
    rintro ⟨e, b⟩
    cases b
    · have hn : ¬ O.forward (V.reverseJump ω core e.val) = true := by
        simp [O.reverse_forward, e.property]
      simp [hn]
    · simp [e.property]
  right_inv := by
    intro e
    by_cases h : O.forward e = true <;> simp [h]

theorem sum_jumpDrop_sq (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    (∑ e : V.Jump ω core, V.jumpDrop ω core u e ^ 2) =
      2 * (V.directed ω core O).energy u := by
  classical
  let E := V.orientedJumpPairEquiv ω core O
  calc
    _ = ∑ a : V.Arrow ω core O × Bool, V.jumpDrop ω core u (E a) ^ 2 :=
      (Equiv.sum_comp E _).symm
    _ = 2 * (V.directed ω core O).energy u := by
      rw [Fintype.sum_prod_type]
      change _ = 2 * ∑ e : V.Arrow ω core O, (V.jumpDrop ω core u e.val) * (V.jumpDrop ω core u e.val)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Fintype.sum_bool]
      change V.jumpDrop ω core u e.val ^ 2 +
        V.jumpDrop ω core u (V.reverseJump ω core e.val) ^ 2 = 2 * _
      rw [V.jumpDrop_reverse, neg_sq]
      change V.jumpDrop ω core u e.val ^ 2 + V.jumpDrop ω core u e.val ^ 2 =
        2 * (V.jumpDrop ω core u e.val * V.jumpDrop ω core u e.val)
      ring

/-- A family of distinct labelled end darts pays for its comparisons at
most twice in the directed energy, even if both ends select one route. -/
theorem sum_distinct_jumpDrop_sq_le {F : Type*} [Fintype F] (O : V.Orientation ω core)
    (u : V.Interior ω core → ℝ) (f : F → V.Jump ω core) (hf : Function.Injective f) :
    (∑ i, V.jumpDrop ω core u (f i) ^ 2) ≤ 2 * (V.directed ω core O).energy u := by
  classical
  rw [← V.sum_jumpDrop_sq ω core O u]
  calc
    _ = ∑ e ∈ Finset.univ.image f, V.jumpDrop ω core u e ^ 2 :=
      (Finset.sum_image (fun _ _ _ _ h => hf h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- A budget for finite sets of allowed signed jump labels. The
factor two counts opposite signs of the same oriented edge. -/
def JumpCharge (u : V.Interior ω core → ℝ) (P : V.Jump ω core → Prop) (C : ℝ) : Prop :=
  ∀ edges : Finset (V.Jump ω core), (∀ e ∈ edges, P e) →
    (∑ e ∈ edges, (V.jumpDrop ω core u e)^2) ≤ 2 * C

theorem JumpCharge.injective_sum {u : V.Interior ω core → ℝ} {P : V.Jump ω core → Prop}
    {C : ℝ} (h : V.JumpCharge ω core u P C) {F : Type*} [Fintype F]
    (f : F → V.Jump ω core) (hf : Function.Injective f) (hs : ∀ i, P (f i)) :
    (∑ i, (V.jumpDrop ω core u (f i))^2) ≤ 2 * C := by
  classical
  calc
    _ = ∑ e ∈ Finset.univ.image f, (V.jumpDrop ω core u e)^2 :=
      (Finset.sum_image (fun _ _ _ _ he => hf he)).symm
    _ ≤ _ := h _ (fun e he => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hs i)

theorem totalJumpCharge (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    V.JumpCharge ω core u (fun _ => True) ((V.directed ω core O).energy u) := by
  classical
  intro edges _
  rw [← V.sum_jumpDrop_sq ω core O u]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- If the physical route ends at a cut or boundary port, grounding gives
the square of the starting potential at the cost of that one route. -/
theorem tail_sq_le_energy_of_terminal_jump (O : V.Orientation ω core)
    (u : V.Interior ω core → ℝ) (e : V.Jump ω core) (t : V.Terminal)
    (ht : V.reverseJump ω core e = V.terminalJump ω core t) :
    (DirectedNetwork.zeroExtend u (V.activeTail ω core e)) ^ 2 ≤ (V.directed ω core O).energy u := by
  have h := V.jumpDrop_sq_le_energy ω core O u e
  rw [jumpDrop, ht, V.activeTail_terminalJump, DirectedNetwork.zeroExtend_inr,
    zero_sub, neg_sq] at h
  exact h

/-- A comparison split by a cut can be charged to its two distinct
grounding legs at factor two, without counting other routes. -/
theorem split_drop_le_grounding_jumps (u : V.Interior ω core → ℝ)
    (e f : V.Jump ω core) (t t' : V.Terminal)
    (he : V.reverseJump ω core e = V.terminalJump ω core t)
    (hf : V.reverseJump ω core f = V.terminalJump ω core t') :
    (DirectedNetwork.zeroExtend u (V.activeTail ω core e) -
      DirectedNetwork.zeroExtend u (V.activeTail ω core f)) ^ 2 ≤
      2 * ((V.jumpDrop ω core u e) ^ 2 + (V.jumpDrop ω core u f) ^ 2) := by
  simp only [jumpDrop, he, hf, V.activeTail_terminalJump, DirectedNetwork.zeroExtend_inr,
    zero_sub, neg_sq]
  exact sq_drop_le_two_grounded _ _

end

end LorentzMirror.Moments.CutVolume
