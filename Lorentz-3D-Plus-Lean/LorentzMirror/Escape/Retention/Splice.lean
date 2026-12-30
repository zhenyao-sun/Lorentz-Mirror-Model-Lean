import LorentzMirror.Escape.Retention.ForestCount
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace LorentzMirror.Retention

open Function Matrix

variable {V : Type*}

/-- `EndsAt next x y` records the terminal arrow reached by following `next`
from label `x`. Labels with no successor are terminal arrows. -/
inductive EndsAt (next : V → Option V) : V → V → Prop
  | terminal {x} : next x = none → EndsAt next x x
  | step {x z y} : next x = some z → EndsAt next z y → EndsAt next x y

namespace EndsAt

theorem reachesSink {next : V → Option V} {x y : V} (h : EndsAt next x y) :
    ReachesSink next x := by
  induction h with
  | terminal h => exact reachesSink_of_exit h
  | step h _ ih => exact (reachesSink_iff_next h).mpr ih

theorem exists_of_reachesSink {next : V → Option V} {x : V} (h : ReachesSink next x) :
    ∃ y, EndsAt next x y := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    cases heq : next x with
    | none => exact ⟨x, .terminal heq⟩
    | some z =>
      have hz : (fun a : Option V => a.bind next)^[n] (some z) = none := by
        simpa [iterate_succ_apply, heq] using hn
      obtain ⟨y, hy⟩ := ih hz
      exact ⟨y, .step heq hy⟩

theorem unique {next : V → Option V} {x y z : V} (hy : EndsAt next x y)
    (hz : EndsAt next x z) : y = z := by
  induction hy generalizing z with
  | terminal h => cases hz with
    | terminal _ => rfl
    | step hn _ => simp [h] at hn
  | step h _ ih => cases hz with
    | terminal hn => simp [h] at hn
    | step hn hs =>
      have he := Option.some.inj (h.symm.trans hn)
      subst he
      exact ih hs

end EndsAt

variable [DecidableEq V]

/-- A splice replaces a terminal successor by the label at which to continue.
The two arrow labels remain distinct in the description of the traversal. -/
def splice (next : V → Option V) (sink source : V) : V → Option V :=
  Function.update next sink (some source)

private theorem splice_preserves_step {next : V → Option V} {sink source x y : V}
    (hsink : next sink = none) (hxy : next x = some y) : splice next sink source x = some y := by
  have hne : x ≠ sink := by
    rintro rfl
    simp [hsink] at hxy
  rwa [splice, Function.update_of_ne hne]

theorem EndsAt.splice_away {next : V → Option V} {sink source x y : V}
    (hxy : EndsAt next x y) (hsink : next sink = none) (hy : y ≠ sink) :
    EndsAt (splice next sink source) x y := by
  induction hxy with
  | terminal h => exact .terminal (by rwa [splice, Function.update_of_ne hy])
  | step h _ ih => exact .step (splice_preserves_step hsink h) (ih hy)

theorem EndsAt.splice_through {next : V → Option V} {sink source x y : V}
    (h : EndsAt next x sink) (hsink : next sink = none)
    (hr : EndsAt (splice next sink source) source y) : EndsAt (splice next sink source) x y := by
  induction h with
  | terminal => exact .step (by simp [splice]) hr
  | step hh _ ih => exact .step (splice_preserves_step hsink hh) (ih hsink hr)

omit [DecidableEq V] in
private theorem EndsAt.rank_le {next : V → Option V} {x y : V}
    (h : EndsAt next x y) (rank : V → ℕ)
    (hstep : ∀ a b, next a = some b → rank b ≤ rank a) : rank y ≤ rank x := by
  induction h with
  | terminal => exact le_rfl
  | @step x z _ hz _ ih => exact ih.trans (hstep x z hz)

/-- Gluing a sink arrow to a source arrow preserves acyclicity exactly when
they are from different terminal paths. The statement uses only the successor
map, so it covers parallel labelled arrows and terminal-to-terminal paths. -/
theorem splice_acyclic_iff {next : V → Option V} {sink source : V}
    (hsink : next sink = none) (hacyclic : ∀ x, ReachesSink next x) :
    (∀ x, ReachesSink (splice next sink source) x) ↔ ¬ EndsAt next source sink := by
  constructor
  · intro hnew hsame
    let rank : V → ℕ := fun x => Nat.find (hnew x)
    have hle := hsame.rank_le rank fun _ _ h =>
      (sinkHeight_lt hnew (splice_preserves_step hsink h)).le
    have hlt : rank source < rank sink := sinkHeight_lt hnew (by simp [splice])
    exact hlt.not_ge hle
  · intro hdifferent x
    obtain ⟨z, hz⟩ := EndsAt.exists_of_reachesSink (hacyclic source)
    have hne : z ≠ sink := fun h => hdifferent (h ▸ hz)
    obtain ⟨y, hy⟩ := EndsAt.exists_of_reachesSink (hacyclic x)
    by_cases heq : y = sink
    · subst y
      exact (hy.splice_through hsink (hz.splice_away hsink hne)).reachesSink
    · exact (hy.splice_away hsink heq).reachesSink

variable {K : Type*} [Field K] [Fintype V]

/-- Matrix ratio for the terminal splice. The row is the tail of the exiting
arrow and the column is the head of the entering arrow. -/
theorem det_splice_ratio (L : Matrix V V K) (hL : L.det ≠ 0) (x y : V) :
    (L - Matrix.single y x (1 : K)).det / L.det = 1 - L⁻¹ x y := by
  classical
  let u : V → K := fun i => if i = y then -1 else 0
  let v : V → K := fun i => if i = x then 1 else 0
  have hmat : L - Matrix.single y x (1 : K) =
      L + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    by_cases hi : i = y <;> by_cases hj : j = x <;>
      simp [Matrix.mul_apply, Matrix.single, u, v, hi, hj, Ne.symm, sub_eq_add_neg]
  rw [hmat, Matrix.det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hL) u v,
    mul_div_cancel_left₀ _ hL]
  simp [Matrix.det_unique, Matrix.mul_apply, u, v, sub_eq_add_neg]

/-- Ratio of the outgoing determinants after deleting the split vertices.
The result is algebraic and does not assume that the full determinant is
nonzero. In a feasible network the determinants are nonzero. -/
theorem det_split_ratio {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix V V K) (B : Matrix V W K) (C : Matrix W V K) (D : Matrix W W K)
    (hD : D.det ≠ 0) :
    D.det / (Matrix.fromBlocks A B C D).det = (A - B * D⁻¹ * C).det⁻¹ := by
  let _ := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, div_mul_eq_div_div,
    div_self hD, one_div]

end LorentzMirror.Retention
