module

public import Lorentz.AllScaleAxialSupply.Means
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AllScaleAxialSupply

open Classical MeasureTheory Lorentz.Geometry Lorentz.RectangleElongation Lorentz.ExactTubeParameters

noncomputable def boxCrossings (W : Finset Vertex) (axis : SeedData) (T : ProjectedBox)
    (ω : Config) : Finset (CutStub (boxCut W axis T)) :=
  crossingStarts (boxCut W axis T) (LeftGate axis T) (RightGate axis T) ω

/-- A single estimate for the actual local count, including the
bounded-mean exceptions. The ambient square may also be enlarged to
contain the entire rectangle. -/
theorem exists_all_index_axial_supply (q : ℝ) (hq : 0 < q ∧ q < 1)
    (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ (out threshold prefactor : ℝ) (R : ℕ), 0 < out ∧ 0 < threshold ∧ 1 ≤ prefactor ∧
      2*B ≤ (R : ℝ) ∧
      ∀ (u : ℕ) (T : ProjectedBox), BoxBounds T (B*scale u) →
        δ*scale u ≤ boxWidth T → δ*scale u ≤ boxHeight T →
        ∀ (axis : SeedData), axis = axialDirection ∨ axis = rotateSeed axialDirection →
        ∀ center : Vertex,
          let W := square center (R*2^u)
          let A := shiftedBox axis center T
          (threshold ≤ κ q hq u → out*κ q hq u ≤ boxMean q hq W axis A) ∧
          (iidLaw q hq).real {ω | ((boxCrossings W axis A ω).card : ℝ) ≤ out*κ q hq u/2} ≤
            prefactor * Real.exp (-(out*κ q hq u)/1536) := by
  obtain ⟨out,L,R,ho,hL,_,h⟩ := exists_all_index_axial_means q hq δ B hδ hB
  let R' := max R ⌈2*B⌉₊
  let prefactor := Real.exp (out*L/1536)
  have hp : 1 ≤ prefactor := Real.one_le_exp (by positivity)
  have hr : 2*B ≤ (R' : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨out,L,prefactor,R',ho,hL,hp,hr,?_⟩
  intro u T hT hW hH axis hAxis center
  let W := square center (R'*2^u)
  let A := shiftedBox axis center T
  have hEnlarge : square center (R*2^u) ⊆ W :=
    square_mono center (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hMean (hLarge : L ≤ κ q hq u) : out*κ q hq u ≤ boxMean q hq W axis A :=
    (h u T hLarge hT hW hH axis hAxis center).trans (boxMean_window_mono q hq hEnlarge axis A)
  refine ⟨hMean,?_⟩
  by_cases hLarge : L ≤ κ q hq u
  · exact (gate_count_lower_tail (boxCut W axis A) (LeftGate axis A) (RightGate axis A)
      q hq (out*κ q hq u) (hMean hLarge)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hp)
  · change (iidLaw q hq).real {ω | ((boxCrossings W axis A ω).card : ℝ) ≤ out*κ q hq u/2} ≤ _
    refine measureReal_le_one.trans ?_
    rw [show prefactor = Real.exp (out*L/1536) from rfl,← Real.exp_add]
    apply Real.one_le_exp
    have hh := mul_le_mul_of_nonneg_left (lt_of_not_ge hLarge).le ho.le
    linarith only [hh]

end Lorentz.AllScaleAxialSupply
