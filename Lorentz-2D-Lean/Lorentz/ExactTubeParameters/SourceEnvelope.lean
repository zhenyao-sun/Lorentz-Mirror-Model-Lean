module

public import Lorentz.ExactTubeParameters.UniformPropagation
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open Classical MeasureTheory Lorentz.Geometry Lorentz.RectangleElongation Lorentz.Surgery
  Lorentz.LocalCounts

/-- Every original through crossing plays identically in a larger
enumeration window, since both original endpoint bonds still exit
through the same long gates. -/
theorem boxMean_window_mono (q : ℝ) (hq : 0 < q ∧ q < 1) {W V : Finset Vertex}
    (hWV : W ⊆ V) (axis : SeedData) (S : ProjectedBox) :
    boxMean q hq W axis S ≤ boxMean q hq V axis S := by
  unfold boxMean
  apply integral_mono
    (by simpa only [projected_crossing_card] using integrable_seedCrossings W (0,0) 1 0 (boxTemplate axis S) (iidLaw q hq))
    (by simpa only [projected_crossing_card] using integrable_seedCrossings V (0,0) 1 0 (boxTemplate axis S) (iidLaw q hq))
  intro ω
  apply Nat.cast_le.mpr
  let A := crossingStarts (boxCut W axis S) (LeftGate axis S) (RightGate axis S) ω
  let B := crossingStarts (boxCut V axis S) (LeftGate axis S) (RightGate axis S) ω
  have hCut : boxCut W axis S ⊆ boxCut V axis S :=
    fun v hv ↦ mem_boxCut.mpr ⟨hWV (mem_boxCut.mp hv).1,(mem_boxCut.mp hv).2⟩
  have hm (a : A) : FullCrossing (LeftGate axis S) (RightGate axis S) a.val ω :=
    (Finset.mem_filter.mp a.property).2
  have hOut (a : A) : a.val.dart.tail ∉ boxCut V axis S :=
    fun hv ↦ (mem_boxCut.mp hv).2.1.not_ge (hm a).1
  let f (a : A) := liftCutStub hCut a.val (hOut a)
  have hf (a : A) : f a ∈ B := by
    have hd := AxialSeed.terminal_last a.val ω
    have htrace : (f a).trace ω = a.val.trace ω :=
      liftCutStub_trace_eq _ _ _ _ _ hd (fun h ↦ (mem_boxCut.mp h).2.2.1.not_ge (hm a).2)
    have he := congrArg List.getLast? htrace
    rw [AxialSeed.terminal_last,hd] at he
    have hExit := congrArg Dart.head (Option.some.inj he)
    change AxialSeed.terminalExit ω (f a) = AxialSeed.terminalExit ω a.val at hExit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hm a).1,hExit.symm ▸ (hm a).2⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (stub_eq_of_dart_eq (congrArg (fun a : CutStub (boxCut V axis S) ↦ a.dart) hab))
  simpa only [Finset.card_univ,Fintype.card_coe,A,B] using
    Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset A)) (fun a _ ↦ hf a) hinj.injOn

/-- A positive crossing mean locates the seed geometrically even when
its oracle statement only bounds widths and heights. -/
theorem box_bounds_of_positive_mean (q : ℝ) (hq : 0 < q ∧ q < 1) (r : ℕ)
    (axis : SeedData) (S : ProjectedBox) (hU : axis.1.1^2+axis.1.2^2=1) (L : ℝ)
    (hw : boxWidth S ≤ L) (hh : boxHeight S ≤ L)
    (hp : 0 < boxMean q hq (square 0 r) axis S) :
    BoxBounds S (2*(r : ℝ)+L) := by
  have hNon : (boxCut (square 0 r) axis S).Nonempty := by
    by_contra h
    have hz (ω : Config) : (crossingStarts (boxCut (square 0 r) axis S)
        (LeftGate axis S) (RightGate axis S) ω).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun a _ ↦ h ⟨a.dart.head,a.head_inside⟩
    unfold boxMean at hp
    simp only [hz,Nat.cast_zero,integral_zero,lt_irrefl] at hp
  obtain ⟨v,hv⟩ := hNon
  obtain ⟨hW,hl,hr,hb,ht⟩ := mem_boxCut.mp hv
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := (mem_square 0 v r).mp hW
  simp only [Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add] at hx₀ hx₁ hy₀ hy₁
  have hx : |(v.1 : ℝ)| ≤ r := abs_le.mpr ⟨by exact_mod_cast hx₀,by exact_mod_cast hx₁⟩
  have hy : |(v.2 : ℝ)| ≤ r := abs_le.mpr ⟨by exact_mod_cast hy₀,by exact_mod_cast hy₁⟩
  have hA : |axis.1.1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [hU,sq_nonneg axis.1.2]) zero_le_one
  have hB : |axis.1.2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [hU,sq_nonneg axis.1.1]) zero_le_one
  have hLong : |seedLong axis v.toPoint| ≤ 2*(r : ℝ) := by
    unfold seedLong
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,Vertex.toPoint]
    linarith only [mul_le_mul hA hx (abs_nonneg _) zero_le_one,mul_le_mul hB hy (abs_nonneg _) zero_le_one]
  have hShort : |seedShort axis v.toPoint| ≤ 2*(r : ℝ) := by
    unfold seedShort
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_neg,Vertex.toPoint]
    linarith only [mul_le_mul hB hx (abs_nonneg _) zero_le_one,mul_le_mul hA hy (abs_nonneg _) zero_le_one]
  unfold boxWidth at hw
  unfold boxHeight at hh
  exact ⟨by linarith only [(abs_le.mp hLong).1,hr,hw],
    by linarith only [(abs_le.mp hLong).2,hl,hw],
    by linarith only [(abs_le.mp hShort).1,ht,hh],
    by linarith only [(abs_le.mp hShort).2,hb,hh]⟩

end Lorentz.ExactTubeParameters
