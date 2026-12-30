module

public import Lorentz.RectangleElongation.RankAdapter
public import Lorentz.SeedShortening
public import Lorentz.SeedDiameter
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function MeasureTheory Lorentz.Geometry Lorentz.Surgery

/-- The containing ambient window is irrelevant when the geometric
rectangle cuts out identical lattice vertices. -/
theorem projected_count_congr_ambient {W W' : Finset Vertex} {axis : SeedData}
    {R : ProjectedBox} (h : boxCut W axis R = boxCut W' axis R) (ω : Config) :
    (crossingStarts (boxCut W axis R) (LeftGate axis R) (RightGate axis R) ω).card =
      (crossingStarts (boxCut W' axis R) (LeftGate axis R) (RightGate axis R) ω).card := by rw [h]

private theorem integrable_projected_crossings (W : Finset Vertex) (axis : SeedData)
    (R : ProjectedBox) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ ((crossingStarts (boxCut W axis R) (LeftGate axis R)
      (RightGate axis R) ω).card : ℝ)) μ := by
  simpa only [projected_crossing_card] using integrable_seedCrossings W (0,0) 1 0 (boxTemplate axis R) μ

/-- Widening only the short sides leaves the two terminal gate bonds
outside, so every original crossing retains its full stopped trace. -/
theorem projected_count_widen (W : Finset Vertex) (axis : SeedData) (S : ProjectedBox)
    (bottom top : ℝ) (hB : bottom ≤ S.bottom) (hT : S.top ≤ top) (ω : Config) :
    let T : ProjectedBox := ⟨S.left,S.right,bottom,top⟩
    (crossingStarts (boxCut W axis S) (LeftGate axis S) (RightGate axis S) ω).card ≤
      (crossingStarts (boxCut W axis T) (LeftGate axis T) (RightGate axis T) ω).card := by
  let T : ProjectedBox := ⟨S.left,S.right,bottom,top⟩
  let A := crossingStarts (boxCut W axis S) (LeftGate axis S) (RightGate axis S) ω
  let B := crossingStarts (boxCut W axis T) (LeftGate axis T) (RightGate axis T) ω
  have hsub := boxCut_mono W axis (A := S) (B := T) le_rfl le_rfl hB hT
  have hm (a : A) : FullCrossing (LeftGate axis S) (RightGate axis S) a.val ω :=
    (Finset.mem_filter.mp a.property).2
  have htail (a : A) : a.val.dart.tail ∉ boxCut W axis T :=
    fun h ↦ (mem_boxCut.mp h).2.1.not_ge (hm a).1
  let f (a : A) := liftCutStub hsub a.val (htail a)
  have hmem (a : A) : f a ∈ B := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(hm a).1,?_⟩
    have hlast := AxialSeed.terminal_last a.val ω
    have ht : (f a).trace ω = a.val.trace ω :=
      liftCutStub_trace_eq _ _ _ _ _ hlast
        (fun h ↦ (mem_boxCut.mp h).2.2.1.not_ge (hm a).2)
    have he := congrArg List.getLast? ht
    rw [AxialSeed.terminal_last,hlast] at he
    change AxialSeed.terminalExit ω (f a) ∈ RightGate axis T
    have he' := congrArg Dart.head (Option.some.inj he)
    unfold AxialSeed.terminalExit
    rw [he']
    exact (hm a).2
  have hInj : Injective f := by
    intro a b hab
    exact Subtype.ext (LocalCounts.stub_eq_of_dart_eq (congrArg (fun t : CutStub (boxCut W axis T) ↦ t.dart) hab))
  simpa only [Finset.card_univ, Fintype.card_coe, A, B, T] using
    Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset A)) (fun a _ ↦ hmem a) hInj.injOn

/-- A shorter and wider box inherits every crossing in the specified direction. -/
theorem projected_count_shorten_widen (W : Finset Vertex) (axis : SeedData) (S T : ProjectedBox)
    (hUnit : axis.1.1^2+axis.1.2^2=1)
    (hL : S.left ≤ T.left) (hR : T.right ≤ S.right)
    (hB : T.bottom ≤ S.bottom) (hT : S.top ≤ T.top) (hWidth : T.left+1 < T.right) (ω : Config) :
    (crossingStarts (boxCut W axis S) (LeftGate axis S) (RightGate axis S) ω).card ≤
      (crossingStarts (boxCut W axis T) (LeftGate axis T) (RightGate axis T) ω).card := by
  let B : ProjectedBox := ⟨S.left,S.right,T.bottom,T.top⟩
  refine (projected_count_widen W axis S T.bottom T.top hB hT ω).trans ?_
  rw [projected_crossing_card W axis B,projected_crossing_card]
  have hx : T.left+2*(0 : ℝ)+1 < T.right-2*0 := by simpa using hWidth
  exact seedCrossings_card_le_shorten W (0,0) 1 0 (boxTemplate axis B)
    T.left T.right ω hUnit (by norm_num) hL hR hx

theorem mean_projected_shorten_widen (W : Finset Vertex) (axis : SeedData) (S T : ProjectedBox)
    (hUnit : axis.1.1^2+axis.1.2^2=1) (hL : S.left ≤ T.left) (hR : T.right ≤ S.right)
    (hB : T.bottom ≤ S.bottom) (hT : S.top ≤ T.top) (hWidth : T.left+1 < T.right)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (∫ ω, ((crossingStarts (boxCut W axis S) (LeftGate axis S) (RightGate axis S) ω).card : ℝ)
        ∂iidLaw q hq) ≤
      ∫ ω, ((crossingStarts (boxCut W axis T) (LeftGate axis T) (RightGate axis T) ω).card : ℝ)
        ∂iidLaw q hq :=
  integral_mono (integrable_projected_crossings _ _ _ _) (integrable_projected_crossings _ _ _ _)
    (fun ω ↦ Nat.cast_le.mpr (projected_count_shorten_widen W axis S T hUnit hL hR hB hT hWidth ω))

/-- Integer rounding in Cartesian coordinates costs at most two physical
units in each orthogonal projection. -/
theorem exists_rounded_projected_center (axis : SeedData) (hUnit : axis.1.1^2+axis.1.2^2=1)
    (u v : ℝ) :
    ∃ c : Vertex, |seedLong axis c.toPoint-u| ≤ 2 ∧ |seedShort axis c.toPoint-v| ≤ 2 := by
  let a := axis.1.1
  let b := axis.1.2
  let x := a*u-b*v
  let y := b*u+a*v
  let c : Vertex := (⌊x⌋,⌊y⌋)
  let p : Point := ((c.1 : ℝ)-x,(c.2 : ℝ)-y)
  have hp₁ : |p.1| ≤ 1 := abs_le.mpr
    ⟨by have h := Int.lt_floor_add_one x; dsimp [p,c]; linarith,
      by have h := Int.floor_le x; dsimp [p,c]; linarith⟩
  have hp₂ : |p.2| ≤ 1 := abs_le.mpr
    ⟨by have h := Int.lt_floor_add_one y; dsimp [p,c]; linarith,
      by have h := Int.floor_le y; dsimp [p,c]; linarith⟩
  have hA : |a| ≤ 1 := abs_le_of_sq_le_sq (by dsimp [a]; nlinarith [sq_nonneg axis.1.2]) zero_le_one
  have hB : |b| ≤ 1 := abs_le_of_sq_le_sq (by dsimp [b]; nlinarith [sq_nonneg axis.1.1]) zero_le_one
  have hX : seedLong axis c.toPoint-u = seedLong axis p := by
    dsimp [seedLong,p,c,Vertex.toPoint,x,y,a,b]
    linear_combination u*hUnit
  have hY : seedShort axis c.toPoint-v = seedShort axis p := by
    dsimp [seedShort,p,c,Vertex.toPoint,x,y,a,b]
    linear_combination v*hUnit
  refine ⟨c,?_ ,?_⟩
  · rw [hX]
    calc
      _ ≤ |a*p.1|+|b*p.2| := abs_add_le _ _
      _ ≤ 2 := by
        rw [abs_mul,abs_mul]
        have := mul_le_mul hA hp₁ (abs_nonneg _) zero_le_one
        have := mul_le_mul hB hp₂ (abs_nonneg _) zero_le_one
        linarith
  · rw [hY]
    calc
      _ ≤ |(-b)*p.1|+|a*p.2| := abs_add_le _ _
      _ ≤ 2 := by
        rw [abs_mul,abs_mul,abs_neg]
        have := mul_le_mul hB hp₁ (abs_nonneg _) zero_le_one
        have := mul_le_mul hA hp₂ (abs_nonneg _) zero_le_one
        linarith

def shiftedBox (axis : SeedData) (c : Vertex) (R : ProjectedBox) : ProjectedBox :=
  ⟨R.left+seedLong axis c.toPoint,R.right+seedLong axis c.toPoint,
   R.bottom+seedShort axis c.toPoint,R.top+seedShort axis c.toPoint⟩

private theorem translate_seed_corresp (axis : SeedData) (c v : Vertex) :
    seedLong axis (seedLatticePoint c.toPoint 1 v) =
      seedLong axis v.toPoint-seedLong axis c.toPoint ∧
    seedShort axis (seedLatticePoint c.toPoint 1 v) =
      seedShort axis v.toPoint-seedShort axis c.toPoint := by
  constructor
  · simp [seedLatticePoint,Vertex.toPoint,seedLong]; ring
  · simp [seedLatticePoint,Vertex.toPoint,seedShort]; ring

theorem shifted_projected_card (c : Vertex) (r : ℕ) (axis : SeedData) (R : ProjectedBox)
    (ω : Config) :
    (crossingStarts (boxCut (square c r) axis (shiftedBox axis c R))
      (LeftGate axis (shiftedBox axis c R)) (RightGate axis (shiftedBox axis c R)) ω).card =
      (seedCrossings (square c r) c.toPoint 1 0 (boxTemplate axis R) ω).card := by
  have hCut : seedCut (square c r) c.toPoint 1 0 (boxTemplate axis R) =
      boxCut (square c r) axis (shiftedBox axis c R) := by
    ext v
    have h := translate_seed_corresp axis c v
    simp only [seedCut,Finset.mem_filter,mem_boxCut,boxTemplate,seedLong,seedShort,shiftedBox,
      mul_zero,add_zero,sub_zero] at *
    exact and_congr_right (fun _ ↦ ⟨fun ⟨hl,hr,hb,ht⟩ ↦
      ⟨by linarith [h.1],by linarith [h.1],by linarith [h.2],by linarith [h.2]⟩,
      fun ⟨hl,hr,hb,ht⟩ ↦
      ⟨by linarith [h.1],by linarith [h.1],by linarith [h.2],by linarith [h.2]⟩⟩)
  unfold seedCrossings
  rw [hCut]
  unfold crossingStarts
  congr 1
  apply Finset.filter_congr
  intro a _
  rw [FullCrossing,SeedGateCrossing,terminal_head?_eq,AxialSeed.terminal_last]
  simp only [Option.some.injEq, boxTemplate,mul_zero,add_zero,sub_zero,
    LeftGate,RightGate,shiftedBox,Set.mem_ofPred_eq]
  let d := (successor ω)^[a.exitIndex ω] a.dart
  have h₁ := (translate_seed_corresp axis c a.dart.tail).1
  have h₂ := (translate_seed_corresp axis c d.head).1
  constructor
  · rintro ⟨hl,hr⟩
    change R.right+seedLong axis c.toPoint ≤ seedLong axis d.head.toPoint at hr
    refine ⟨a.dart,d,rfl,rfl,?_ ,?_⟩
    · change seedLong axis (seedLatticePoint c.toPoint 1 a.dart.tail) ≤ R.left
      linarith only [h₁,hl]
    · change R.right ≤ seedLong axis (seedLatticePoint c.toPoint 1 d.head)
      linarith only [h₂,hr]
  · rintro ⟨first,last,hFirst,hLast,hl,hr⟩
    subst first
    subst last
    change seedLong axis (seedLatticePoint c.toPoint 1 a.dart.tail) ≤ R.left at hl
    change R.right ≤ seedLong axis (seedLatticePoint c.toPoint 1 d.head) at hr
    change _ ∧ R.right+seedLong axis c.toPoint ≤ seedLong axis d.head.toPoint
    exact ⟨by linarith only [h₁,hl],by linarith only [h₂,hr]⟩

theorem mean_projected_translate (c : Vertex) (r : ℕ) (axis : SeedData) (R : ProjectedBox)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (∫ ω, ((crossingStarts (boxCut (square c r) axis (shiftedBox axis c R))
      (LeftGate axis (shiftedBox axis c R)) (RightGate axis (shiftedBox axis c R)) ω).card : ℝ) ∂iidLaw q hq) =
      ∫ ω, ((crossingStarts (boxCut (square 0 r) axis R)
        (LeftGate axis R) (RightGate axis R) ω).card : ℝ) ∂iidLaw q hq := by
  simp only [shifted_projected_card]
  simp only [projected_crossing_card]
  have hzero : (0 : Vertex).toPoint = (0,0) := by
    change ((↑(0 : ℤ) : ℝ), (↑(0 : ℤ) : ℝ)) = (0,0)
    simp
  have h := mean_seedCrossings_translate c r 1 0 (boxTemplate axis R) q hq
  rw [hzero] at h
  exact h

/-- Positive room in both dimensions absorbs the full lattice rounding
error. The resulting translate can then be shortened and widened. -/
theorem exists_shifted_seed_in_target (axis : SeedData) (hUnit : axis.1.1^2+axis.1.2^2=1)
    (S T : ProjectedBox) (hWidth : T.right-T.left+4 ≤ S.right-S.left)
    (hHeight : S.top-S.bottom+4 ≤ T.top-T.bottom) :
    ∃ c : Vertex,
      (shiftedBox axis c S).left ≤ T.left ∧ T.right ≤ (shiftedBox axis c S).right ∧
      T.bottom ≤ (shiftedBox axis c S).bottom ∧ (shiftedBox axis c S).top ≤ T.top := by
  let u := (T.left+T.right-S.left-S.right)/2
  let v := (T.bottom+T.top-S.bottom-S.top)/2
  obtain ⟨c,hu,hv⟩ := exists_rounded_projected_center axis hUnit u v
  obtain ⟨hu₀,hu₁⟩ := abs_le.mp hu
  obtain ⟨hv₀,hv₁⟩ := abs_le.mp hv
  dsimp [u,v] at hu₀ hu₁ hv₀ hv₁
  refine ⟨c,?_ ,?_ ,?_ ,?_⟩ <;> dsimp [shiftedBox]
  · linarith only [hu₁,hWidth]
  · linarith only [hu₀,hWidth]
  · linarith only [hv₀,hHeight]
  · linarith only [hv₁,hHeight]


/-- If the ambient window contains the selected translated seed, its
mean bound transfers to the exact target without changing its gates. -/
theorem mean_seed_placed (W : Finset Vertex) (radius : ℕ) (axis : SeedData)
    (S T : ProjectedBox) (hUnit : axis.1.1^2+axis.1.2^2=1)
    (hWidth : T.right-T.left+4 ≤ S.right-S.left)
    (hHeight : S.top-S.bottom+4 ≤ T.top-T.bottom) (hGap : T.left+1 < T.right)
    (hAmbient : ∀ c, let S' := shiftedBox axis c S
      S'.left ≤ T.left → T.right ≤ S'.right → T.bottom ≤ S'.bottom → S'.top ≤ T.top →
      boxCut W axis S' = boxCut (square c radius) axis S')
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (∫ ω, ((crossingStarts (boxCut (square 0 radius) axis S)
      (LeftGate axis S) (RightGate axis S) ω).card : ℝ) ∂iidLaw q hq) ≤
      ∫ ω, ((crossingStarts (boxCut W axis T) (LeftGate axis T) (RightGate axis T) ω).card : ℝ)
        ∂iidLaw q hq := by
  obtain ⟨c,hl,hr,hb,ht⟩ := exists_shifted_seed_in_target axis hUnit S T hWidth hHeight
  let S' := shiftedBox axis c S
  have hω (ω : Config) := projected_count_congr_ambient (hAmbient c hl hr hb ht) ω
  have hMean := (mean_projected_translate c radius axis S q hq).symm
  simp only [← hω] at hMean
  exact hMean.le.trans (mean_projected_shorten_widen W axis S' T hUnit hl hr hb ht hGap q hq)

theorem crossingStarts_reverse_card (inside : Finset Vertex) (left right : Set Vertex) (ω : Config) :
    (crossingStarts inside left right ω).card = (crossingStarts inside right left ω).card := by
  have h (A B : Set Vertex) :
      (crossingStarts inside A B ω).card ≤ (crossingStarts inside B A ω).card := by
    let S := crossingStarts inside A B ω
    let T := crossingStarts inside B A ω
    let f (s : S) := LocalCounts.otherEnd s.val ω
    have hf (s : S) : f s ∈ T := by
      have h := (Finset.mem_filter.mp s.property).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(otherEnd_tail s.val ω).symm ▸ h.2,
        (otherEnd_exit s.val ω).symm ▸ h.1⟩
    have hinj : Injective f := by
      intro s t hst
      apply Subtype.ext
      have h := congrArg (fun a : CutStub inside ↦ LocalCounts.otherEnd a ω) hst
      simpa only [f,LocalCounts.otherEnd_otherEnd] using h
    simpa only [Finset.card_univ,Fintype.card_coe,S,T] using
      Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset S)) (fun a _ ↦ hf a) hinj.injOn
  exact le_antisymm (h left right) (h right left)

def transverseBox (R : ProjectedBox) : ProjectedBox :=
  ⟨R.bottom,R.top,-R.right,-R.left⟩

theorem transverse_box_cut (W : Finset Vertex) (axis : SeedData) (R : ProjectedBox) :
    boxCut W axis R = boxCut W (rotateSeed axis) (transverseBox R) := by
  ext v
  simp only [mem_boxCut,transverseBox,rotateSeed,seedLong,seedShort,neg_mul]
  exact and_congr_right fun _ ↦ ⟨fun ⟨hl,hr,hb,ht⟩ ↦
    ⟨hb,ht,by linarith only [hr],by linarith only [hl]⟩,fun ⟨hb,ht,hl,hr⟩ ↦
      ⟨by linarith only [hr],by linarith only [hl],hb,ht⟩⟩

theorem transverse_projected_card (W : Finset Vertex) (axis : SeedData) (R : ProjectedBox)
    (ω : Config) :
    (crossingStarts (boxCut W axis R) (BottomGate axis R) (TopGate axis R) ω).card =
      (crossingStarts (boxCut W (rotateSeed axis) (transverseBox R))
        (LeftGate (rotateSeed axis) (transverseBox R))
        (RightGate (rotateSeed axis) (transverseBox R)) ω).card := by
  rw [transverse_box_cut]
  rfl

theorem mean_projected_rotate (radius : ℕ) (axis : SeedData) (R : ProjectedBox)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (∫ ω, ((crossingStarts (boxCut (square 0 radius) (rotateSeed axis) R)
      (LeftGate (rotateSeed axis) R) (RightGate (rotateSeed axis) R) ω).card : ℝ) ∂iidLaw q hq) =
      ∫ ω, ((crossingStarts (boxCut (square 0 radius) axis R)
        (LeftGate axis R) (RightGate axis R) ω).card : ℝ) ∂iidLaw q hq := by
  have hW : rotatedWindow (square 0 radius) = square 0 radius := by
    ext v
    simp only [rotatedWindow,Finset.mem_map_equiv,mem_square,rotateVertex,Prod.fst_zero,Prod.snd_zero]
    rcases v with ⟨x,y⟩
    simp
    omega
  have hP : rotatePoint ((0,0) : Point) = (0,0) := by simp [rotatePoint]
  have hA : rotateSeed (boxTemplate axis R) = boxTemplate (rotateSeed axis) R := rfl
  simp only [projected_crossing_card]
  have h := mean_seedCrossings_rotate (square 0 radius) (0,0) 1 0 (boxTemplate axis R) q hq
  rw [hW,hP,hA] at h
  exact h


private theorem cartesian_bound_of_projected (axis : SeedData) (hUnit : axis.1.1^2+axis.1.2^2=1)
    (p : Point) (B : ℝ) (hl : |seedLong axis p| ≤ B) (hs : |seedShort axis p| ≤ B) :
    |p.1| ≤ 2*B ∧ |p.2| ≤ 2*B := by
  let a := axis.1.1
  let b := axis.1.2
  let U := seedLong axis p
  let V := seedShort axis p
  have hA : |a| ≤ 1 := abs_le_of_sq_le_sq (by dsimp [a]; nlinarith [sq_nonneg axis.1.2]) zero_le_one
  have hB : |b| ≤ 1 := abs_le_of_sq_le_sq (by dsimp [b]; nlinarith [sq_nonneg axis.1.1]) zero_le_one
  have hx : p.1 = a*U-b*V := by
    dsimp [a,b,U,V,seedLong,seedShort]
    linear_combination -p.1*hUnit
  have hy : p.2 = b*U+a*V := by
    dsimp [a,b,U,V,seedLong,seedShort]
    linear_combination -p.2*hUnit
  have hAu := mul_le_mul hA hl (abs_nonneg _) zero_le_one
  have hBu := mul_le_mul hB hl (abs_nonneg _) zero_le_one
  have hAv := mul_le_mul hA hs (abs_nonneg _) zero_le_one
  have hBv := mul_le_mul hB hs (abs_nonneg _) zero_le_one
  constructor
  · rw [hx]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [hAu,hBv]
  · rw [hy]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [hBu,hAv]

/-- Numerical bounds on the source width and target location imply
that the exact translated cut is present in both enclosing squares. -/
theorem translated_cut_eq_of_bounds (axis : SeedData) (hUnit : axis.1.1^2+axis.1.2^2=1)
    (S T : ProjectedBox) (B C : ℝ) (hC : 0 ≤ C) (c : Vertex) (radius : ℕ)
    (hRadius : 4*B+2*C ≤ radius)
    (hSource : -B ≤ S.left ∧ S.right ≤ B ∧ -B ≤ S.bottom ∧ S.top ≤ B)
    (hTarget : T.left ≤ C ∧ -C ≤ T.right ∧ -C ≤ T.bottom ∧ T.top ≤ C)
    (hFits : let S' := shiftedBox axis c S
      S'.left ≤ T.left ∧ T.right ≤ S'.right ∧ T.bottom ≤ S'.bottom ∧ S'.top ≤ T.top) :
    boxCut (square 0 radius) axis (shiftedBox axis c S) =
      boxCut (square c radius) axis (shiftedBox axis c S) := by
  let U := seedLong axis c.toPoint
  let V := seedShort axis c.toPoint
  change S.left+U ≤ T.left ∧ T.right ≤ S.right+U ∧
    T.bottom ≤ S.bottom+V ∧ S.top+V ≤ T.top at hFits
  ext v
  simp only [mem_boxCut,shiftedBox]
  constructor
  · rintro ⟨_,hL,hR,hB,hT⟩
    have h := translate_seed_corresp axis c v
    have hl : |seedLong axis (seedLatticePoint c.toPoint 1 v)| ≤ B :=
      abs_le.mpr ⟨by linarith only [hSource.1,h.1,hL],by linarith only [hSource.2.1,h.1,hR]⟩
    have hs : |seedShort axis (seedLatticePoint c.toPoint 1 v)| ≤ B :=
      abs_le.mpr ⟨by linarith only [hSource.2.2.1,h.2,hB],by linarith only [hSource.2.2.2,h.2,hT]⟩
    have hc := cartesian_bound_of_projected axis hUnit _ _ hl hs
    have hBp : 0 ≤ B := (abs_nonneg _).trans hl
    have hh : 2*B ≤ (radius : ℝ) := by linarith only [hRadius,hBp,hC]
    have hx := abs_le.mp (hc.1.trans hh)
    have hy := abs_le.mp (hc.2.trans hh)
    simp only [seedLatticePoint,Vertex.toPoint,one_mul] at hx hy
    have hMem : v ∈ square c radius := by
      apply (mem_square _ _ _).mpr
      refine ⟨?_,?_,?_,?_⟩
      · exact_mod_cast (show (c.1 : ℝ)-(radius : ℝ) ≤ v.1 by linarith only [hx.1])
      · exact_mod_cast (show (v.1 : ℝ) ≤ c.1+(radius : ℝ) by linarith only [hx.2])
      · exact_mod_cast (show (c.2 : ℝ)-(radius : ℝ) ≤ v.2 by linarith only [hy.1])
      · exact_mod_cast (show (v.2 : ℝ) ≤ c.2+(radius : ℝ) by linarith only [hy.2])
    exact ⟨hMem,hL,hR,hB,hT⟩
  · rintro ⟨_,hL,hR,hB,hT⟩
    have hU : |U| ≤ B+C := abs_le.mpr
      ⟨by linarith only [hSource.2.1,hFits.2.1,hTarget.2.1],
       by linarith only [hSource.1,hFits.1,hTarget.1]⟩
    have hl : |seedLong axis v.toPoint| ≤ 2*B+C := abs_le.mpr
      ⟨by linarith only [hSource.1,(abs_le.mp hU).1,hL],
       by linarith only [hSource.2.1,(abs_le.mp hU).2,hR]⟩
    have hBp : 0 ≤ B := by linarith only [hSource.2.2.1,hSource.2.2.2,hB,hT]
    have hs : |seedShort axis v.toPoint| ≤ 2*B+C := abs_le.mpr
      ⟨by linarith only [hFits.2.2.1,hTarget.2.2.1,hB,hBp],
       by linarith only [hFits.2.2.2,hTarget.2.2.2,hT,hBp]⟩
    have hc := cartesian_bound_of_projected axis hUnit _ _ hl hs
    have hh : 2*(2*B+C) ≤ (radius : ℝ) := by linarith only [hRadius]
    have hx := abs_le.mp (hc.1.trans hh)
    have hy := abs_le.mp (hc.2.trans hh)
    change -(radius : ℝ) ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ radius at hx
    change -(radius : ℝ) ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ radius at hy
    have hMem : v ∈ square 0 radius := by
      apply (mem_square _ _ _).mpr
      simp only [Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add]
      exact ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2,by exact_mod_cast hy.1,by exact_mod_cast hy.2⟩
    exact ⟨hMem,hL,hR,hB,hT⟩

end Lorentz.RectangleElongation
