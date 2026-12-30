module

public import Lorentz.EntranceRouteDimensions
public import Lorentz.AllScaleAxialSupply.Means

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory LocalCounts Surgery RectangleElongation ExactTubeParameters PackingExits

/-- The two projected directions used by the common axial supply. Reversal
will recover the other two orientations in the route. -/
def entrancePositiveDir (j : Fin 7) : Direction :=
  if entranceCutDirection j = .east ∨ entranceCutDirection j = .west then .east else .north

def entranceProjectedAxis (j : Fin 7) : SeedData :=
  if entrancePositiveDir j = .east then axialDirection else rotateSeed axialDirection

noncomputable def entranceProjectedBox (c : Vertex) (R g : ℝ) (j : Fin 7) : ProjectedBox :=
  let B := entranceIntegerLimits c R g j
  let dir := entrancePositiveDir j
  let A := axialBoxLimits dir B.1.1 B.1.2 B.2.1 B.2.2
  let C := axialCoordinates dir c
  ⟨(A.1.1:ℝ)-C.1-1/2, (A.1.2:ℝ)-C.1+1/2, (A.2.1:ℝ)-C.2-1/2, (A.2.2:ℝ)-C.2+1/2⟩

theorem entranceProjectedAxis_cases (j : Fin 7) :
    entranceProjectedAxis j = axialDirection ∨ entranceProjectedAxis j = rotateSeed axialDirection := by
  unfold entranceProjectedAxis
  split <;> simp

private theorem entranceProjectedBox_template (c : Vertex) (R g : ℝ) (j : Fin 7) :
    let B := entranceIntegerLimits c R g j
    let axis := entranceProjectedAxis j
    boxTemplate axis (shiftedBox axis c (entranceProjectedBox c R g j)) =
      axialBoxTemplate (entrancePositiveDir j) B.1.1 B.1.2 B.2.1 B.2.2 1 0 := by
  fin_cases j <;>
    simp [entranceProjectedBox, entranceProjectedAxis, entrancePositiveDir, entranceCutDirection,
      axialDirection, rotateSeed, shiftedBox, seedLong, seedShort, Vertex.toPoint, Direction.step,
      boxTemplate, axialBoxTemplate, axialBoxLimits, axialCoordinates] <;>
    constructor <;> constructor <;> ring

/-- Enlarging a truncated ambient window to the entire axial rectangle
preserves each genuine short-end crossing. -/
theorem seedCrossings_axial_card_le_full (W : Finset Vertex) (d : Direction) (a b c e : ℤ) (ω : Config) :
    (seedCrossings W 0 1 0 (axialBoxTemplate d a b c e 1 0) ω).card ≤
      orientedWindowCount (latticeBox a b c e) (axialBoxGateTest d a b c e) ω := by
  classical
  let T := axialBoxTemplate d a b c e 1 0
  let W₀ := seedCut W 0 1 0 T
  let U := latticeBox a b c e
  have hs : W₀ ⊆ U := by
    intro x hx
    have hw : x ∈ seedCut (W ∪ U) 0 1 0 T := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    rwa [axialBoxTemplate_cut_of_contains _ _ _ _ _ _ (by norm_num) Finset.subset_union_right] at hw
  let S := seedCrossings W 0 1 0 T ω
  have hCross (x : S) : axialBoxGateTest d a b c e (x.val.trace ω) :=
    (axialBoxTemplate_gate d a b c e (by norm_num) _).mp (Finset.mem_filter.mp x.property).2
  have hEnds (x : S) := hCross x
  choose f l hF hL hIn hOut using hEnds
  have hFirst (x : S) : f x = x.val.dart := Option.some.inj ((hF x).symm.trans (terminal_head?_eq _ _))
  have hTail (x : S) : x.val.dart.tail ∉ U := by
    intro h
    have hb := (mem_latticeBox _ _ _ _ _).mp h
    have hport := hIn x
    rw [hFirst x] at hport
    cases d <;> simp [axialCoordinates, axialBoxLimits] at hport <;> omega
  have hHead (x : S) : (l x).head ∉ U := by
    intro h
    have hb := (mem_latticeBox _ _ _ _ _).mp h
    have hport := hOut x
    cases d <;> simp [axialCoordinates, axialBoxLimits] at hport <;> omega
  let lift (x : S) := liftCutStub hs x.val (hTail x)
  let F := (Finset.univ : Finset (CutStub U)).filter fun x ↦ axialBoxGateTest d a b c e (x.trace ω)
  have hMem (x : S) : lift x ∈ F := by
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change axialBoxGateTest d a b c e ((liftCutStub hs x.val (hTail x)).trace ω)
    rw [liftCutStub_trace_eq _ _ _ _ _ (hL x) (hHead x)]
    exact hCross x
  change S.card ≤ F.card
  rw [← Fintype.card_coe S, ← Fintype.card_coe F]
  exact Fintype.card_le_of_injective (fun x ↦ (⟨lift x, hMem x⟩ : F)) (fun x y h ↦
    Subtype.ext (stub_eq_of_dart_eq (congrArg (fun p : F ↦ p.val.dart) h)))

set_option maxHeartbeats 700000 in
/-- The shared projected-box mean directly bounds the exact physical leg
count, without requiring an ambient-window inclusion premise. -/
theorem entranceLeg_mean_ge_projected (q : ℝ) (hq : 0 < q ∧ q < 1) (W : Finset Vertex)
    (c : Vertex) (R g : ℝ) (j : Fin 7) :
    boxMean q hq W (entranceProjectedAxis j) (shiftedBox (entranceProjectedAxis j) c (entranceProjectedBox c R g j)) ≤
      ∫ ω, (orientedWindowCount (entranceLegCut c R g j) (entranceLegTest c R g j) ω : ℝ) ∂iidLaw q hq := by
  let A := entranceProjectedAxis j
  let P := shiftedBox A c (entranceProjectedBox c R g j)
  let B := entranceIntegerLimits c R g j
  let d := entrancePositiveDir j
  have hOrient (ω : Config) : orientedWindowCount (entranceLegCut c R g j) (entranceLegTest c R g j) ω =
      orientedWindowCount (entranceLegCut c R g j) (axialBoxGateTest d B.1.1 B.1.2 B.2.1 B.2.2) ω := by
    have hd : entranceCutDirection j = d ∨ entranceCutDirection j = d.opposite := by
      fin_cases j <;> simp [d, entrancePositiveDir, entranceCutDirection, Direction.opposite]
    change orientedWindowCount (latticeBox B.1.1 B.1.2 B.2.1 B.2.2)
      (axialBoxGateTest (entranceCutDirection j) B.1.1 B.1.2 B.2.1 B.2.2) ω = _
    rcases hd with h | h
    · rw [h]
      rfl
    · rw [h]
      exact axialBoxCount_opposite _ _ _ _ _ _
  unfold boxMean
  apply integral_mono
  · exact integrable_windowCount_comp
      (sites := boxCut W A P) (fun _ : CutStub (boxCut W A P) ↦ ()) (fun _ ↦ boxCut W A P) id
      (fun _ ↦ fun l ↦ SeedGateCrossing 0 1 0 (boxTemplate A P) l)
      (fun _ ↦ Finset.Subset.rfl) (iidLaw q hq) (Nat.cast : ℕ → ℝ) |>.congr
        (ae_of_all _ (fun ω ↦ by
          change (orientedWindowCount (boxCut W A P) (SeedGateCrossing 0 1 0 (boxTemplate A P)) ω : ℝ) =
            ((crossingStarts (boxCut W A P) (LeftGate A P) (RightGate A P) ω).card : ℝ)
          rw [projected_crossing_card W A P ω]
          unfold seedCrossings orientedWindowCount windowCount Adaptive.terminalCount
          rw [← boxCut_eq_seedCut]
          rfl))
  · exact integrable_windowCount_comp (sites := entranceLegCut c R g j)
      (fun _ : CutStub (entranceLegCut c R g j) ↦ ()) (fun _ ↦ entranceLegCut c R g j) id
      (fun _ ↦ entranceLegTest c R g j) (fun _ ↦ Finset.Subset.rfl) (iidLaw q hq) (Nat.cast : ℕ → ℝ)
  · intro ω
    change ((crossingStarts (boxCut W A P) (LeftGate A P) (RightGate A P) ω).card : ℝ) ≤
      (orientedWindowCount (entranceLegCut c R g j) (entranceLegTest c R g j) ω : ℝ)
    apply Nat.cast_le.mpr
    rw [hOrient, projected_crossing_card, entranceProjectedBox_template]
    exact seedCrossings_axial_card_le_full W d B.1.1 B.1.2 B.2.1 B.2.2 ω

/-- The projected half-edge gate lines lie in a fixed enlarged normalized
window, independently of the translated lattice center. -/
theorem entranceProjectedBox_bounds (c : Vertex) (R g : ℝ) (hR : 0 ≤ R)
    (hg : |g| ≤ 0.4) (j : Fin 7) : BoxBounds (entranceProjectedBox c R g j) (R+1/2) := by
  let B := entranceCutLimits g j
  let A := entranceIntegerLimits c R g j
  obtain ⟨h₁,h₂,h₃,h₄⟩ := entranceCutLimits_unit_bounds g hg j
  change -1 ≤ B.1.1 at h₁
  change B.1.2 ≤ 1 at h₂
  change -1 ≤ B.2.1 at h₃
  change B.2.2 ≤ 1 at h₄
  have hx₁ : (c.1 : ℝ)-R ≤ A.1.1 := by
    have h : (c.1 : ℝ)+R*B.1.1 ≤ A.1.1 := Int.le_ceil _
    linarith [mul_le_mul_of_nonneg_left h₁ hR]
  have hx₂ : (A.1.2 : ℝ) ≤ c.1+R := by
    have h : (A.1.2 : ℝ) ≤ (c.1 : ℝ)+R*B.1.2 := Int.floor_le _
    linarith [mul_le_mul_of_nonneg_left h₂ hR]
  have hy₁ : (c.2 : ℝ)-R ≤ A.2.1 := by
    have h : (c.2 : ℝ)+R*B.2.1 ≤ A.2.1 := Int.le_ceil _
    linarith [mul_le_mul_of_nonneg_left h₃ hR]
  have hy₂ : (A.2.2 : ℝ) ≤ c.2+R := by
    have h : (A.2.2 : ℝ) ≤ (c.2 : ℝ)+R*B.2.2 := Int.floor_le _
    linarith [mul_le_mul_of_nonneg_left h₄ hR]
  fin_cases j <;>
    simp [entranceProjectedBox, entrancePositiveDir, entranceCutDirection, BoxBounds,
      axialBoxLimits, axialCoordinates, A] at hx₁ hx₂ hy₁ hy₂ ⊢ <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem entranceProjectedBox_width_height (c : Vertex) (R g : ℝ) (hR : 20000 ≤ R)
    (hg : |g| ≤ 0.4) (j : Fin 7) :
    0.2*R ≤ boxWidth (entranceProjectedBox c R g j) ∧
    boxWidth (entranceProjectedBox c R g j) ≤ 1.256*R+1 ∧
    0.0003*R ≤ boxHeight (entranceProjectedBox c R g j) := by
  have h := entranceLeg_dimensions c R g hR hg j
  fin_cases j <;> simp [entranceProjectedBox, entrancePositiveDir, entranceCutDirection,
    axialBoxLimits, axialCoordinates, boxWidth, boxHeight] at h ⊢ <;>
    exact ⟨by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2.1]⟩

/-- The all-index axial crossing theorem supplies all seven exact rounded
legs uniformly over translations, test radii, and the nine gap positions. -/
theorem exists_entrance_leg_means (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧
      ∀ (c : Vertex) (v r : ℕ), 2^(v-1) ≤ r → r ≤ 8*2^v →
        K ≤ κ q hq v → ∀ g : ℝ, |g| ≤ 0.4 → ∀ j : Fin 7,
        let R : ℝ := (r:ℝ)+1/2
        a * κ q hq v ≤ ∫ ω, (orientedWindowCount (entranceLegCut c R g j) (entranceLegTest c R g j) ω : ℝ)
          ∂iidLaw q hq := by
  obtain ⟨a,K,R₀,ha,hK,_,hMean⟩ := AllScaleAxialSupply.exists_all_index_axial_means q hq
    (1/10000) 100 (by norm_num) (by norm_num)
  let fine := 723*(1+(smallPackingCap : ℝ))*scale 16+1
  refine ⟨a,max K fine,ha,hK.trans_le (le_max_left _ _),?_⟩
  intro c v r hrlo hrhi hKv g hg j
  have hv := fine_index_of_kappa q hq v 16 ((le_max_right _ _).trans hKv)
  let R : ℝ := (r : ℝ)+1/2
  have hV₁ : (1 : ℝ) ≤ scale v := scale_one_le v
  have hrlo' : (2 : ℝ)^(v-1) ≤ r := by exact_mod_cast hrlo
  have hrhi' : (r : ℝ) ≤ 8*scale v := by unfold scale; exact_mod_cast hrhi
  have hpow : scale v = 2*((2 : ℝ)^(v-1)) := by
    unfold scale
    rw [← pow_succ', show v - 1 + 1 = v by omega]
  have hLarge : 20000 ≤ R := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 15 ≤ v-1 by omega)
    norm_num at h
    dsimp [R]
    linarith
  have hRlow : scale v ≤ 2*R := by dsimp [R]; linarith
  have hRhigh : R ≤ 9*scale v := by dsimp [R]; linarith
  have hdim := entranceProjectedBox_width_height c R g hLarge hg j
  let T := entranceProjectedBox c R g j
  have hT : BoxBounds T (100*scale v) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := entranceProjectedBox_bounds c R g (by linarith) hg j
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hLo : (1/10000 : ℝ)*scale v ≤ boxWidth T := by linarith [hdim.1]
  have hh : (1/10000 : ℝ)*scale v ≤ boxHeight T := by linarith [hdim.2.2]
  exact (hMean v T ((le_max_left _ _).trans hKv) hT hLo hh _
    (entranceProjectedAxis_cases j) c).trans (entranceLeg_mean_ge_projected q hq _ c R g j)

end Lorentz.Geometry
