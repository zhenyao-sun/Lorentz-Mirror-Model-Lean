module

public import Lorentz.ScaleParameterEnergy
public import Lorentz.AllScaleAxialSupply.Means

@[expose] public section

namespace Lorentz.Transport

open MeasureTheory Geometry RectangleElongation LocalCounts ExactTubeParameters
  Network.PhysicalEnergy ScaleParameterBudget

noncomputable def finalCrossingBox (r : ℕ) : ProjectedBox :=
  ⟨-(r : ℝ)-1/2, (r : ℝ)+1/2, -(r : ℝ)-1/2, (r : ℝ)+1/2⟩

theorem finalCrossingBox_cut (r : ℕ) {W : Finset Vertex} (hW : square 0 r ⊆ W) :
    boxCut W axialDirection (finalCrossingBox r) = square 0 r := by
  ext x
  have he (u : ℤ) : (-(r : ℝ) - 1/2 < (u : ℝ) ∧ (u : ℝ) < (r : ℝ)+1/2) ↔
      -(r : ℤ) ≤ u ∧ u ≤ (r : ℤ) := by
    constructor
    · intro hu
      constructor <;> by_contra! h
      · have hh : (u : ℝ) ≤ -(r : ℝ) - 1 := by
          exact_mod_cast (show u ≤ -(r : ℤ) - 1 by omega)
        linarith only [hh, hu.1]
      · have hh : (r : ℝ) + 1 ≤ (u : ℝ) := by
          exact_mod_cast (show (r : ℤ)+1 ≤ u by omega)
        linarith only [hh, hu.2]
    · intro hu
      have hl : -(r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      have hh : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast hu.2
      exact ⟨by linarith,by linarith⟩
  have hpoint : (-(r : ℝ) - 1/2 < (x.1 : ℝ) ∧ (x.1 : ℝ) < (r : ℝ)+1/2 ∧
      -(r : ℝ) - 1/2 < (x.2 : ℝ) ∧ (x.2 : ℝ) < (r : ℝ)+1/2) ↔ x ∈ square 0 r := by
    rw [mem_square]
    have := he x.1
    have := he x.2
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]
    tauto
  have hl : seedLong axialDirection x.toPoint = (x.1 : ℝ) := by
    simp [seedLong, axialDirection, Vertex.toPoint]
  have hs : seedShort axialDirection x.toPoint = (x.2 : ℝ) := by
    simp [seedShort, axialDirection, Vertex.toPoint]
  rw [mem_boxCut, hl, hs]
  change (_ ∧ (-(r : ℝ) - 1/2 < (x.1 : ℝ) ∧ (x.1 : ℝ) < (r : ℝ)+1/2 ∧
      -(r : ℝ) - 1/2 < (x.2 : ℝ) ∧ (x.2 : ℝ) < (r : ℝ)+1/2)) ↔ _
  rw [hpoint]
  exact ⟨And.right, fun h ↦ ⟨hW h,h⟩⟩

private theorem finalGate_leftDir (r : ℕ) (a : CutStub (square 0 r))
    (hwest : a.dart.tail ∈ LeftGate axialDirection (finalCrossingBox r)) : a.dart.direction = .east := by
  have hwest' : (a.dart.tail.1 : ℝ) ≤ -(r : ℝ)-1/2 := by
    simpa [LeftGate, axialDirection, seedLong, Vertex.toPoint, finalCrossingBox] using hwest
  have heast : -(r : ℤ) ≤ a.dart.head.1 := by
    have h := (mem_square _ _ _).mp a.head_inside
    simpa using h.1
  have hh : -(r : ℝ) ≤ (a.dart.head.1 : ℝ) := by exact_mod_cast heast
  rcases a with ⟨⟨⟨x,y⟩,d⟩, _, _⟩
  cases d <;> simp_all [Dart.head, Direction.step] <;> push_cast at * <;> linarith

private theorem finalGate_rightDir (r : ℕ) (a : CutStub (square 0 r))
    (heast : a.dart.tail ∈ RightGate axialDirection (finalCrossingBox r)) : a.dart.direction = .west := by
  have heast' : (r : ℝ)+1/2 ≤ (a.dart.tail.1 : ℝ) := by
    simpa [RightGate, axialDirection, seedLong, Vertex.toPoint, finalCrossingBox] using heast
  have hwest : a.dart.head.1 ≤ (r : ℤ) := by
    have h := (mem_square _ _ _).mp a.head_inside
    simpa using h.2.1
  have hh : (a.dart.head.1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hwest
  rcases a with ⟨⟨⟨x,y⟩,d⟩, _, _⟩
  cases d <;> simp_all [Dart.head, Direction.step] <;> push_cast at * <;> linarith

theorem finalCrossingStarts_subset_opposite (r : ℕ) (ω : Config) :
    crossingStarts (square 0 r) (LeftGate axialDirection (finalCrossingBox r))
      (RightGate axialDirection (finalCrossingBox r)) ω ⊆ oppositeStarts (square 0 r) ω := by
  classical
  intro a ha
  obtain ⟨hL,hR⟩ := (Finset.mem_filter.mp ha).2
  have he := finalGate_leftDir r a hL
  have hw := finalGate_rightDir r (otherEnd a ω) hR
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he, hw]; rfl⟩

theorem oppositeStarts_integrable_local (cut : Finset Vertex) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ ((oppositeStarts cut ω).card : ℝ)) μ := by
  classical
  let P (t : List Dart) : Prop :=
    ∃ a b : Dart, t.head? = some a ∧ t.getLast? = some b ∧ a.direction.opposite = b.direction.opposite
  have hfun (ω : Config) :
      oppositeStarts cut ω = Finset.univ.filter (fun a : CutStub cut ↦ P (a.trace ω)) := by
    unfold oppositeStarts
    apply Finset.filter_congr
    intro a _
    unfold P
    rw [Lorentz.Surgery.terminal_head?_eq, AxialSeed.terminal_last]
    simp only [Option.some.injEq]
    change a.dart.direction.opposite = (((successor ω)^[a.exitIndex ω] a.dart).direction.opposite) ↔ _
    exact ⟨fun h ↦ ⟨_,_,rfl,rfl,h⟩, fun ⟨_,_,h₁,h₂,h⟩ ↦
      (congrArg (fun t : Dart ↦ t.direction.opposite) h₁).trans
        (h.trans (congrArg (fun t : Dart ↦ t.direction.opposite) h₂).symm)⟩
  refine (integrable_windowCount_comp (sites := cut) (fun _ : CutStub cut ↦ ()) (fun _ ↦ cut) id
      (fun _ ↦ P) (fun _ ↦ Finset.Subset.rfl) μ Nat.cast).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [hfun, Adaptive.terminalCount, id_eq]

/-- The actual opposite-stub count at the final transport square has a
uniform positive packing-order mean. -/
theorem exists_finalCrossings_mean (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ v : ℕ, 1 ≤ v → K ≤ κ q hq v →
      c * κ q hq v ≤
        ∫ ω, ((oppositeStarts (square 0 (2^(v-1))) ω).card : ℝ) ∂iidLaw q hq := by
  obtain ⟨c,K,R,hc,hK,hR,hmean⟩ :=
    AllScaleAxialSupply.exists_all_index_axial_means q hq 1 2 (by norm_num) (by norm_num)
  refine ⟨c,K,hc,hK,?_⟩
  intro v hv hvK
  let r : ℕ := 2^(v-1)
  let T := finalCrossingBox r
  have hr : 2*r = 2^v := by
    rw [mul_comm 2 r, ← pow_succ, Nat.sub_add_cancel hv]
  have hscale : (2 : ℝ)*r = scale v := by
    unfold scale
    exact_mod_cast hr
  have hside : scale v ≤ boxWidth T := by
    unfold boxWidth T finalCrossingBox
    linarith only [hscale]
  have hheight : scale v ≤ boxHeight T := hside
  have hbounds : BoxBounds T (2*scale v) := by
    have hp : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.one_le_two_pow (n := v-1))
    unfold BoxBounds T finalCrossingBox
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hsub : square 0 r ⊆ square 0 (R*2^v) :=
    square_mono 0 ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)).trans
      (Nat.le_mul_of_pos_left _ hR))
  have he := hmean v T hvK hbounds (by simpa using hside) (by simpa using hheight)
    axialDirection (Or.inl rfl) 0
  rw [shiftedBox_zero, boxMean, finalCrossingBox_cut r hsub] at he
  refine he.trans (integral_mono ?_ (oppositeStarts_integrable_local _ _) (fun ω ↦ ?_))
  · have hint := integrable_seedCrossings (square 0 r) (0,0) 1 0
      (boxTemplate axialDirection T) (iidLaw q hq)
    have hcut : boxCut (square 0 r) axialDirection T = square 0 r :=
      finalCrossingBox_cut r (Finset.Subset.rfl)
    have hint' : Integrable (fun ω ↦ ((crossingStarts (boxCut (square 0 r) axialDirection T)
      (LeftGate axialDirection T) (RightGate axialDirection T) ω).card : ℝ)) (iidLaw q hq) := by
      simpa only [projected_crossing_card] using hint
    rwa [hcut] at hint' 
  · change ((crossingStarts (square 0 r) (LeftGate axialDirection (finalCrossingBox r))
        (RightGate axialDirection (finalCrossingBox r)) ω).card : ℝ) ≤
      ((oppositeStarts (square 0 r) ω).card : ℝ)
    exact_mod_cast Finset.card_le_card (finalCrossingStarts_subset_opposite r ω)

open Filter

/-- The final endpoint follows from the exact axial crossing supply.
The remaining start-endpoint input is the physical initial-time wire
estimate over the chosen dyadic diameter bins. -/
theorem chosenEnergy_endpoints_of_initialWireTail
    (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop)
    (input : ∀ j, EnergyInput q hq n j) (hanchor : ∀ j, (input j).anchor = 0)
    {C exponent decay : ℝ} (hC : 0 ≤ C) (hdecay : 0 < decay)
    (hwire : ∀ᶠ j in atTop, ∀ l : ℕ, (∫ a, a.longCount (input j).exterior
      (diameterScale (shortDiameter q hq n j) l) ∂(input j).law (startTime q hq n j)) ≤
      (C * moderate q hq n j) * (1 + (energyGeometry q hq n (input j).anchor j).side /
        diameterScale (shortDiameter q hq n j) l)^2 *
      (((2 : ℝ)^l)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^l)))) :
    ∃ c U : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
      0 < (input j).expectedEnergy (startTime q hq n j) ∧
      (input j).expectedEnergy (startTime q hq n j) ≤ U * moderate q hq n j ∧
      c * packing q hq n j ≤ (input j).expectedEnergy (endTime q hq n j) := by
  obtain ⟨c,K,hc,_,hmean⟩ := exists_finalCrossings_mean q hq
  have hK := packing_tendsto q hq n h
  have hcross : ∀ᶠ j in atTop, c * packing q hq n j ≤ ∫ ω, ((oppositeStarts
      (square (input j).anchor (energyRadius n j)) ω).card : ℝ) ∂iidLaw q hq := by
    filter_upwards [(height_tendsto q hq n hK).eventually_ge_atTop 1, hK.eventually_ge_atTop K]
      with j hj hk
    rw [hanchor]
    exact hmean (n j) hj hk
  let U := 73 + (17 / 2) * 57600 + 72 * C *
    ∑' l : ℕ, (((2 : ℝ)^l)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^l)))
  refine ⟨c/8,U,by positivity,?_⟩
  filter_upwards [chosenEnergy_endpoints_eventually h input hc hC hdecay hcross hwire] with j hj
  exact ⟨hj.2.1, hj.2.2.2.1, hj.2.2.2.2⟩

end Lorentz.Transport
