module

public import Lorentz.LowerUTranslation
public import Lorentz.SeedShortening
public import Lorentz.SeedRotation
public import Lorentz.UReturnMeshLaw

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory Lorentz.LocalCounts

private theorem rotatedWindow_latticeBox (a b c d : ℤ) :
    rotatedWindow (latticeBox a b c d) = latticeBox (-d) (-c) a b := by
  ext v
  unfold rotatedWindow
  rw [Finset.mem_map_equiv]
  change (v.2,-v.1) ∈ latticeBox a b c d ↔ v ∈ latticeBox (-d) (-c) a b
  simp only [mem_latticeBox]
  omega

private theorem axialBoxTemplate_rotate (dir : Direction) (a b c d : ℤ) (mesh ε : ℝ) :
    rotateSeed (axialBoxTemplate dir a b c d mesh ε) =
      axialBoxTemplate dir.quarterTurn (-d) (-c) a b mesh ε := by
  cases dir <;> simp [rotateSeed,axialBoxTemplate,axialBoxLimits,Direction.quarterTurn,Direction.step]

/-- Quarter-turns preserve actual gate-oriented rectangle means. -/
theorem mean_orientedBoxCount_rotate (q : ℝ) (hq : 0 < q ∧ q < 1)
    (dir : Direction) (a b c d : ℤ) :
    (∫ ω, (orientedWindowCount (latticeBox (-d) (-c) a b)
      (axialBoxGateTest dir.quarterTurn (-d) (-c) a b) ω : ℝ) ∂iidLaw q hq) =
      ∫ ω, (orientedWindowCount (latticeBox a b c d) (axialBoxGateTest dir a b c d) ω : ℝ) ∂iidLaw q hq := by
  have h := mean_seedCrossings_rotate (latticeBox a b c d) 0 1 0 (axialBoxTemplate dir a b c d 1 0) q hq
  have h0 : rotatePoint (0 : Point) = 0 := by simp [rotatePoint]
  rw [rotatedWindow_latticeBox,h0,axialBoxTemplate_rotate] at h
  have hM : (0 : ℝ) < 1 := by norm_num
  have hLeft (ω : Config) :
      (seedCrossings (latticeBox (-d) (-c) a b) 0 1 0
        (axialBoxTemplate dir.quarterTurn (-d) (-c) a b 1 0) ω).card =
      orientedWindowCount (latticeBox (-d) (-c) a b)
        (axialBoxGateTest dir.quarterTurn (-d) (-c) a b) ω :=
    axialBoxTemplate_card dir.quarterTurn (-d) (-c) a b hM ω
  have hRight (ω : Config) :
      (seedCrossings (latticeBox a b c d) 0 1 0
        (axialBoxTemplate dir a b c d 1 0) ω).card =
      orientedWindowCount (latticeBox a b c d) (axialBoxGateTest dir a b c d) ω :=
    axialBoxTemplate_card dir a b c d hM ω
  simp only [hLeft,hRight] at h
  exact h

/-- A north crossing of a long axial rectangle yields at least as many
crossings of the same transverse section between any two interior gates. -/
theorem mean_northBoxCount_le_shorten (q : ℝ) (hq : 0 < q ∧ q < 1)
    (a b c d c' d' : ℤ) (hlo : c ≤ c') (hhi : d' ≤ d) (hsep : c' < d') :
    (∫ ω, (orientedWindowCount (latticeBox a b c d)
      (axialBoxGateTest .north a b c d) ω : ℝ) ∂iidLaw q hq) ≤
      ∫ ω, (orientedWindowCount (latticeBox a b c' d')
        (axialBoxGateTest .north a b c' d') ω : ℝ) ∂iidLaw q hq := by
  let W := latticeBox a b c d
  let A := axialBoxTemplate .north a b c d 1 0
  let L : ℝ := (c' : ℝ)-1/2
  let R : ℝ := (d' : ℝ)+1/2
  have hL : A.2.1.1 ≤ L := by
    have h : (c : ℝ) ≤ c' := by exact_mod_cast hlo
    simp [A,L,axialBoxTemplate,axialBoxLimits,h]
  have hR : R ≤ A.2.1.2 := by
    have h : (d' : ℝ) ≤ d := by exact_mod_cast hhi
    simp [A,R,axialBoxTemplate,axialBoxLimits,h]
  have hGap : L + 2*(0:ℝ) + 1 < R - 2*(0:ℝ) := by
    have h : (c' : ℝ) < d' := by exact_mod_cast hsep
    dsimp [L,R]
    linarith
  have hA : A.1.1^2+A.1.2^2 = 1 := by norm_num [A,axialBoxTemplate,Direction.step]
  have ha : seedWithLongLimits A L R = axialBoxTemplate .north a b c' d' 1 0 := by
    simp [A,L,R,seedWithLongLimits,axialBoxTemplate,axialBoxLimits]
  have hSub : latticeBox a b c' d' ⊆ W := by
    intro v hv
    have h := (mem_latticeBox _ _ _ _ _).1 hv
    exact (mem_latticeBox _ _ _ _ _).mpr ⟨h.1,h.2.1,hlo.trans h.2.2.1,h.2.2.2.trans hhi⟩
  have h := mean_seedCrossings_le_shorten W 0 1 0 A L R q hq hA (by norm_num) hL hR hGap
  rw [ha] at h
  simpa only [W,A,axialBoxTemplate_card _ _ _ _ _ (by norm_num : (0:ℝ)<1),
    axialBoxTemplate_card_of_contains _ _ _ _ _ _ (by norm_num : (0:ℝ)<1) _ hSub] using h

/-- A south crossing has the same monotonicity under shortening its
longitudinal window. -/
theorem mean_southBoxCount_le_shorten (q : ℝ) (hq : 0 < q ∧ q < 1)
    (a b c d c' d' : ℤ) (hlo : c ≤ c') (hhi : d' ≤ d) (hsep : c' < d') :
    (∫ ω, (orientedWindowCount (latticeBox a b c d)
      (axialBoxGateTest .south a b c d) ω : ℝ) ∂iidLaw q hq) ≤
      ∫ ω, (orientedWindowCount (latticeBox a b c' d')
        (axialBoxGateTest .south a b c' d') ω : ℝ) ∂iidLaw q hq := by
  have h₁ := mean_orientedBoxCount_rotate q hq .south a b c d
  have h₂ := mean_orientedBoxCount_rotate q hq .east (-d) (-c) a b
  have h₁' := mean_orientedBoxCount_rotate q hq .south a b c' d'
  have h₂' := mean_orientedBoxCount_rotate q hq .east (-d') (-c') a b
  have h := mean_northBoxCount_le_shorten q hq (-b) (-a) (-d) (-c) (-d') (-c')
    (by omega) (by omega) (by omega)
  simp only [Direction.quarterTurn] at h₁ h₁' h₂ h₂'
  exact (h₂.trans h₁).symm.le.trans (h.trans (h₂'.trans h₁').le)

/-- A single horizontal crossbar mean also supplies both vertical leg
means. The rotations align the transverse widths exactly and clipping
shortens only the longitudinal windows. -/
theorem lowerU_leg_means_ge_crossbar (q : ℝ) (hq : 0 < q ∧ q < 1)
    (m : ℤ) (hm : 0 < m) :
    ((∫ ω, (orientedWindowCount (lowerUCenter 0 0 m) (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq) ≤
      ∫ ω, (orientedWindowCount (lowerULeft 0 0 m) (lowerULeftTest 0 0 m) ω : ℝ) ∂iidLaw q hq) ∧
    ((∫ ω, (orientedWindowCount (lowerUCenter 0 0 m) (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq) ≤
      ∫ ω, (orientedWindowCount (lowerURight 0 0 m) (lowerURightTest 0 0 m) ω : ℝ) ∂iidLaw q hq) := by
  simp_rw [lowerULeft_count_eq_axialGate,lowerUCenter_count_eq_axialGate,lowerURight_count_eq_axialGate]
  simp only [lowerULeft,lowerUCenter,lowerURight,zero_add,zero_sub]
  have hLeft := mean_orientedBoxCount_rotate q hq .east (-(90*m)) (90*m) (87*m) (89*m)
  have hLshort := mean_northBoxCount_le_shorten q hq (-(89*m)) (-(87*m))
    (-(90*m)) (90*m) 1 (90*m) (by omega) le_rfl (by omega)
  simp only [Direction.quarterTurn] at hLeft
  refine ⟨hLeft.symm.le.trans hLshort,?_⟩
  have hMove := mean_orientedBoxCount_translate q hq .east (-m,0) (-(90*m)) (90*m) (87*m) (89*m)
  have hRot₁ := mean_orientedBoxCount_rotate q hq .east (-(90*m)+ -m) (90*m+ -m) (87*m) (89*m)
  have hRot₂ := mean_orientedBoxCount_rotate q hq .north (-(89*m)) (-(87*m)) (-(90*m)+ -m) (90*m+ -m)
  have hRot₃ := mean_orientedBoxCount_rotate q hq .west (-(90*m+ -m)) (-(-(90*m)+ -m)) (-(89*m)) (-(87*m))
  have hRshort := mean_southBoxCount_le_shorten q hq (87*m) (89*m)
    (-(90*m+ -m)) (-(-(90*m)+ -m)) 1 (91*m) (by omega) (by omega) (by omega)
  simp only [add_zero] at hMove
  simp only [Direction.quarterTurn,neg_neg] at hRot₁ hRot₂ hRot₃
  exact hMove.symm.le.trans
    (hRot₁.symm.le.trans (hRot₂.symm.le.trans (hRot₃.symm.le.trans hRshort)))

/-- For backward supporting returns, 02k needs to realize only the
centered horizontal crossbar at each large regular scale. -/
theorem axialURectangleMeansAbove_of_crossbar_means (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c threshold : ℝ)
    (hMean : ∀ u : ℕ, 17 ≤ u → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
      let m : ℕ := 2^(u-15)
      c * κ q hq u ≤ ∫ ω, (orientedWindowCount (lowerUCenter 0 0 m)
        (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq) :
    AxialURectangleMeansAbove q hq c threshold := by
  apply axialURectangleMeansAbove_of_centred_means q hq c threshold
  intro u hu hreg hlarge
  let m : ℕ := 2^(u-15)
  have hm : (0 : ℤ) < m := by dsimp [m]; positivity
  obtain ⟨hl,hr⟩ := lowerU_leg_means_ge_crossbar q hq m hm
  have hC := hMean u hu hreg hlarge
  exact ⟨hC.trans hl,hC,hC.trans hr⟩

/-- The derivative return-tail input for nomination meshes likewise needs
only the centered crossbar mean at the corresponding physical width. -/
theorem lowerU_mesh_return_bound_of_crossbar (q : ℝ) (hq : 0 < q ∧ q < 1)
    (B : ℝ) (hB : 0 ≤ B) (hb : Lorentz.ArmCollisionSums.BackwardPackingBound q hq B)
    {w k : ℕ} (hwk : w ≤ k) (near : Vertex) (inside : Finset Vertex) (c : ℝ)
    (hc : 0 < c) (hK : 3072 ≤ κ q hq k) (hcK : 65536 ≤ c*κ q hq k)
    (hSub : let m : ℕ := 4 * 2^w
      lowerUCut (supportingTangentIndex near.1 (16*m) * (16*m : ℕ))
        (lowerSupportRow near.2 (16*m)) m ⊆ inside)
    (hLine : ∀ z ∈ inside, lowerSupportRow near.2 (16*(4*2^w)) < z.2)
    (hMean : let m : ℕ := 4 * 2^w
      c * κ q hq k ≤ ∫ ω, (orientedWindowCount (lowerUCenter 0 0 m)
        (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq) :
    let m : ℕ := 4 * 2^w
    let D : ℝ := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * B * (2 : ℝ)^(k-w)
    let ζ := c^3 / (512 * (finiteEnergy q).toReal^2 * (4*D+16)^2)
    (iidLaw q hq).real {ω | ((lowerReturnStarts inside near (16*m) ω).card : ℝ) ≤
      ζ * κ q hq k / 2} ≤ Real.exp (-(ζ*κ q hq k)/1536) := by
  apply lowerU_mesh_return_bound q hq B hB hb hwk near inside c hc hK hcK hSub hLine
  intro m x y
  obtain ⟨hl,hr⟩ := lowerU_leg_means_ge_crossbar q hq m (by dsimp [m]; positivity)
  obtain ⟨hL,hC,hR⟩ := lowerUMeans_translate q hq x y m
  rw [hL,hC,hR]
  exact ⟨hMean.trans hl,hMean,hMean.trans hr⟩

end Lorentz.Geometry
