module

public import Lorentz.EntranceRouteWindow
public import Lorentz.ExposureGoodCellTail

@[expose] public section

namespace Lorentz.Exposure

open Lorentz.Geometry LocalCounts ArmCollisionSums Surgery unitInterval MeasureTheory

theorem entranceGapCoordinate_abs_le (g : Fin 9) : |entranceGapCoordinate g| ≤ 0.4 := by
  have h₀ : (0 : ℝ) ≤ g.val := Nat.cast_nonneg _
  have h₈ : (g.val : ℝ) ≤ 8 := by exact_mod_cast (Nat.le_of_lt_succ g.isLt)
  apply abs_le.mpr
  unfold entranceGapCoordinate
  constructor <;> linarith

/-- The common thin bands are precisely the seven rectangles used in the
existing entrance test, with its original nine gap coordinates. -/
theorem entranceBand_iff_routeLeg (g : Fin 9) (j : Fin 7) (p : Point) :
    Geometry.entranceBand (entranceGapCoordinate g) j.val p ↔
      entranceRouteLeg (entranceRouteVertex g j.castSucc) (entranceRouteVertex g j.succ) p := by
  have hg := abs_le.mp (entranceGapCoordinate_abs_le g)
  have hl : -(5:ℝ)/8 < entranceGapCoordinate g - 1/50 := by linarith
  have hr : entranceGapCoordinate g + 1/50 < (5:ℝ)/8 := by linarith
  fin_cases j <;>
    norm_num [Geometry.entranceBand, entranceRouteLeg, entranceRouteVertex, Fin.castSucc, Fin.succ,
      Set.mem_Icc, abs_le, min_def, max_def, and_assoc]
  all_goals
    (try split_ifs) <;> grind

private theorem entranceTopWindow_disjoint (g : Fin 9) (p : Point)
    (h₁ : entranceTopWindow g true p) (h₂ : entranceTopWindow g false p) : False := by
  have ha := abs_le.mp h₁.2
  have hb := abs_le.mp h₂.2
  simp at ha hb
  linarith only [ha.2, hb.1]

private theorem crossesEntranceRoute_reverse {c : Vertex} {r : ℕ} {g : Fin 9} {ω : Config}
    {a : CutStub (square c r)} (h : crossesEntranceRoute c r g ω a) :
    crossesEntranceRoute c r g ω (otherEnd a ω) := by
  unfold crossesEntranceRoute at h ⊢
  dsimp only at h ⊢
  rw [otherEnd_otherEnd, trace_otherEnd, tracePoints_reverse]
  exact ⟨h.1.elim (fun h ↦ Or.inr h.symm) (fun h ↦ Or.inl h.symm), h.2⟩

/-- Lift the directed producer to the square and then count the resulting
physical route once in the existing canonical unoriented entrance catalog. -/
theorem entranceTubeCount_le_entranceRoutePaths (c : Vertex) (r : ℕ) (g : Fin 9) (ω : Config) :
    entranceTubeCount c ((r:ℝ)+1/2) (entranceGapCoordinate g) ω ≤ (entranceRoutePaths c r g ω).card := by
  classical
  let R : ℝ := (r:ℝ)+1/2
  let G := entranceGapCoordinate g
  let U := entranceUnionCut (entranceLegCut c R G)
  let S := (Finset.univ : Finset (CutStub U)).filter fun a ↦ entranceTubeTraceTest c R G (a.trace ω)
  have ha (a : S) := entranceTube_lift_to_square c r G (entranceGapCoordinate_abs_le g) ω a.val
    (Finset.mem_filter.mp a.property).2
  choose b hbD hbTrace hbLeft hbRight hbX₁ hbX₂ hbTube using ha
  have hWinL (a : S) : entranceTopWindow g true (entranceNormalize c r ((b a).dart.point (1/2))) :=
    ⟨hbLeft a, by
      simpa only [entranceTopWindow, entranceNormalize, entranceNormalizer, ContinuousMap.coe_mk, G, ↓reduceIte,
        show (0.02 : ℝ) = 1/50 by norm_num, show (0.0002 : ℝ) = 1/5000 by norm_num, sub_eq_add_neg]
        using hbX₁ a⟩
  have hWinR (a : S) : entranceTopWindow g false
      (entranceNormalize c r ((otherEnd (b a) ω).dart.point (1/2))) := ⟨hbRight a, by
    simpa only [entranceTopWindow, entranceNormalize, entranceNormalizer, ContinuousMap.coe_mk, G, Bool.false_eq_true, ↓reduceIte,
      show (0.02 : ℝ) = 1/50 by norm_num, show (0.0002 : ℝ) = 1/5000 by norm_num]
      using hbX₂ a⟩
  have hRoute (a : S) : crossesEntranceRoute c r g ω (b a) := by
    refine ⟨Or.inl ⟨hWinL a,hWinR a⟩, ?_⟩
    intro p hp
    obtain ⟨_,d,hd,t,ht,rfl⟩ := hp
    obtain ⟨j,hj⟩ := hbTube a d hd ⟨t,ht⟩
    exact ⟨j, (entranceBand_iff_routeLeg g j _).mp hj⟩
  let rank := Fintype.equivFin (CutStub (square c r))
  let orient (a : S) := if rank (b a) < rank (otherEnd (b a) ω) then b a else otherEnd (b a) ω
  have hOut (a : S) : orient a ∈ entranceRoutePaths c r g ω := by
    apply Finset.mem_filter.mpr
    by_cases hd : rank (b a) < rank (otherEnd (b a) ω)
    · rw [show orient a = b a from ite_eq_left hd]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, hRoute a⟩
    · rw [show orient a = otherEnd (b a) ω from ite_eq_right hd]
      have hne : rank (b a) ≠ rank (otherEnd (b a) ω) :=
        fun h ↦ otherEnd_ne (b a) ω (rank.injective h).symm
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [otherEnd_otherEnd] using lt_of_le_of_ne (le_of_not_gt hd) hne.symm⟩,
        crossesEntranceRoute_reverse (hRoute a)⟩
  have hCross (a a' : S) : b a ≠ otherEnd (b a') ω := by
    intro h
    exact entranceTopWindow_disjoint g _ (h ▸ hWinL a) (hWinR a')
  have hInj : Function.Injective orient := by
    intro a a' he
    have hb : b a = b a' := by
      unfold orient at he
      split at he <;> split at he
      · exact he
      · exact (hCross a a' he).elim
      · exact (hCross a' a he.symm).elim
      · exact (congrArg (fun s ↦ otherEnd s ω) he) |> fun h ↦ by simpa only [otherEnd_otherEnd] using h
    exact Subtype.ext (stub_eq_of_dart_eq ((hbD a).symm.trans ((congrArg CutStub.dart hb).trans (hbD a'))))
  change S.card ≤ _
  rw [← Fintype.card_coe S, ← Fintype.card_coe (entranceRoutePaths c r g ω)]
  exact Fintype.card_le_of_injective (fun a ↦ (⟨orient a, hOut a⟩ : entranceRoutePaths c r g ω))
    (fun a b h ↦ hInj (congrArg Subtype.val h))

end Lorentz.Exposure
