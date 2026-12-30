module

public import Lorentz.RootedClippedLoss
public import Lorentz.ExposureGoodCell

@[expose] public section

namespace Lorentz.Geometry

open Exposure MeasureTheory Surgery
open scoped Classical

/-- All seven exact shared entrance legs lie in the rooted tube in the
same physical half-cut coordinates. Only the longitudinal margin is
enlarged, by 1/5000. -/
theorem entranceRouteTube_subset_rootedUTube {g : Fin 9} {p : Point}
    (h : entranceRouteTube g p) : rootedUTube (entranceGapCoordinate g) p.1 p.2 := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨hg₁,hg₂⟩ := abs_le.mp (gap_abs_le g)
  have hl : -((5 : ℝ)/8) < entranceGapCoordinate g-1/50 := by linarith
  have hr : entranceGapCoordinate g+1/50 < (5 : ℝ)/8 := by linarith
  fin_cases j
  · norm_num [entranceRouteLeg,entranceRouteVertex,Fin.castSucc,Fin.succ,Set.mem_Icc] at hj
    exact Or.inl ⟨abs_le.mpr ⟨by linarith [hj.1.1],by linarith [hj.1.2]⟩,
      by linarith [hj.2.1],by linarith [hj.2.2]⟩
  · norm_num [entranceRouteLeg,entranceRouteVertex,Fin.castSucc,Fin.succ,Set.mem_Icc,
      min_eq_right hl.le,max_eq_left hl.le,hl.ne',hl.ne] at hj
    exact Or.inr (Or.inl ⟨abs_le.mpr ⟨by linarith [hj.2.1],by linarith [hj.2.2]⟩,
      by linarith [hj.1.1],by linarith [hj.1.2]⟩)
  · norm_num [entranceRouteLeg,entranceRouteVertex,Fin.castSucc,Fin.succ,Set.mem_Icc] at hj
    exact Or.inr (Or.inr (Or.inl ⟨abs_le.mpr ⟨by linarith [hj.1.1],by linarith [hj.1.2]⟩,
      abs_le.mpr ⟨by linarith [hj.2.1],by linarith [hj.2.2]⟩⟩))
  · norm_num [entranceRouteLeg,entranceRouteVertex,Fin.castSucc,Fin.succ,Set.mem_Icc] at hj
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨abs_le.mpr ⟨by linarith [hj.2.1],by linarith [hj.2.2]⟩,
      abs_le.mpr ⟨by linarith [hj.1.1],by linarith [hj.1.2]⟩⟩)))
  · norm_num [entranceRouteLeg,entranceRouteVertex,Fin.castSucc,Fin.succ,Set.mem_Icc] at hj
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
      abs_le.mpr ⟨by linarith [hj.1.1],by linarith [hj.1.2]⟩,
      abs_le.mpr ⟨by linarith [hj.2.1],by linarith [hj.2.2]⟩⟩))))
  · norm_num [entranceRouteLeg,entranceRouteVertex,Fin.castSucc,Fin.succ,Set.mem_Icc,
      min_eq_right hr.le,max_eq_left hr.le,hr.ne',hr.ne] at hj
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
      abs_le.mpr ⟨by linarith [hj.2.1],by linarith [hj.2.2]⟩,
      by linarith [hj.1.1],by linarith [hj.1.2]⟩)))))
  · norm_num [entranceRouteLeg,entranceRouteVertex,Fin.castSucc,Fin.succ,Set.mem_Icc] at hj
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨
      abs_le.mpr ⟨by linarith [hj.1.1],by linarith [hj.1.2]⟩,
      by linarith [hj.2.1],by linarith [hj.2.2]⟩)))))

private theorem entranceTopWindow_to_rootedClipped (r : ℕ) (g : Fin 9) (left : Bool) (d : Dart)
    (h : entranceTopWindow g left (entranceNormalize 0 r (d.point (1/2)))) :
    rootedClippedTopWindow r g left d := by
  simpa [rootedClippedTopWindow,rootedClipNormalize,entranceTopWindow,entranceNormalize] using h

/-- Exact same-cut catalog comparison, retaining the shared canonical
orientation and testing all clipped points in the original field. -/
theorem entranceRoutePaths_subset_rootedClippedPaths (r : ℕ) (ω : Config) (g : Fin 9) :
    entranceRoutePaths 0 r g ω ⊆ rootedClippedPaths r ω g := by
  intro a ha
  obtain ⟨hCanonical,hA⟩ := Finset.mem_filter.mp ha
  obtain ⟨hWindows,hTube⟩ := hA
  have ht : ∀ p ∈ LocalCounts.tracePoints (PackingExits.cutSquare 0 r) (a.trace ω),
      rootedUTube (entranceGapCoordinate g) (rootedClipNormalize r p).1 (rootedClipNormalize r p).2 := by
    intro p hp
    simpa [rootedClipNormalize,entranceNormalize] using entranceRouteTube_subset_rootedUTube (hTube p hp)
  refine Finset.mem_filter.mpr ⟨hCanonical,?_⟩
  rcases hWindows with ⟨hl,hr⟩ | ⟨hr,hl⟩
  · exact Or.inl ⟨entranceTopWindow_to_rootedClipped r g true a.dart hl,
      entranceTopWindow_to_rootedClipped r g false _ hr,ht⟩
  · refine Or.inr ⟨entranceTopWindow_to_rootedClipped r g true _ hl,?_,?_⟩
    · simpa only [reverseStub_involution] using entranceTopWindow_to_rootedClipped r g false _ hr
    · intro p hp
      rw [reverseStub_trace,LocalCounts.tracePoints_reverse] at hp
      exact ht p hp

/-- A lower mean for the shared catalog is a lower mean at the exact
rooted cut. The inclusion is pointwise in the entire pairing field. -/
theorem mean_entranceRoutePaths_le_rootedClippedPaths (r : ℕ) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (g : Fin 9) :
    (∫ ω, ((entranceRoutePaths 0 r g ω).card : ℝ) ∂iidLaw q hq) ≤
      ∫ ω, ((rootedClippedPaths r ω g).card : ℝ) ∂iidLaw q hq := by
  -- Integrability follows because each statistic reads a finite filling.
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => Nat.cast_nonneg _) ?_ (ae_of_all _ ?_)
  · rw [show (fun ω => ((rootedClippedPaths r ω g).card : ℝ)) =
      (fun ω => (LocalCounts.windowCount (fun _ : CutStub (square 0 r) => ())
        (fun _ => square 0 r) id (fun _ => rootedClippedTraceTest r g) ω : ℝ)) from
      funext fun ω => congrArg Nat.cast (rootedClippedPaths_card_eq_windowCount r ω g)]
    exact LocalCounts.integrable_windowCount_comp (sites := square 0 r)
      (fun _ : CutStub (square 0 r) => ()) (fun _ => square 0 r) id (fun _ => rootedClippedTraceTest r g)
      (fun _ _ hx => hx) (iidLaw q hq) Nat.cast
  · intro ω
    exact_mod_cast Finset.card_le_card (entranceRoutePaths_subset_rootedClippedPaths r ω g)

theorem rootedLoss_eventually_of_entrance_route_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c B : ℝ} (hc : 0 < c) (hback : ArmCollisionSums.BackwardPackingBound q hq B)
    (hmean : ∀ᶠ i : ℕ in Filter.atTop, ∀ g : Fin 9, 2*(c*κ q hq (i+1)) ≤
      ∫ ω, ((entranceRoutePaths 0 (2^(i+1)-1) g ω).card : ℝ) ∂iidLaw q hq) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i : ℕ in Filter.atTop,
      γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - 10 * Real.exp (-γ * κ q hq (i+1))) ≤
        rootedExitProb q hq i - rootedExitProb q hq (i+1) :=
  rootedLoss_eventually_of_clipped_route_mean q hq hc hback
    (hmean.mono fun i h g => (h g).trans (mean_entranceRoutePaths_le_rootedClippedPaths _ q hq g))

end Lorentz.Geometry
