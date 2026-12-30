module

public import Lorentz.AxialSeed.Weights
public import Lorentz.SeedMeans
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Classical Function Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery

/-- An axis-aligned seed in the same trace-count interface as the tilted
extension, with the gates exactly halfway between lattice columns. -/
noncomputable def axialTemplate (s top : ℤ) : SeedData :=
  ((1,0),(-(1/2 : ℝ),20*(s : ℝ)+1/2),(-(s : ℝ)-1/2,(top : ℝ)+1/2))

theorem axialTemplate_cut (s top : ℤ) :
    seedCut (axialRectangle 0 (20*s) (-s) top) (0,0) 1 0 (axialTemplate s top) =
      axialRectangle 0 (20*s) (-s) top := by
  apply Finset.filter_eq_self.mpr
  intro v hv
  have hh := (mem_rectangle_iff_depth .left (20*s) (-s) top v).mp hv
  change (0 ≤ v.1 ∧ v.1 ≤ 20*s) ∧ -s ≤ v.2 ∧ v.2 ≤ top at hh
  have h₀ : (0 : ℝ) ≤ v.1 := by exact_mod_cast hh.1.1
  have h₁ : (v.1 : ℝ) ≤ 20*(s : ℝ) := by exact_mod_cast hh.1.2
  have h₂ : -(s : ℝ) ≤ v.2 := by exact_mod_cast hh.2.1
  have h₃ : (v.2 : ℝ) ≤ top := by exact_mod_cast hh.2.2
  simp [axialTemplate, seedLong, seedShort, seedLatticePoint]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem axialTemplate_gate {s top : ℤ} (ω : Config)
    (a : CutStub (axialRectangle 0 (20*s) (-s) top)) :
    SeedGateCrossing (0,0) 1 0 (axialTemplate s top) (a.trace ω) ↔ axialCrossing s ω a := by
  let d := (successor ω)^[a.exitIndex ω] a.dart
  have ha := terminal_head?_eq a ω
  have hd := terminal_last a ω
  have h₀ := (mem_rectangle_iff_depth .left (20*s) (-s) top a.dart.head).mp a.head_inside
  have h₁ := (mem_rectangle_iff_depth .left (20*s) (-s) top d.tail).mp
    (Surgery.CutStub.iterate_tail_inside a ω _ (a.exitIndex_pos ω) le_rfl)
  change (0 ≤ a.dart.head.1 ∧ a.dart.head.1 ≤ 20*s) ∧
    -s ≤ a.dart.head.2 ∧ a.dart.head.2 ≤ top at h₀
  change (0 ≤ d.tail.1 ∧ d.tail.1 ≤ 20*s) ∧ -s ≤ d.tail.2 ∧ d.tail.2 ≤ top at h₁
  have step (e : Dart) : e.tail.1 - 1 ≤ e.head.1 ∧ e.head.1 ≤ e.tail.1 + 1 := by
    cases he : e.direction <;> (simp [Dart.head, he, Direction.step] <;> omega)
  constructor
  · rintro ⟨first,last,hfirst,hlast,hL,hR⟩
    have hi := Option.some.inj (ha.symm.trans hfirst)
    have ho := Option.some.inj (hd.symm.trans hlast)
    subst first
    subst last
    simp [axialTemplate, seedLong, seedLatticePoint] at hL hR
    have hL' : a.dart.tail.1 ≤ -1 := by
      by_contra! hh
      have hcast : (0 : ℝ) ≤ a.dart.tail.1 := by exact_mod_cast (show 0 ≤ a.dart.tail.1 by omega)
      linarith
    have hR' : 20*s+1 ≤ d.head.1 := by
      by_contra! hh
      have hcast : (d.head.1 : ℝ) ≤ 20*(s : ℝ) := by exact_mod_cast (show d.head.1 ≤ 20*s by omega)
      linarith
    have hstep₀ := (step a.dart).2
    have hstep₁ := (step d).2
    change a.dart.tail.1 = -1 ∧ d.head.1 = 20*s+1
    omega
  · rintro ⟨hL,hR⟩
    refine ⟨a.dart,d,ha,hd,?_ ,?_⟩
    · simp [axialTemplate, seedLong, seedLatticePoint, hL]
      norm_num
    · change d.head.1 = 20*s+1 at hR
      simp [axialTemplate, seedLong, seedLatticePoint, hR]
      linarith

theorem axialTemplate_card (s top : ℤ) (ω : Config) :
    (seedCrossings (axialRectangle 0 (20*s) (-s) top) (0,0) 1 0 (axialTemplate s top) ω).card =
      (axialStarts (inside := axialRectangle 0 (20*s) (-s) top) s ω).card := by
  unfold seedCrossings axialStarts
  generalize axialTemplate_cut s top = h
  generalize seedCut (axialRectangle 0 (20*s) (-s) top) (0,0) 1 0 (axialTemplate s top) = W' at h ⊢
  subst W'
  congr 1
  exact Finset.filter_congr fun a _ ↦ axialTemplate_gate ω a

/-- A positive change of mesh and a prescribed finite-template margin
preserve both the physical cut and the actual gate crossings. -/
noncomputable def scaledAxialTemplate (s top : ℤ) (mesh ε : ℝ) : SeedData :=
  ((1,0),(-mesh/2-2*ε,mesh*(20*(s : ℝ)+1/2)+2*ε),
    (mesh*(-(s : ℝ)-1/2)+2*ε,mesh*((top : ℝ)+1/2)-2*ε))

theorem scaledAxialTemplate_cut (s top : ℤ) {mesh ε : ℝ} (hm : 0 < mesh) :
    seedCut (axialRectangle 0 (20*s) (-s) top) (0,0) mesh ε
      (scaledAxialTemplate s top mesh ε) = axialRectangle 0 (20*s) (-s) top := by
  apply Finset.filter_eq_self.mpr
  intro v hv
  have hh := (mem_rectangle_iff_depth .left (20*s) (-s) top v).mp hv
  change (0 ≤ v.1 ∧ v.1 ≤ 20*s) ∧ -s ≤ v.2 ∧ v.2 ≤ top at hh
  have h₀ : (0 : ℝ) ≤ v.1 := by exact_mod_cast hh.1.1
  have h₁ : (v.1 : ℝ) ≤ 20*(s : ℝ) := by exact_mod_cast hh.1.2
  have h₂ : -(s : ℝ) ≤ v.2 := by exact_mod_cast hh.2.1
  have h₃ : (v.2 : ℝ) ≤ top := by exact_mod_cast hh.2.2
  simp only [scaledAxialTemplate, seedLong, seedShort, seedLatticePoint, sub_zero,
    one_mul, zero_mul, add_zero, neg_zero, zero_add, sub_add_cancel, add_sub_cancel_right]
  constructor
  · have h := mul_lt_mul_of_pos_left (show -(1/2 : ℝ) < v.1 by linarith) hm
    linarith
  · exact ⟨mul_lt_mul_of_pos_left (by linarith) hm,
      mul_lt_mul_of_pos_left (by linarith) hm, mul_lt_mul_of_pos_left (by linarith) hm⟩

theorem scaledAxialTemplate_gate {s top : ℤ} {mesh ε : ℝ} (hm : 0 < mesh) (l : List Dart) :
    SeedGateCrossing (0,0) mesh ε (scaledAxialTemplate s top mesh ε) l ↔
      SeedGateCrossing (0,0) 1 0 (axialTemplate s top) l := by
  unfold SeedGateCrossing
  apply exists_congr
  intro first
  apply exists_congr
  intro last
  simp only [scaledAxialTemplate, axialTemplate, seedLong, seedLatticePoint, sub_zero,
    one_mul, zero_mul, add_zero, mul_zero, sub_add_cancel, add_sub_cancel_right]
  have h : -mesh/2 = mesh*(-(1/2 : ℝ)) := by ring
  rw [h, mul_le_mul_iff_right₀ hm, mul_le_mul_iff_right₀ hm]

theorem scaledAxialTemplate_card (s top : ℤ) {mesh ε : ℝ} (hm : 0 < mesh) (ω : Config) :
    (seedCrossings (axialRectangle 0 (20*s) (-s) top) (0,0) mesh ε
      (scaledAxialTemplate s top mesh ε) ω).card =
      (axialStarts (inside := axialRectangle 0 (20*s) (-s) top) s ω).card := by
  unfold seedCrossings axialStarts
  generalize scaledAxialTemplate_cut s top (ε := ε) hm = he
  generalize seedCut (axialRectangle 0 (20*s) (-s) top) (0,0) mesh ε
    (scaledAxialTemplate s top mesh ε) = W' at he ⊢
  subst W'
  congr 1
  exact Finset.filter_congr fun a _ ↦
    (scaledAxialTemplate_gate hm (a.trace ω)).trans (axialTemplate_gate ω a)

/-- The actual thickened short side and shrunken long side leave a fixed
elongation ratio in both slope cases. -/
theorem scaledAxialTemplate_shape {s top : ℤ} (hs : 1 ≤ s) (ht : top ≤ 15*s)
    {mesh ε : ℝ} (hm : 0 < mesh) :
    (6/5 : ℝ) * (seedHeight (scaledAxialTemplate s top mesh ε) + 4*ε) ≤
      seedWidth (scaledAxialTemplate s top mesh ε) - 4*ε := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (top : ℝ) ≤ 15*(s : ℝ) := by exact_mod_cast ht
  have h : (6/5 : ℝ) * (top + s + 1) ≤ 20*(s : ℝ)+1 := by linarith
  have hh := mul_le_mul_of_nonneg_left h hm.le
  simpa only [seedHeight, seedWidth, scaledAxialTemplate] using (show
    (6/5 : ℝ) * ((mesh * ((top : ℝ) + 1/2) - 2*ε) -
      (mesh * (-(s : ℝ) - 1/2) + 2*ε) + 4*ε) ≤
      (mesh*(20*(s : ℝ)+1/2)+2*ε) - (-mesh/2-2*ε) - 4*ε by
    linarith only [hh])

end Lorentz.AxialSeed
