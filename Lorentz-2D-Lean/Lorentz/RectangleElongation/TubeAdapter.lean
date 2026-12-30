module

public import Lorentz.RectangleElongation.Boxes
public import Lorentz.RectangleElongation.Weights
public import Lorentz.AxialSeed.TubeEvents
public import Lorentz.SeedRotation
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery unitInterval

private theorem trajectory_vertex_halo {W : Finset Vertex} {axis : SeedData} {R : ProjectedBox}
    (hUnit : axis.1.1^2+axis.1.2^2 = 1)
    (ω : Config) (a : CutStub (boxCut W axis R)) (n : ℕ) (hn : n ≤ (a.trace ω).length) :
    let p := (((successor ω)^[n] a.dart).tail).toPoint
    R.left-1 ≤ seedLong axis p ∧ seedLong axis p ≤ R.right+1 ∧
      R.bottom-1 ≤ seedShort axis p ∧ seedShort axis p ≤ R.top+1 := by
  by_cases h : n < (a.trace ω).length
  · have hm : (a.trace ω)[n] ∈ a.trace ω := List.getElem_mem h
    rw [a.trace_getElem] at hm
    have he := boxTrace_halo hUnit a ω _ hm 0
    rw [show ((successor ω)^[n] a.dart).point (0 : I) =
      (((successor ω)^[n] a.dart).tail).toPoint by simp [Dart.point]] at he
    exact he
  · have he : n = a.exitIndex ω+1 := by
      have hEq := a.trace_length ω
      omega
    rw [he,iterate_succ_apply',successor_tail]
    let d := (successor ω)^[a.exitIndex ω] a.dart
    have ho := boxTrace_halo hUnit a ω d (List.mem_of_getLast? (AxialSeed.terminal_last a ω)) 1
    rw [show d.point (1 : I) = d.head.toPoint by simp [Dart.point]] at ho
    exact ho

private theorem supply_of_crossings {W : Finset Vertex} {axis : SeedData} {R : ProjectedBox}
    (ω : Config) (tube : Vertex → Prop) (J : ℕ) (hWidth : R.left < R.right)
    (hN : J ≤ (crossingStarts (boxCut W axis R) (LeftGate axis R) (RightGate axis R) ω).card)
    (hTube : ∀ a : CutStub (boxCut W axis R), FullCrossing (LeftGate axis R) (RightGate axis R) a ω →
      ∀ n ≤ (a.trace ω).length, tube (((successor ω)^[n] a.dart).tail))
    (orig dest : Vertex → Prop)
    (hStart : ∀ a : CutStub (boxCut W axis R), FullCrossing (LeftGate axis R) (RightGate axis R) a ω → orig a.dart.tail)
    (hEnd : ∀ a : CutStub (boxCut W axis R), FullCrossing (LeftGate axis R) (RightGate axis R) a ω →
      dest (((successor ω)^[(a.trace ω).length] a.dart).tail)) :
    ∃ F : AxialSeed.TubeFamily ω tube J,
      (∀ i, orig (F.path i).first.tail) ∧
      (∀ i, dest (((successor ω)^[(F.path i).darts.length] (F.path i).first).tail)) := by
  let starts := crossingStarts (boxCut W axis R) (LeftGate axis R) (RightGate axis R) ω
  have hcard : J ≤ Fintype.card starts := by simpa only [Fintype.card_coe] using hN
  let pick (i : Fin J) : starts := (Fintype.equivFin starts).symm (Fin.castLE hcard i)
  have hp (i : Fin J) : FullCrossing (LeftGate axis R) (RightGate axis R) (pick i).val ω :=
    (Finset.mem_filter.mp (pick i).property).2
  have hInj : Injective pick :=
    (Fintype.equivFin starts).symm.injective.comp (Fin.castLE_injective hcard)
  let P (i : Fin J) : AxialSeed.Prolonged ω tube := {
    darts := (pick i).val.trace ω
    first := (pick i).val.dart
    head_eq := terminal_head?_eq _ _
    follows := (pick i).val.trace_follows ω
    inTube := hTube _ (hp i) }
  refine ⟨⟨P,?_⟩,fun i ↦ hStart _ (hp i),fun i ↦ hEnd _ (hp i)⟩
  intro i j hij
  apply terminalSupports_disjoint ω _ _
  · intro h
    exact hij (hInj (Subtype.ext h))
  · intro h
    change (pick i).val = otherEnd (pick j).val ω at h
    have hh := (hp i).1
    rw [h,otherEnd_tail] at hh
    exact hWidth.not_ge ((hp j).2.trans hh)

def risingAxis (m α : ℝ) : SeedData := ((α,m*α),(0,0),(0,0))
def fallingAxis (m α : ℝ) : SeedData := ((-m*α,α),(0,0),(0,0))

noncomputable def risingBox (s : ℤ) (α : ℝ) : ProjectedBox :=
  ⟨-(s : ℝ)/(5*α),(20*(s : ℝ)+(s : ℝ)/5)/α,-(s : ℝ)/20,(s : ℝ)/20⟩

noncomputable def fallingBox (s : ℤ) (m α : ℝ) : ProjectedBox :=
  ⟨-(m*α)*(20*(s : ℝ))-(s : ℝ)/(5*(m*α)),
    -(m*α)*(20*(s : ℝ))+(20*(s : ℝ)+(s : ℝ)/5)/(m*α),
    -α*(20*(s : ℝ))-(s : ℝ)/20,-α*(20*(s : ℝ))+(s : ℝ)/20⟩

/-- Quantitative orthogonal coordinates for the actual rising strip.
The complete one-step halo fits the prescribed axial tube. -/
theorem risingBox_vertex {s : ℤ} {m α : ℝ} (hs : 20 ≤ s) (hm : 0 ≤ m)
    (hm₁ : m ≤ 1) (hα : 1/2 ≤ α) (hα₁ : α ≤ 1)
    (hUnit : α^2+(m*α)^2=1) (v : Vertex)
    (hu : (risingBox s α).left-1 ≤ seedLong (risingAxis m α) v.toPoint ∧
      seedLong (risingAxis m α) v.toPoint ≤ (risingBox s α).right+1)
    (hw : (risingBox s α).bottom-1 ≤ seedShort (risingAxis m α) v.toPoint ∧
      seedShort (risingAxis m α) v.toPoint ≤ (risingBox s α).top+1) :
    AxialSeed.risingTube s m v ∧
      (seedLong (risingAxis m α) v.toPoint ≤ (risingBox s α).left → v.1 < 0) ∧
      ((risingBox s α).right ≤ seedLong (risingAxis m α) v.toPoint → 20*s < v.1) := by
  let U := seedLong (risingAxis m α) v.toPoint
  let V := seedShort (risingAxis m α) v.toPoint
  let β := m*α
  have hαp : 0 < α := by linarith
  have hβ : 0 ≤ β := mul_nonneg hm hαp.le
  have hβ' : β ≤ 1 := (mul_le_of_le_one_left hαp.le hm₁).trans hα₁
  have hs' : (20 : ℝ) ≤ s := by exact_mod_cast hs
  have hX : (v.1 : ℝ) = α*U-β*V := by
    dsimp [U,V,β,risingAxis,seedLong,seedShort,Vertex.toPoint]
    linear_combination -(v.1 : ℝ)*hUnit
  have hV : V = α*((v.2 : ℝ)-m*(v.1 : ℝ)) := by
    dsimp [V,risingAxis,seedShort,Vertex.toPoint]
    ring
  have hUlo : -(s : ℝ)/5 - 1 ≤ α*U := by
    have h := mul_le_mul_of_nonneg_left hu.1 hαp.le
    change α*(-(s : ℝ)/(5*α)-1) ≤ α*U at h
    have he : α*(-(s : ℝ)/(5*α)-1) = -(s : ℝ)/5-α := by field_simp
    rw [he] at h
    linarith
  have hUhi : α*U ≤ 20*(s : ℝ)+(s : ℝ)/5+1 := by
    have h := mul_le_mul_of_nonneg_left hu.2 hαp.le
    change α*U ≤ α*((20*(s : ℝ)+(s : ℝ)/5)/α+1) at h
    have he : α*((20*(s : ℝ)+(s : ℝ)/5)/α+1) = 20*(s : ℝ)+(s : ℝ)/5+α := by field_simp
    rw [he] at h
    linarith
  have hVlo : -(s : ℝ)/20-1 ≤ V := hw.1
  have hVhi : V ≤ (s : ℝ)/20+1 := hw.2
  have hβVlo : -(s : ℝ)/20-1 ≤ β*V := by
    have h := mul_le_mul_of_nonneg_left hVlo hβ
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hβ') (show 0 ≤ (s : ℝ)/20+1 by linarith)]
  have hβVhi : β*V ≤ (s : ℝ)/20+1 := by
    have h := mul_le_mul_of_nonneg_left hVhi hβ
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hβ') (show 0 ≤ (s : ℝ)/20+1 by linarith)]
  refine ⟨⟨by linarith only [hX,hUlo,hβVhi,hs'],by linarith only [hX,hUhi,hβVlo,hs'],?_⟩,?_,?_⟩
  · apply abs_le.mpr
    have hScale : (s : ℝ)/20+1 ≤ α*((s : ℝ)/5) := by
      nlinarith only [hs',mul_nonneg (sub_nonneg.mpr hα) (show 0 ≤ (s : ℝ)/5 by linarith)]
    constructor <;> apply (mul_le_mul_iff_right₀ hαp).mp <;> rw [← hV] <;> linarith only [hVlo,hVhi,hScale]
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hαp.le
    change α*U ≤ α*(-(s : ℝ)/(5*α)) at hh
    have he : α*(-(s : ℝ)/(5*α)) = -(s : ℝ)/5 := by field_simp
    rw [he] at hh
    exact_mod_cast (show (v.1 : ℝ) < 0 by linarith only [hX,hh,hβVlo,hs'])
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hαp.le
    change α*((20*(s : ℝ)+(s : ℝ)/5)/α) ≤ α*U at hh
    have he : α*((20*(s : ℝ)+(s : ℝ)/5)/α) = 20*(s : ℝ)+(s : ℝ)/5 := by field_simp
    rw [he] at hh
    exact_mod_cast (show 20*(s : ℝ) < v.1 by linarith only [hX,hh,hβVhi,hs'])

/-- A full projected crossing family gives the exact rising supply used
by the axial-seed conversion. -/
theorem rising_supply_from_projected_count {W : Finset Vertex} {s : ℤ} {m α : ℝ}
    (hs : 20 ≤ s) (hm : 0 ≤ m) (hm₁ : m ≤ 1)
    (hα : 1/2 ≤ α) (hα₁ : α ≤ 1) (hUnit : α^2+(m*α)^2=1) (ω : Config) (J : ℕ)
    (hN : J ≤ (crossingStarts (boxCut W (risingAxis m α) (risingBox s α))
      (LeftGate (risingAxis m α) (risingBox s α))
      (RightGate (risingAxis m α) (risingBox s α)) ω).card) :
    ω ∈ AxialSeed.risingSupply s m J := by
  have hαp : 0 < α := by linarith
  have hs' : (20 : ℝ) ≤ s := by exact_mod_cast hs
  have hWidth : (risingBox s α).left < (risingBox s α).right := by
    dsimp [risingBox]
    rw [show -(s : ℝ)/(5*α) = (-(s : ℝ)/5)/α by field_simp]
    exact div_lt_div_of_pos_right (by linarith) hαp
  let R := risingBox s α
  let axis := risingAxis m α
  have hv (a : CutStub (boxCut W axis R)) (n : ℕ) (hn : n ≤ (a.trace ω).length) :=
    trajectory_vertex_halo hUnit ω a n hn
  refine supply_of_crossings ω _ J hWidth hN (fun a _ n hn ↦ ?_)
     (fun v : Vertex ↦ v.1 < 0) (fun v : Vertex ↦ 20*s < v.1) ?_ ?_
  · have h := hv a n hn
    exact (risingBox_vertex hs hm hm₁ hα hα₁ hUnit _ ⟨h.1,h.2.1⟩ ⟨h.2.2.1,h.2.2.2⟩).1
  · intro a ha
    have h := hv a 0 (Nat.zero_le _)
    simp only [iterate_zero_apply] at h
    exact (risingBox_vertex hs hm hm₁ hα hα₁ hUnit _ ⟨h.1,h.2.1⟩ ⟨h.2.2.1,h.2.2.2⟩).2.1 ha.1
  · intro a ha
    have h := hv a (a.trace ω).length le_rfl
    apply (risingBox_vertex hs hm hm₁ hα hα₁ hUnit _ ⟨h.1,h.2.1⟩ ⟨h.2.2.1,h.2.2.2⟩).2.2
    simpa only [LeftGate,RightGate,CutStub.trace_length,AxialSeed.terminalExit,
      iterate_succ_apply',successor_tail,Set.mem_ofPred_eq] using ha.2

theorem fallingBox_vertex {s : ℤ} {m α : ℝ} (hs : 20 ≤ s) (hm : 3/5 ≤ m)
    (hm₁ : m ≤ 1) (hα : 1/2 ≤ α) (hα₁ : α ≤ 1)
    (hUnit : α^2+(m*α)^2=1) (v : Vertex)
    (hu : (fallingBox s m α).left-1 ≤ seedLong (fallingAxis m α) v.toPoint ∧
      seedLong (fallingAxis m α) v.toPoint ≤ (fallingBox s m α).right+1)
    (hw : (fallingBox s m α).bottom-1 ≤ seedShort (fallingAxis m α) v.toPoint ∧
      seedShort (fallingAxis m α) v.toPoint ≤ (fallingBox s m α).top+1) :
    AxialSeed.fallingTube s m v ∧
      (seedLong (fallingAxis m α) v.toPoint ≤ (fallingBox s m α).left → 20*s < v.1) ∧
      ((fallingBox s m α).right ≤ seedLong (fallingAxis m α) v.toPoint → v.1 < 0) := by
  let U := seedLong (fallingAxis m α) v.toPoint
  let V := seedShort (fallingAxis m α) v.toPoint
  let β := m*α
  let D := 20*(s : ℝ)
  let H := -(α*D)
  let B := -(β*D)
  have hαp : 0 < α := by linarith
  have hβ : 0 < β := mul_pos (by linarith) hαp
  have hβ' : β ≤ 1 := (mul_le_of_le_one_left hαp.le hm₁).trans hα₁
  have hs' : (20 : ℝ) ≤ s := by exact_mod_cast hs
  have hX : (v.1 : ℝ) = D-β*(U-B)-α*(V-H) := by
    dsimp [U,V,β,D,H,B,fallingAxis,seedLong,seedShort,Vertex.toPoint]
    linear_combination (20*(s : ℝ)-(v.1 : ℝ))*hUnit
  have hV : V-H = -(α*(m*(v.2 : ℝ)+(v.1 : ℝ)-20*(s : ℝ))) := by
    dsimp [V,H,D,fallingAxis,seedShort,Vertex.toPoint]
    ring
  have hUlo : -(s : ℝ)/5 - 1 ≤ β*(U-B) := by
    have hh : B-(s : ℝ)/(5*β)-1 ≤ U := by simpa [B,β,D,fallingBox] using hu.1
    have hl : -(s : ℝ)/(5*β)-1 ≤ U-B := by
      rw [neg_div]
      linarith only [hh]
    have h := mul_le_mul_of_nonneg_left hl hβ.le
    have he : β*(-(s : ℝ)/(5*β)-1) = -(s : ℝ)/5-β := by field_simp
    rw [he] at h
    linarith
  have hUhi : β*(U-B) ≤ D+(s : ℝ)/5+1 := by
    have hh : U ≤ B+(D+(s : ℝ)/5)/β+1 := by simpa [B,β,D,fallingBox] using hu.2
    have hh' : U-B ≤ (D+(s : ℝ)/5)/β+1 := by linarith
    have h := mul_le_mul_of_nonneg_left hh' hβ.le
    have he : β*((D+(s : ℝ)/5)/β+1) = D+(s : ℝ)/5+β := by field_simp
    rw [he] at h
    linarith
  have hVlo : -(s : ℝ)/20-1 ≤ V-H := by
    have h : H-(s : ℝ)/20-1 ≤ V := by simpa [H,D,fallingBox] using hw.1
    linarith
  have hVhi : V-H ≤ (s : ℝ)/20+1 := by
    have h : V ≤ H+(s : ℝ)/20+1 := by simpa [H,D,fallingBox] using hw.2
    linarith
  have hb : 0 ≤ (s : ℝ)/20+1 := by linarith
  have hαVlo : -(s : ℝ)/20-1 ≤ α*(V-H) := by
    have h := mul_le_mul_of_nonneg_left hVlo hαp.le
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hα₁) hb]
  have hαVhi : α*(V-H) ≤ (s : ℝ)/20+1 := by
    have h := mul_le_mul_of_nonneg_left hVhi hαp.le
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hα₁) hb]
  unfold AxialSeed.fallingTube
  dsimp [D] at hX hUhi
  refine ⟨⟨by linarith only [hX,hUhi,hαVhi,hs'],by linarith only [hX,hUlo,hαVlo,hs'],?_⟩,?_,?_⟩
  · apply abs_le.mpr
    have hScale : (s : ℝ)/20+1 ≤ α*((s : ℝ)/5) := by
      nlinarith only [hs',mul_nonneg (sub_nonneg.mpr hα) (show 0 ≤ (s : ℝ)/5 by linarith)]
    have he : α*(m*(v.2 : ℝ)+(v.1 : ℝ)-20*(s : ℝ)) = -(V-H) := by linarith only [hV]
    constructor <;> apply (mul_le_mul_iff_right₀ hαp).mp <;> rw [he] <;>
      linarith only [hVlo,hVhi,hScale]
  · intro h
    have ha : U ≤ B-(s : ℝ)/(5*β) := by simpa [B,β,D,fallingBox] using h
    have hb' : U-B ≤ -(s : ℝ)/(5*β) := by
      rw [neg_div]
      linarith only [ha]
    have hh := mul_le_mul_of_nonneg_left hb' hβ.le
    have he : β*(-(s : ℝ)/(5*β)) = -(s : ℝ)/5 := by field_simp
    rw [he] at hh
    exact_mod_cast (show 20*(s : ℝ) < v.1 by linarith only [hX,hh,hαVhi,hs'])
  · intro h
    have ha : B+(20*(s : ℝ)+(s : ℝ)/5)/β ≤ U := by simpa [B,β,D,fallingBox] using h
    have hb' : (20*(s : ℝ)+(s : ℝ)/5)/β ≤ U-B := by linarith
    have hh := mul_le_mul_of_nonneg_left hb' hβ.le
    have he : β*((20*(s : ℝ)+(s : ℝ)/5)/β) = 20*(s : ℝ)+(s : ℝ)/5 := by field_simp
    rw [he] at hh
    exact_mod_cast (show (v.1 : ℝ) < 0 by linarith only [hX,hh,hαVlo,hs'])

/-- The perpendicular projected crossing family satisfies the exact steep
case tube event, including its strict outside endpoints. -/
theorem falling_supply_from_projected_count {W : Finset Vertex} {s : ℤ} {m α : ℝ}
    (hs : 20 ≤ s) (hm : 3/5 ≤ m) (hm₁ : m ≤ 1)
    (hα : 1/2 ≤ α) (hα₁ : α ≤ 1) (hUnit : α^2+(m*α)^2=1) (ω : Config) (J : ℕ)
    (hN : J ≤ (crossingStarts (boxCut W (fallingAxis m α) (fallingBox s m α))
      (LeftGate (fallingAxis m α) (fallingBox s m α))
      (RightGate (fallingAxis m α) (fallingBox s m α)) ω).card) :
    ω ∈ AxialSeed.fallingSupply s m J := by
  have hβ : 0 < m*α := mul_pos (by linarith) (by linarith)
  have hs' : (20 : ℝ) ≤ s := by exact_mod_cast hs
  have hWidth : (fallingBox s m α).left < (fallingBox s m α).right := by
    dsimp [fallingBox]
    exact (sub_lt_self _ (div_pos (by linarith) (by positivity))).trans
      (lt_add_of_pos_right _ (div_pos (by linarith) hβ))
  have hUnit' : (fallingAxis m α).1.1^2+(fallingAxis m α).1.2^2=1 := by
    simp only [fallingAxis]
    linarith only [hUnit]
  let R := fallingBox s m α
  let axis := fallingAxis m α
  have hv (a : CutStub (boxCut W axis R)) (n : ℕ) (hn : n ≤ (a.trace ω).length) :=
    trajectory_vertex_halo hUnit' ω a n hn
  refine supply_of_crossings ω _ J hWidth hN (fun a _ n hn ↦ ?_)
    (fun v : Vertex ↦ 20*s < v.1) (fun v : Vertex ↦ v.1 < 0) ?_ ?_
  · have h := hv a n hn
    exact (fallingBox_vertex hs hm hm₁ hα hα₁ hUnit _ ⟨h.1,h.2.1⟩ ⟨h.2.2.1,h.2.2.2⟩).1
  · intro a ha
    have h := hv a 0 (Nat.zero_le _)
    simp only [iterate_zero_apply] at h
    exact (fallingBox_vertex hs hm hm₁ hα hα₁ hUnit _ ⟨h.1,h.2.1⟩ ⟨h.2.2.1,h.2.2.2⟩).2.1 ha.1
  · intro a ha
    have h := hv a (a.trace ω).length le_rfl
    apply (fallingBox_vertex hs hm hm₁ hα hα₁ hUnit _ ⟨h.1,h.2.1⟩ ⟨h.2.2.1,h.2.2.2⟩).2.2
    simpa only [LeftGate,RightGate,CutStub.trace_length,AxialSeed.terminalExit,
      iterate_succ_apply',successor_tail,Set.mem_ofPred_eq] using ha.2


/-- A unit direction in the first octant supplies the exact parameters
of the rising box and its perpendicular falling box. -/
theorem first_octant_tube_parameters {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hOrder : β ≤ α) (hUnit : α^2+β^2=1) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ β = m*α ∧ 1/2 ≤ α ∧ α ≤ 1 ∧
      α^2+(m*α)^2=1 ∧ rotateSeed (risingAxis m α) = fallingAxis m α := by
  let m := β/α
  have hm : β = m*α := by dsimp [m]; field_simp
  have hβ_sq : β^2 ≤ α^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hOrder) (add_nonneg hα.le hβ)]
  have hαlo : 1/2 ≤ α := by
    by_contra! hh
    nlinarith only [hUnit,hβ_sq,mul_pos (sub_pos.mpr hh) (add_pos (by norm_num : 0 < (1/2 : ℝ)) hα)]
  have hαhi : α ≤ 1 := le_of_abs_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg β]) zero_le_one)
  exact ⟨m,div_nonneg hβ hα.le,(div_le_one hα).mpr hOrder,hm,hαlo,hαhi,
    hm ▸ hUnit,by simp [rotateSeed,risingAxis,fallingAxis,neg_mul]⟩

end Lorentz.RectangleElongation
