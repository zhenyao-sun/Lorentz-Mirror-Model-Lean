module

public import Lorentz.LowerUTemplate
public import Lorentz.NominatedTubeAvoidance

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry

/-- Support-line cuts in the coordinates centred at the first tile and
rotated to point inward from the chosen lower side. The cut depends on
the scale and line index, which are both retained by the inverse. -/
def nominatedSupportCut (k s : ℕ) (line : ℤ) : Finset Vertex :=
  (square 0 (2 ^ (k + 3))).filter fun z ↦ -(line * (s : ℤ)) < z.2

/-- The line and the tangential grid coordinate of an observed extremum
belong to a fixed catalog, also at the larger two collision units. -/
theorem nominatedSupport_template_mem (normal : Direction) (near : Vertex)
    (k gap factor : ℕ) (hgap : gap ≤ k) (hf : 0 < factor)
    (hn : near ∈ square 0 (2 ^ (k + 2))) :
    let s := factor * 2 ^ (k - gap)
    ((normal, externalLineIndex (-near.2) s), supportingTangentIndex near.1 s) ∈
      supportingTemplates (2 ^ (gap + 2)) := by
  intro s
  have hs : 0 < s := by dsimp [s]; positivity
  have he : ((2 ^ (k + 2) : ℕ) : ℤ) ≤ (s : ℤ) * ((2 ^ (gap + 2) : ℕ) : ℤ) := by
    change _ ≤ ((factor * 2 ^ (k - gap) : ℕ) : ℤ) * _
    rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    rw [Nat.mul_assoc, ← pow_add, show (k - gap) + (gap + 2) = k + 2 by omega]
    exact Nat.le_mul_of_pos_left _ hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_square _ _ _).mp hn
  simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at h₁ h₂ h₃ h₄
  apply supportingTemplate_mem normal _ _ s _ hs
  · exact (abs_le.mpr ⟨by omega, by omega⟩ : |-near.2| ≤ ((2 ^ (k + 2) : ℕ) : ℤ)).trans he
  · exact (abs_le.mpr ⟨h₁,h₂⟩).trans he

/-- The exact three-leg U window fits in the indexed support cut,
including when an extremum is selected near the edge of its catalog. -/
theorem lowerUCut_subset_nominatedSupportCut (near : Vertex) (k m : ℕ) (hm : 0 < m)
    (hn : near ∈ square 0 (2 ^ (k + 2))) (hroom : 16 * (16 * m) ≤ 2 ^ (k + 2)) :
    let s := 16 * m
    lowerUCut (supportingTangentIndex near.1 s * (s : ℤ)) (lowerSupportRow near.2 s) m ⊆
      nominatedSupportCut k s (externalLineIndex (-near.2) s) := by
  intro s z hz
  let X := supportingTangentIndex near.1 s * (s : ℤ)
  let Y := lowerSupportRow near.2 s
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨hx₁,hx₂⟩ := supportingTangentIndex_margin near.1 s hs
  obtain ⟨hy₁,hy₂⟩ := lowerSupportRow_margin near.2 s hs
  change 0 ≤ near.1 - X at hx₁
  change near.1 - X < (s : ℤ) at hx₂
  change (s : ℤ) < near.2 - Y at hy₁
  change near.2 - Y ≤ 2 * (s : ℤ) at hy₂
  have hroom' : 256 * (m : ℤ) ≤ ((2 ^ (k + 2) : ℕ) : ℤ) := by
    have h : 256 * m ≤ 2 ^ (k + 2) := by simpa [← Nat.mul_assoc] using hroom
    exact_mod_cast h
  have hS : (s : ℤ) = 16 * (m : ℤ) := by dsimp [s]
  rw [hS] at hx₂ hy₁ hy₂
  obtain ⟨hn₁,hn₂,hn₃,hn₄⟩ := (mem_square _ _ _).mp hn
  simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hn₁ hn₂ hn₃ hn₄
  have hR : ((2 ^ (k + 3) : ℕ) : ℤ) = 2 * ((2 ^ (k + 2) : ℕ) : ℤ) := by
    push_cast
    rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
    ring
  have hWide : X - 90 * (m : ℤ) ≤ z.1 ∧ z.1 ≤ X + 90 * (m : ℤ) ∧
      Y + 1 ≤ z.2 ∧ z.2 ≤ Y + 91 * (m : ℤ) := by
    change z ∈ lowerUCut X Y m at hz
    simp only [lowerUCut, lowerULeft, lowerUCenter, lowerURight, Finset.mem_union,
      mem_latticeBox] at hz
    omega
  refine Finset.mem_filter.mpr ⟨(mem_square _ _ _).mpr ?_, ?_⟩
  · simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]
    rw [hR]
    omega
  · change Y < z.2
    omega

/-- Every vertex of the marked interval strictly above the rounded line
is in the supporting cut once the interval fits in the catalog square. -/
theorem mem_nominatedSupportCut_of_above_near (near z : Vertex) (k s : ℕ) (hs : 0 < s)
    (hz : z ∈ square 0 (2 ^ (k + 2))) (h : near.2 ≤ z.2) :
    z ∈ nominatedSupportCut k s (externalLineIndex (-near.2) s) := by
  refine Finset.mem_filter.mpr ⟨square_mono _ (Nat.pow_le_pow_right (by decide) (by omega)) hz, ?_⟩
  have hn := (lowerSupportRow_margin near.2 s hs).1
  change lowerSupportRow near.2 s < z.2
  omega

theorem nominated_arm_mesh_parameters (v : ℕ) (hv : 17 ≤ v) :
    let m := 4 * 2 ^ (v - 17)
    16 * m = 2 ^ (v - 11) ∧ 16 * (16 * m) ≤ 2 ^ (v + 2) := by
  intro m
  have he : 16 * m = 2 ^ (v - 11) := by
    change 16 * (4 * 2 ^ (v - 17)) = _
    rw [← Nat.mul_assoc, show (16 * 4 : ℕ) = 2 ^ 6 by decide, ← pow_add]
    congr 1
    omega
  refine ⟨he, ?_⟩
  rw [he, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem nominated_collision_mesh_parameters (k : ℕ) (hk : 30 ≤ k) (t : Fin 3) :
    let u := 2 ^ (k - 24)
    let m := (![1,4,16] : Fin 3 → ℕ) t * (4 * 2 ^ (k - 30))
    16 * m = (![1,4,16] : Fin 3 → ℕ) t * u ∧
      16 * (16 * m) ≤ 2 ^ (k + 2) := by
  intro u m
  let factor := (![1,4,16] : Fin 3 → ℕ) t
  have hu : (16 * (4 * 2 ^ (k - 30)) : ℕ) = u := by
    change 16 * (4 * 2 ^ (k - 30)) = 2 ^ (k - 24)
    rw [← Nat.mul_assoc, show (16 * 4 : ℕ) = 2 ^ 6 by decide, ← pow_add]
    congr 1
    omega
  have hm : 16 * m = factor * u := by
    change 16 * (factor * _) = _
    rw [← hu]
    ring
  refine ⟨hm, ?_⟩
  have hf : factor ≤ 16 := by fin_cases t <;> decide
  rw [hm]
  calc
    _ ≤ 16 * (16 * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hf)
    _ = (2 : ℕ) ^ ((k - 24) + 8) := by dsimp [u]; rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- An exact grid key stores the normal line and the tangential
window of a supported return, both relative to the fixed tile anchor. -/
def nominatedTemplateKey (s : ℕ) (near : Vertex) : ℤ × ℤ :=
  (externalLineIndex (-near.2) s, supportingTangentIndex near.1 s)

def nominatedTemplateKeys (k s : ℕ) : Finset (ℤ × ℤ) :=
  (square 0 (2 ^ (k + 2))).image (nominatedTemplateKey s)

noncomputable def nominatedTemplateRepresentative (k s : ℕ)
    (a : nominatedTemplateKeys k s) : Vertex :=
  (Finset.mem_image.mp a.property).choose

theorem nominatedTemplateRepresentative_spec (k s : ℕ) (a : nominatedTemplateKeys k s) :
    nominatedTemplateRepresentative k s a ∈ square 0 (2 ^ (k + 2)) ∧
      nominatedTemplateKey s (nominatedTemplateRepresentative k s a) = a.val :=
  (Finset.mem_image.mp a.property).choose_spec

theorem nominatedTemplateKeys_card_le (k gap factor : ℕ) (hgap : gap ≤ k) (hf : 0 < factor) :
    (nominatedTemplateKeys k (factor * 2 ^ (k - gap))).card ≤
      4 * (2 * 2 ^ (gap + 2) + 1)^2 := by
  rw [← supportingTemplates_card]
  refine Finset.card_le_card_of_injOn (fun a : ℤ × ℤ ↦ ((Direction.south, a.1), a.2)) ?_ ?_
  · intro a ha
    obtain ⟨near, hn, rfl⟩ := Finset.mem_image.mp ha
    exact nominatedSupport_template_mem .south near k gap factor hgap hf hn
  · intro a _ b _ h
    exact Prod.ext (congrArg (fun z ↦ z.1.2) h) (congrArg (fun z : (Direction × ℤ) × ℤ ↦ z.2) h)

end Lorentz.ArmCollisionSums
