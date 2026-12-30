module

public import Lorentz.Transport.ChosenPacking
public import Lorentz.GridReturnCounts

@[expose] public section

namespace Lorentz.Transport

open Geometry

private theorem supportTube_radius_le {s : ℝ} (hs : 0 < s) {p : Point} (hp : supportTube s p) :
    pointRadius 0 p ≤ 23 * s / 4 := by
  unfold pointRadius
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
  apply max_le
  · rcases hp with ⟨hx, _, _⟩ | ⟨hx, _, _⟩ | ⟨hx, _⟩
    · obtain ⟨h₁,h₂⟩ := abs_le.mp hx
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · obtain ⟨h₁,h₂⟩ := abs_le.mp hx
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact hx
  · rcases hp with ⟨_, h₁, h₂⟩ | ⟨_, h₁, h₂⟩ | ⟨_, hy⟩
    · exact abs_le.mpr ⟨by linarith, h₂⟩
    · exact abs_le.mpr ⟨by linarith, h₂⟩
    · obtain ⟨h₁,h₂⟩ := abs_le.mp hy
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem pointRadius_comm (p q : Point) : pointRadius p q = pointRadius q p := by
  unfold pointRadius
  rw [abs_sub_comm q.1, abs_sub_comm q.2]

/-- The trace vertices in a rounded support tube lie in a narrow radial
band about the actual extremum, including both boundary vertices. -/
theorem roundedReturn_vertex_radius {near : Vertex} {s : ℕ} (hs : 0 < s)
    {d : Dart} (hd : supportTube (s : ℝ) (d.point (1/2) - lowerSupportOrigin near s))
    {x : Vertex} (hx : x = d.tail ∨ x = d.head) :
    (5 / 2 : ℝ) * s ≤ pointRadius near.toPoint x.toPoint ∧
      pointRadius near.toPoint x.toPoint ≤ (17 / 2 : ℝ) * s := by
  let p := d.point (1/2)
  let o := lowerSupportOrigin near s
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ho := (lowerSupport_near_geometry near s hs).2.2
  have hlo : 5 * (s : ℝ) ≤ pointRadius o p := by
    have h := (supportTube_radial (s : ℝ) hs' hd).1
    simpa only [pointRadius, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_sub, Prod.snd_sub] using h
  have hhi : pointRadius o p ≤ 23 * (s : ℝ) / 4 := by
    have h := supportTube_radius_le hs' hd
    simpa only [pointRadius, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_sub, Prod.snd_sub] using h
  have ht := pointRadius_triangle near.toPoint p o
  have hu := pointRadius_triangle o p near.toPoint
  rw [pointRadius_comm o near.toPoint] at hu
  have hsmall := dart_midpoint_distance d x hx
  have hb := pointRadius_triangle near.toPoint p x.toPoint
  have hc := pointRadius_triangle near.toPoint x.toPoint p
  rw [pointRadius_comm x.toPoint p] at hb
  change pointRadius near.toPoint p ≤ pointRadius near.toPoint o + pointRadius o p at ht
  change pointRadius o p ≤ pointRadius near.toPoint o + pointRadius near.toPoint p at hu
  change pointRadius near.toPoint o ≤ 2 * (s : ℝ) at ho
  change pointRadius near.toPoint p ≤ pointRadius near.toPoint x.toPoint + pointRadius p x.toPoint at hb
  change pointRadius near.toPoint x.toPoint ≤ pointRadius near.toPoint p + pointRadius p x.toPoint at hc
  change pointRadius p x.toPoint ≤ 1/2 at hsmall
  exact ⟨by linarith only [h₁, ho, hlo, hu, hsmall, hb], by linarith only [h₁, ho, hhi, ht, hsmall, hc]⟩

/-- Distinct fourfold route units cannot use a common sampled tile whose
sup diameter is less than the smaller unit. -/
theorem roundedReturn_separated {near : Vertex} {s t : ℕ} (hs : 0 < s) (hst : 4 * s ≤ t)
    {d e : Dart}
    (hd : supportTube (s : ℝ) (d.point (1/2) - lowerSupportOrigin near s))
    (he : supportTube (t : ℝ) (e.point (1/2) - lowerSupportOrigin near t))
    {x y : Vertex} (hx : x = d.tail ∨ x = d.head) (hy : y = e.tail ∨ y = e.head) :
    (s : ℝ) ≤ pointRadius x.toPoint y.toPoint := by
  have ht : 0 < t := by omega
  have hst' : 4 * (s : ℝ) ≤ t := by exact_mod_cast hst
  have hr := roundedReturn_vertex_radius hs hd hx
  have hr' := roundedReturn_vertex_radius ht he hy
  have htri := pointRadius_triangle near.toPoint y.toPoint x.toPoint
  linarith only [hst', hr.2, hr'.1, htri]

/-- The 256 route units fit the catalog with a maximum index gap of 530. -/
def transportRouteCatalogIndex (v : ℕ) (j : Fin 256) : ℕ :=
  v - (530 - 2 * j.val)

def transportRouteUnit (v : ℕ) (j : Fin 256) : ℕ :=
  16 * (4 * 2 ^ transportRouteCatalogIndex v j)

theorem transportRouteUnit_eq (v : ℕ) (j : Fin 256) (hv : 530 ≤ v) :
    transportRouteUnit v j = 2 ^ (v - (524 - 2 * j.val)) := by
  have hj := j.isLt
  unfold transportRouteUnit transportRouteCatalogIndex
  rw [← Nat.mul_assoc, show (16*4 : ℕ) = 2^6 by decide, ← pow_add]
  congr 1
  omega

theorem transportRouteCatalog_gap (v : ℕ) (j : Fin 256) :
    transportRouteCatalogIndex v j ≤ v ∧ v - transportRouteCatalogIndex v j ≤ 530 := by
  unfold transportRouteCatalogIndex
  omega

theorem transportRouteUnit_fourfold (v : ℕ) (i j : Fin 256) (hv : 530 ≤ v) (hij : i < j) :
    4 * transportRouteUnit v i ≤ transportRouteUnit v j := by
  rw [transportRouteUnit_eq v i hv, transportRouteUnit_eq v j hv,
    show (4 : ℕ) = 2^2 by decide, ← pow_add]
  have hi := i.isLt
  have hj := j.isLt
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

open Filter ScaleParameterBudget

theorem chosenTransportRouteUnits_eventually (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) (A : ℝ) :
    ∀ᶠ j in atTop, ∀ (s : ℝ) (v : ℕ),
      proximity q hq n j s * moderate q hq n j ^ (-(1/10 : ℝ)) ≤ (2 : ℝ) ^ v →
        530 ≤ v ∧ ∀ k : Fin 256, A * mesh q hq n j < (transportRouteUnit v k : ℝ) := by
  let M := moderate q hq n
  let d := mesh q hq n
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp hM
  filter_upwards [chosenBand_cutoff_eventually q hq n h, (mesh_tendsto q hq n h).eventually_ge_atTop
    ((2 : ℝ) ^ 530), chosenBand_mesh_le_eventually q hq n h,
    hpow.eventually_gt_atTop (2 * A * (2 : ℝ) ^ 524)] with j hcut hd hmd hlarge
  intro s v hlow
  have hvpow : (2 : ℝ)^530 ≤ (2 : ℝ)^v := hd.trans ((hmd s).trans hlow)
  have hv : 530 ≤ v := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hvpow
  refine ⟨hv, fun k ↦ ?_⟩
  have hdpos : 0 < d j := by unfold d mesh; positivity
  have hineq : A * d j * (2 : ℝ)^524 < (2 : ℝ)^v := calc
    _ < d j * (M j ^ (1/10 : ℝ) / 2) := by
      have hn : 2 * A * (2 : ℝ)^524 < M j ^ (1/10 : ℝ) := hlarge
      have hh := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        ((show A * (2 : ℝ)^524 * 2 = 2 * A * (2 : ℝ)^524 by ring).trans_lt hn)) hdpos
      exact (show A * d j * (2 : ℝ)^524 = d j * (A * (2 : ℝ)^524) by ring).trans_lt hh
    _ ≤ _ := (hcut s).trans hlow
  have hrelated : (2 : ℝ)^v ≤ (transportRouteUnit v k : ℝ) * (2 : ℝ)^524 := by
    rw [transportRouteUnit_eq v k hv, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact lt_of_mul_lt_mul_right (hineq.trans_le hrelated) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)

end Lorentz.Transport
