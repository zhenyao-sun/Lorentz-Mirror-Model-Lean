module

public import Lorentz.NominatedRouteBounds

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Exposure Function MeasureTheory
open scoped ENNReal
open scoped Classical

theorem separation_le_of_mem_square {c x y : Vertex} {r s : ℕ}
    (hx : x ∈ square c r) (hy : y ∈ square c s) : latticeSeparation x y ≤ r + s := by
  obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := (mem_square _ _ _).mp hx
  obtain ⟨hy₁,hy₂,hy₃,hy₄⟩ := (mem_square _ _ _).mp hy
  apply max_le
  · omega
  · omega

/-- The diameter uses all vertices between the two recorded visits,
including the last nominee and excluding the bond leaving it. -/
noncomputable def NominatedArcSegment.vertices {inside : Finset Vertex} {ω : Config}
    {a : CutStub inside} {x y : Vertex} (S : NominatedArcSegment ω a x y) : Finset Vertex :=
  ((S.first :: S.middle) ++ [S.second]).toFinset.image Dart.tail

noncomputable def NominatedArcSegment.diameter {inside : Finset Vertex} {ω : Config}
    {a : CutStub inside} {x y : Vertex} (S : NominatedArcSegment ω a x y) : ℕ :=
  (S.vertices ×ˢ S.vertices).sup fun p ↦ latticeSeparation p.1 p.2

theorem NominatedArcSegment.all_vertices_inside {inside : Finset Vertex} {ω : Config}
    {a : CutStub inside} {x y : Vertex} (S : NominatedArcSegment ω a x y)
    (hx : x ∈ inside) (hy : y ∈ inside) : S.vertices ⊆ inside := by
  intro u hu
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
  have hd' : d ∈ (S.first :: S.middle) ++ [S.second] := List.mem_toFinset.mp hd
  have hlead : S.lead ≠ [] := by
    intro hz
    have h : (a.trace ω).head? = some a.dart := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp), a.trace_getElem]
      rfl
    rw [S.split, hz] at h
    have h := Option.some.inj h
    have hinside : S.first.tail ∈ inside := by
      rcases S.endpoints with hh | hh
      · simpa [hh.1] using hx
      · simpa [hh.1] using hy
    exact a.tail_outside (h ▸ hinside)
  have hdt : d ∈ a.trace ω := by
    rw [S.split]
    simpa [List.mem_append, or_assoc] using
      (Or.inr (Or.inl hd') : d ∈ S.lead ∨ d ∈ (S.first :: S.middle) ++ [S.second] ∨ d ∈ S.rest)
  have hne : d ≠ a.dart := by
    intro he
    obtain ⟨e, l, hl⟩ := List.exists_cons_of_ne_nil hlead
    have h : (a.trace ω).head? = some a.dart := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp), a.trace_getElem]
      rfl
    rw [S.split, hl] at h
    have heq : e = a.dart := Option.some.inj h
    have hnd := a.trace_bond_nodup ω
    rw [S.split, hl] at hnd
    simp only [List.cons_append, List.map_cons, List.nodup_cons, List.mem_map] at hnd
    apply hnd.1
    exact ⟨d, by simpa [List.mem_append, or_assoc] using
      (Or.inr (Or.inl hd') : d ∈ l ∨ d ∈ (S.first :: S.middle) ++ [S.second] ∨ d ∈ S.rest),
      congrArg Dart.bond (he.trans heq.symm)⟩
  obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hdt
  rw [a.trace_getElem] at hjd
  cases j with
  | zero => exact (hne hjd.symm).elim
  | succ j =>
    have hj' : j < a.exitIndex ω := by simpa using hj
    rw [← hjd, iterate_succ_apply', successor_tail]
    exact a.head_before_exitIndex ω hj'

theorem NominatedArcSegment.diameter_ge_separation {inside : Finset Vertex} {ω : Config}
    {a : CutStub inside} {x y : Vertex} (S : NominatedArcSegment ω a x y) :
    latticeSeparation x y ≤ S.diameter := by
  have hf : S.first.tail ∈ S.vertices := by simp [NominatedArcSegment.vertices]
  have hs : S.second.tail ∈ S.vertices := by simp [NominatedArcSegment.vertices]
  have hx : x ∈ S.vertices := by
    rcases S.endpoints with h | h
    · simpa [h.1] using hf
    · simpa [h.2] using hs
  have hy : y ∈ S.vertices := by
    rcases S.endpoints with h | h
    · simpa [h.2] using hs
    · simpa [h.1] using hf
  exact Finset.le_sup (f := fun p : Vertex × Vertex ↦ latticeSeparation p.1 p.2)
    (b := (x,y)) (Finset.mem_product.mpr ⟨hx,hy⟩)

theorem NominatedArcSegment.dyadic_scale {inside : Finset Vertex} {ω : Config}
    {a : CutStub inside} {x y c : Vertex} (S : NominatedArcSegment ω a x y)
    (hx : x ∈ inside) (hy : y ∈ inside) (ell A : ℕ)
    (hcut : inside ⊆ square c (8 * 2 ^ A)) (hsep : 2 ^ (ell - 1) ≤ latticeSeparation x y) :
    ∃ k ∈ Finset.Icc (ell - 1) (A + 5), 2 ^ k ≤ S.diameter ∧ S.diameter < 2 ^ (k + 1) := by
  have hlo := hsep.trans S.diameter_ge_separation
  have hpos : 0 < S.diameter := (by positivity : 0 < 2 ^ (ell - 1)).trans_le hlo
  have hhi : S.diameter ≤ 2 ^ (A + 4) := by
    apply Finset.sup_le
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    have he := separation_le_of_mem_square (hcut (S.all_vertices_inside hx hy h₁))
      (hcut (S.all_vertices_inside hx hy h₂))
    rw [pow_add]
    norm_num
    omega
  refine ⟨S.diameter.log2, Finset.mem_Icc.mpr ⟨(Nat.le_log2 hpos.ne').2 hlo, ?_⟩,
    Nat.log2_self_le hpos.ne', Nat.lt_log2_self⟩
  exact Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').2
    (hhi.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))))

private theorem latticeSeparation_triangle (x y z : Vertex) :
    latticeSeparation x z ≤ latticeSeparation x y + latticeSeparation y z := by
  apply max_le
  · rw [show z.1 - x.1 = (y.1 - x.1) + (z.1 - y.1) by ring]
    exact (Int.natAbs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [show z.2 - x.2 = (y.2 - x.2) + (z.2 - y.2) by ring]
    exact (Int.natAbs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- The separation scale of the actual centres loses at most one
dyadic level when the centre positions are replaced by their nominees. -/
theorem nominee_separation_of_tile_bin (anchor : Vertex) (i j x y : Vertex) (b ell : ℕ)
    (hell : b + 30 ≤ ell) (hsep : 2 ^ ell ≤ tileSeparation b i j)
    (hx : x ∈ square (tileCenter anchor b i) (2 ^ b))
    (hy : y ∈ square (tileCenter anchor b j) (2 ^ b)) :
    2 ^ (ell - 1) ≤ latticeSeparation x y := by
  let A := tileCenter anchor b i
  let B := tileCenter anchor b j
  have hA : latticeSeparation A x ≤ 2 ^ b := by
    simpa using separation_le_of_mem_square (c := A) (r := 0) (by simp) hx
  have hB : latticeSeparation y B ≤ 2 ^ b := by
    simpa using separation_le_of_mem_square (c := B) (s := 0) hy (by simp)
  have hT := (latticeSeparation_triangle A x B).trans
    (add_le_add hA ((latticeSeparation_triangle x y B).trans (add_le_add_right hB _)))
  have hAB : 2 ^ ell ≤ latticeSeparation A B := by rwa [tileSeparation_eq]
  have hhalf : (2 : ℕ)^ell = 2 ^ (ell - 1) * 2 := by
    conv_lhs => rw [show ell = (ell - 1) + 1 by omega, pow_succ]
  have hgap : (2 : ℕ)^b * 2 ≤ 2 ^ (ell - 1) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The exact collision event is covered by the physical segment scales
on exposure outcomes with nominations in their respective tiles. -/
theorem collisionEvent_subset_nominatedCollisionSlices {sites : Finset Vertex} {ι : Type*}
    (exterior : Config) (inside core : Finset Vertex) (hcore : core ⊆ inside)
    (anchor c : Vertex) (tile : ι → NominationTile) (idx : ι → Vertex) (i j : ι)
    (b ell A : ℕ) (hell : b + 30 ≤ ell) (hsep : 2 ^ ell ≤ tileSeparation b (idx i) (idx j))
    (hcut : inside ⊆ square c (8 * 2 ^ A))
    (hi : (tile i).sites ⊆ square (tileCenter anchor b (idx i)) (2 ^ b))
    (hj : (tile j).sites ⊆ square (tileCenter anchor b (idx j)) (2 ^ b)) :
    collisionEvent (sites := sites) exterior inside core i j ∩
      {z | (∀ x, z.2.1 i = some x → x ∈ (tile i).sites) ∧
        (∀ y, z.2.1 j = some y → y ∈ (tile j).sites)} ⊆
      ⋃ k ∈ Finset.Icc (ell - 1) (A + 5),
        nominatedCollisionSlice exterior inside core i j (fun ω a x y ↦
          ∃ S : NominatedArcSegment ω a x y, 2 ^ k ≤ S.diameter ∧ S.diameter < 2 ^ (k + 1))
          Set.univ := by
  rintro z ⟨⟨a, ha, ⟨x, hx, hxi, hxt⟩, ⟨y, hy, hyj, hyt⟩⟩, hnom₁, hnom₂⟩
  have hxy := nominee_separation_of_tile_bin anchor (idx i) (idx j) x y b ell hell hsep
    (hi (hnom₁ x hxi)) (hj (hnom₂ y hyj))
  have hne : x ≠ y := by
    intro h
    subst y
    simp [latticeSeparation] at hxy
  obtain ⟨S⟩ := exists_nominatedArcSegment _ a (hcore hx) (hcore hy) hne hxt hyt
  obtain ⟨k,hk,hlo,hhi⟩ := S.dyadic_scale (hcore hx) (hcore hy) ell A hcut hxy
  exact Set.mem_iUnion₂.mpr ⟨k,hk, trivial, x, hx, y, hy, hxi, hyj, a, ha, hxt, hyt, S, hlo, hhi⟩

/-- The physical collision estimate sums the true segment-scale slice
masses. The discarded outcomes form an actual exposure-law null set. -/
theorem collisionEvent_measureReal_le_nominatedCollisionSlices {sites : Finset Vertex}
    {ι : Type*} [Fintype ι] (exterior : Config) (inside core : Finset Vertex)
    (hcore : core ⊆ inside) (anchor c : Vertex) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (idx : ι → Vertex) (i j : ι) (b ell A : ℕ) (hell : b + 30 ≤ ell)
    (hsep : 2 ^ ell ≤ tileSeparation b (idx i) (idx j))
    (hcut : inside ⊆ square c (8 * 2 ^ A))
    (hi : (tile i).sites ⊆ square (tileCenter anchor b (idx i)) (2 ^ b))
    (hj : (tile j).sites ⊆ square (tileCenter anchor b (idx j)) (2 ^ b)) :
    let μ := finiteExposureLaw sites exterior tile q hq mass hcap
    μ.real (collisionEvent exterior inside core i j) ≤
      ∑ k ∈ Finset.Icc (ell - 1) (A + 5),
        μ.real (nominatedCollisionSlice exterior inside core i j (fun ω a x y ↦
          ∃ S : NominatedArcSegment ω a x y, 2 ^ k ≤ S.diameter ∧ S.diameter < 2 ^ (k + 1))
          Set.univ) := by
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let C := collisionEvent (sites := sites) exterior inside core i j
  let G : Set (ExposureOutcome ι sites) :=
    {z | (∀ x, z.2.1 i = some x → x ∈ (tile i).sites) ∧
      (∀ y, z.2.1 j = some y → y ∈ (tile j).sites)}
  let E (k : ℕ) := nominatedCollisionSlice (sites := sites) exterior inside core i j
    (fun ω a x y ↦ ∃ S : NominatedArcSegment ω a x y,
      2 ^ k ≤ S.diameter ∧ S.diameter < 2 ^ (k + 1)) Set.univ
  have hG : μ Gᶜ = 0 := by
    exact (ae_iff.mp ((ae_nomination_mem_tile exterior tile q hq mass hcap i).and
      (ae_nomination_mem_tile exterior tile q hq mass hcap j)))
  change μ.real C ≤ ∑ k ∈ _, μ.real (E k)
  calc
    _ = μ.real (C ∩ G) := by rw [measureReal_def, measureReal_def, measure_inter_conull hG]
    _ ≤ μ.real (⋃ k ∈ Finset.Icc (ell - 1) (A + 5), E k) :=
      measureReal_mono
        (collisionEvent_subset_nominatedCollisionSlices exterior inside core hcore anchor c
          tile idx i j b ell A hell hsep hcut hi hj) (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le _ _

/-- The second moment of the independently thinned physical
nominations follows from the exact per-segment-scale comparisons. -/
theorem finiteExposure_terminalMoment_integral_le_of_nominatedSlices {sites tiles : Finset Vertex}
    (exterior : Config) (inside core : Finset Vertex) (hcore : core ⊆ inside)
    (anchor c : Vertex) (tile : tiles → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (p : Set.Icc (0 : ℝ) 1) {b a : ℕ} (hba : b ≤ a)
    (hgrid : tiles ⊆ square 0 (2 ^ (a - b))) (hcut : inside ⊆ square c (8 * 2 ^ a))
    (htiles : ∀ i, (tile i).sites ⊆ square (tileCenter anchor b i) (2 ^ b))
    {U B L : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hback : BackwardPackingBound q hq B)
    (hthin : (p : ℝ) * ((2 : ℝ) ^ a / 2 ^ b)^2 ≤ U * κ q hq a)
    (hslice : ∀ i j : tiles, ∀ l, b + 30 ≤ l → l ≤ a + 5 →
      2 ^ l ≤ tileSeparation b i j → tileSeparation b i j < 2 ^ (l + 1) →
      ∀ k ∈ Finset.Icc (l - 1) (a + 5),
        (finiteExposureLaw sites exterior tile q hq mass hcap).real
          (nominatedCollisionSlice exterior inside core i j (fun ω T x y ↦
            ∃ S : NominatedArcSegment ω T x y, 2 ^ k ≤ S.diameter ∧ S.diameter < 2 ^ (k + 1))
            Set.univ) ≤ L / κ q hq k) :
    (∫ z, terminalMoment exterior inside core z
      ∂((finiteExposureLaw sites exterior tile q hq mass hcap).prod (thinningLaw tiles p))) ≤
      18 * (25 * (2 : ℝ)^58 * U + 1600 * (L * (2892 + 5120 * B)) * U^2) *
        κ q hq a := by
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  refine terminalMoment_integral_le_kappa μ p exterior hcore q hq hba hgrid hU hB hL hback hthin ?_
  intro i j l h₁ h₂ h₃ h₄
  refine (collisionEvent_measureReal_le_nominatedCollisionSlices exterior inside core hcore
    anchor c tile q hq mass hcap Subtype.val i j b l a h₁ h₃ hcut (htiles i) (htiles j)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk ↦ by simpa [div_eq_mul_inv] using hslice i j l h₁ h₂ h₃ h₄ k hk

end Lorentz.ArmCollisionSums
