module

public import Lorentz.ForwardPacking
public import Lorentz.SeedPackingMean
public import Lorentz.ScaleComparison

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory Lorentz.ForwardPacking Lorentz.CenteredMean
open scoped BigOperators

/-- The smaller-span packing in the same window as the canonical scale. -/
noncomputable def seedSmallPacking (ω : Config) (u : ℕ) : ℕ :=
  packingNumber ω (square 0 (8 * 2^u + 1)) (squarePoints 0 (8 * 2^u + 1)) ((2 : ℝ)^u / 16)

private theorem vertex_in_window_of_support {W : Finset Vertex} {l p : List Dart}
    (hw : ∀ d ∈ l, d ∈ windowDarts W) (hs : TraceSegment.support p ⊆ TraceSegment.support l)
    {d : Dart} (hd : d ∈ p) : d.tail ∈ W := by
  have hm := hs (List.mem_toFinset.mpr (List.mem_map_of_mem hd))
  obtain ⟨e, he, hde⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  obtain ⟨h₁, h₂⟩ := (mem_windowDarts _ _).mp (hw e he)
  rcases (Dart.bond_eq_iff d e).mp hde.symm with rfl | hr
  · exact h₁
  · rw [hr]
    exact h₂

/-- The smaller-span packing is covered by translated local packings at the
fixed offset of five scales. Each input contributes one directed depth piece. -/
theorem seedSmallPacking_le_grid (ω : Config) (u D : ℕ) (hu : 5 ≤ u) (hD : D = 32) :
    seedSmallPacking ω u ≤ ∑ j : DyadicGrid D,
      packingNumber ω (square (dyadicCenter (2^(u-5)) D j) (2 * 2^(u-5) + 1))
        (squarePoints (dyadicCenter (2^(u-5)) D j) (2 * 2^(u-5))) ((2 : ℝ)^(u-5)) := by
  classical
  let r : ℕ := 2^(u-5)
  have hr : 0 < r := by positivity
  have hscale : r * D = (2 : ℕ)^u := by
    rw [hD]
    change (2 : ℕ)^(u-5) * 2^5 = 2^u
    rw [← pow_add, Nat.sub_add_cancel hu]
  have hscale' : (r : ℝ) * 32 = (2 : ℝ)^u := by
    have hs32 : r * 32 = (2 : ℕ)^u := hD ▸ hscale
    exact_mod_cast hs32
  have hr' : (r : ℝ) = (2 : ℝ)^(u-5) := by simp [r]
  let W := square 0 (8 * 2^u + 1)
  let region := squarePoints 0 (8 * 2^u + 1)
  obtain ⟨S, hS, hcard⟩ := exists_packingFamily_card ω W region ((2 : ℝ)^u / 16)
  have hwit (i : S) := hS.2 i.val i.property
  choose l hwin hadm heq using hwit
  have hp (i : S) := exists_oriented_depth ω (hadm i) 1 r (by simpa using hr)
    (by push_cast; linarith only [hscale'])
  choose p start axis hfirst hf hnd hsub hdepth using hp
  have hcover (i : S) (d : Dart) (hd : d ∈ p i) : ∃ j : DyadicGrid D,
      j ∈ Finset.univ ∧ d.tail ∈ square (dyadicCenter r D j) r := by
    have h := vertex_in_window_of_support (hwin i) (hsub i) hd
    obtain ⟨j, hj⟩ := dyadic_grid_covers r D hr (by omega)
      (by simpa only [hscale, W] using h)
    exact ⟨j, Finset.mem_univ _, hj⟩
  have hdis (i j : S) (hne : i ≠ j) :
      Disjoint (TraceSegment.support (p i)) (TraceSegment.support (p j)) := by
    apply Disjoint.mono (hsub i) (hsub j)
    rw [heq i, heq j]
    exact hS.1 i.property j.property (fun hh ↦ hne (Subtype.ext hh))
  have h := forwardPackingCover_of_depth ω (Finset.univ : Finset S) (Finset.univ : Finset (DyadicGrid D))
    p start axis 1 r r hr (dyadicCenter r D) (fun i _ ↦ hcover i) (fun i _ ↦ hfirst i)
    (fun i _ ↦ hf i) (fun i _ ↦ hnd i) (fun i _ j _ ↦ hdis i j) (fun i _ ↦ hdepth i)
  rw [Finset.card_univ, Fintype.card_coe, hcard, Nat.mul_one, ← two_mul] at h
  simpa only [seedSmallPacking, hr', r, W, region] using h

/-- The mean cost of the smaller-span packing before comparing its
covering scale with any larger packing mean. -/
theorem mean_seedSmallPacking_le_smaller (q : ℝ) (hq : 0 < q ∧ q < 1)
    (u D : ℕ) (hu : 5 ≤ u) (hD : D = 32) :
    (∫ ω, (seedSmallPacking ω u : ℝ) ∂iidLaw q hq) ≤ 369664 * κ q hq (u-5) := by
  classical
  let w := u-5
  let c := dyadicCenter (2^w) D
  let P (j : DyadicGrid D) (ω : Config) : ℝ :=
    packingNumber ω (square (c j) (2 * 2^w + 1)) (squarePoints (c j) (2 * 2^w)) (2^w)
  have hP (j : DyadicGrid D) : Integrable (P j) (iidLaw q hq) :=
    integrable_squarePacking _ _ _ _
  have hsmall : Integrable (fun ω ↦ (seedSmallPacking ω u : ℝ)) (iidLaw q hq) :=
    integrable_packingNumber _ _ _ _
  have hle (ω : Config) : (seedSmallPacking ω u : ℝ) ≤ ∑ j, P j ω := by
    have hb := Nat.cast_le (α := ℝ) |>.mpr (seedSmallPacking_le_grid ω u D hu hD)
    simpa only [Nat.cast_sum, P, c, w] using hb
  have hs := integral_mono hsmall (integrable_finsetSum Finset.univ (fun j _ ↦ hP j)) hle
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hP j)] at hs
  have hsum : (∑ j, ∫ ω, P j ω ∂iidLaw q hq) ≤
      ((Fintype.card (DyadicGrid D) : ℕ) : ℝ) * (κ q hq w) := by
    simpa only [nsmul_eq_mul, Finset.card_univ] using
      Finset.sum_le_card_nsmul (Finset.univ : Finset (DyadicGrid D))
        (fun j ↦ ∫ ω, P j ω ∂iidLaw q hq) (κ q hq w)
        (fun j _ ↦ mean_smallPacking_le_kappa q hq w (c j))
  have hcard : Fintype.card (DyadicGrid D) = 369664 := by
    norm_num [DyadicGrid, Fintype.card_prod, hD]
  rw [hcard] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  exact hs.trans (by nlinarith only [hsum])

/-- The smaller-span mean costs a fixed multiple of the canonical mean at
an exponent-one regular index. -/
theorem mean_seedSmallPacking_le_grid (q : ℝ) (hq : 0 < q ∧ q < 1) (u D : ℕ)
    (hu : 5 ≤ u) (hreg : RegularOne (κ q hq) u) (hD : D = 32) :
    (∫ ω, (seedSmallPacking ω u : ℝ) ∂iidLaw q hq) ≤ 11829248 * κ q hq u := by
  let w := u-5
  have hκw : κ q hq w ≤ 32 * κ q hq u := by
    have h := hreg w (Nat.sub_le _ _)
    have hpow : (2 : ℝ)^u = 2^w * 32 := by
      calc
        (2 : ℝ)^u = 2^((u-5)+5) := by rw [Nat.sub_add_cancel hu]
        _ = 2^w * 32 := by rw [pow_add]; norm_num [w]
    rw [hpow, mul_assoc] at h
    exact (mul_le_mul_iff_right₀ (show 0 < (2 : ℝ)^w by positivity)).mp h
  have h := (mean_seedSmallPacking_le_smaller q hq u D hu hD).trans
    (mul_le_mul_of_nonneg_left hκw (by norm_num : (0 : ℝ) ≤ 369664))
  exact h.trans_eq (by ring)

theorem mean_seedSmallPacking_le (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ)
    (hu : 5 ≤ u) (hreg : RegularOne (κ q hq) u) :
    (∫ ω, (seedSmallPacking ω u : ℝ) ∂iidLaw q hq) ≤ 11829248 * κ q hq u :=
  mean_seedSmallPacking_le_grid q hq u 32 hu hreg rfl

/-- A fixed number of charges per nonelongated interval suffices to absorb
the expected smaller-span packing. -/
def regularSeedPieces : ℕ := 47316992

/-- This constant gives enough disjoint first-hit levels for the charge. -/
noncomputable def regularSeedDelta : ℝ := 1 / (10000 * (regularSeedPieces + 1 : ℕ))

noncomputable def regularSeedMesh (u : ℕ) : ℝ := 3 / (4 * (2 : ℝ)^u)

/-- At all sufficiently fine exponent-one regular scales, a fixed finite
family contains a seed rectangle with mean at least a positive constant
times the actual canonical iid packing statistic. -/
theorem exists_regular_seed_crossing_mean :
    ∃ T : Finset (seedDomain regularSeedDelta),
      ∀ (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ), 5 ≤ u →
        1 / (2 : ℝ)^u ≤ regularSeedDelta → RegularOne (κ q hq) u → 4 ≤ κ q hq u →
        ∃ a ∈ T,
          (1 + regularSeedDelta/2) * (seedHeight a.val + 4 * (regularSeedDelta/128)) ≤
            seedWidth a.val - 4 * (regularSeedDelta/128) ∧
          (κ q hq u / 2) / T.card ≤
            ∫ ω, ((seedCrossings (square 0 (64 * 2^u)) (Vertex.toPoint 0)
              (regularSeedMesh u) (regularSeedDelta/128) a.val ω).card : ℝ) ∂iidLaw q hq := by
  have hδ : 0 < regularSeedDelta := by norm_num [regularSeedDelta, regularSeedPieces]
  have hδ' : regularSeedDelta ≤ 1/10000 := by norm_num [regularSeedDelta, regularSeedPieces]
  have hm : 0 < regularSeedPieces := by norm_num [regularSeedPieces]
  have hcount : (999/1000 : ℝ) + 4 * (regularSeedPieces : ℝ) * regularSeedDelta ≤ 1 := by
    norm_num [regularSeedDelta, regularSeedPieces]
  obtain ⟨T, hT⟩ := exists_seed_crossing_mean_of_squarePacking_at regularSeedDelta hδ hδ'
    regularSeedPieces hm hcount
  refine ⟨T, ?_⟩
  intro q hq u hu hmesh hreg hk
  let r : ℕ := 2^u
  have hr : 0 < r := by positivity
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hcast : (r : ℝ) = (2 : ℝ)^u := by simp [r]
  have hrmesh : 0 < regularSeedMesh u := by unfold regularSeedMesh; positivity
  have hmesh4 : regularSeedMesh u ≤ 1/4 := by
    have hinv : (1 : ℝ) / r ≤ 1/10000 := by rw [hcast]; exact hmesh.trans hδ'
    have hm : regularSeedMesh u ≤ 1 / (r : ℝ) := by
      rw [regularSeedMesh, ← hcast]
      apply (div_le_iff₀ (show 0 < 4 * (r : ℝ) by positivity)).mpr
      rw [mul_comm (4 : ℝ), ← mul_assoc, one_div, inv_mul_cancel₀ hr'.ne']
      norm_num
    exact hm.trans (hinv.trans (by norm_num))
  have hunit : (3/4 : ℝ) ≤ regularSeedMesh u * r := by
    rw [regularSeedMesh, ← hcast, div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < 4 * (r : ℝ) by positivity)).mpr
    nlinarith
  have hbox : regularSeedMesh u * ((8*r+1 : ℕ) : ℝ) ≤ 8 := by
    push_cast
    rw [regularSeedMesh, ← hcast, div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 4 * (r : ℝ) by positivity)).mpr
    linarith
  have hB := mean_seedSmallPacking_le q hq u hu hreg
  have hgap : κ q hq u / 2 + (∫ ω, (seedSmallPacking ω u : ℝ) ∂iidLaw q hq) / regularSeedPieces ≤
      ∫ ω, (scalePacking ω u : ℝ) ∂iidLaw q hq := by
    have hA : (∫ ω, (scalePacking ω u : ℝ) ∂iidLaw q hq) = κ q hq u - 1 := by unfold κ; ring
    rw [hA]
    norm_num [regularSeedPieces]
    linarith only [hB, hk]
  have hwin : square 0 (8*r+1) ⊆ square 0 (64*r) := square_mono 0 (by omega)
  exact hT (iidLaw q hq) 0 (8*r) r hr (hcast.symm ▸ hmesh) (regularSeedMesh u)
    hrmesh hmesh4 hunit hbox _ hwin _ (by linarith) (by
      simpa only [seedSmallPacking, scalePacking, hcast, r] using hgap)


/-- At a fixed fine regular scale, the selected actual seed also has an
exponential lower tail with exponent proportional to the canonical mean. -/
theorem exists_regular_seed_crossing_lower_tail :
    ∃ T : Finset (seedDomain regularSeedDelta),
      ∀ (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ), 5 ≤ u →
        1 / (2 : ℝ)^u ≤ regularSeedDelta → RegularOne (κ q hq) u → 4 ≤ κ q hq u →
        ∃ a ∈ T,
          (1 + regularSeedDelta/2) * (seedHeight a.val + 4 * (regularSeedDelta/128)) ≤
            seedWidth a.val - 4 * (regularSeedDelta/128) ∧
          let K := (κ q hq u / 2) / T.card
          (iidLaw q hq).real {ω | ((seedCrossings (square 0 (64 * 2^u)) (Vertex.toPoint 0)
            (regularSeedMesh u) (regularSeedDelta/128) a.val ω).card : ℝ) ≤ K / 2} ≤
            Real.exp (-K / 1536) := by
  obtain ⟨T, hT⟩ := exists_regular_seed_crossing_mean
  refine ⟨T, ?_⟩
  intro q hq u hu hmesh hreg hk
  obtain ⟨a, ha, hshape, hmean⟩ := hT q hq u hu hmesh hreg hk
  refine ⟨a, ha, hshape, ?_⟩
  let W := square 0 (64 * 2^u)
  let cut := seedCut W (Vertex.toPoint 0) (regularSeedMesh u) (regularSeedDelta/128) a.val
  let test := SeedGateCrossing (Vertex.toPoint 0) (regularSeedMesh u) (regularSeedDelta/128) a.val
  have hsub : cut ⊆ W := fun _ h ↦ (Finset.mem_filter.mp h).1
  exact LocalCounts.windowCount_lower_tail_half_scale (sites := W)
    (fun _ : CutStub cut ↦ ()) (fun _ ↦ cut) id (fun _ ↦ test)
    (fun _ ↦ hsub) (fun u v hne ↦ (hne (Subsingleton.elim u v)).elim)
    (fun _ _ h ↦ LocalCounts.stub_eq_of_dart_eq h) q hq ((κ q hq u / 2) / T.card) hmean


/-- The ambient finite enumeration window contains the entire lattice seed
rectangle. Its boundary stubs therefore use only the specified rectangle cuts. -/
theorem mem_regular_seedCut_iff (u : ℕ) (a : seedDomain regularSeedDelta) (v : Vertex) :
    v ∈ seedCut (square 0 (64 * 2^u)) (Vertex.toPoint 0)
      (regularSeedMesh u) (regularSeedDelta/128) a.val ↔
      let p := seedLatticePoint (Vertex.toPoint 0) (regularSeedMesh u) v
      a.val.2.1.1 + 2 * (regularSeedDelta/128) < seedLong a.val p ∧
        seedLong a.val p < a.val.2.1.2 - 2 * (regularSeedDelta/128) ∧
        a.val.2.2.1 - 2 * (regularSeedDelta/128) < seedShort a.val p ∧
        seedShort a.val p < a.val.2.2.2 + 2 * (regularSeedDelta/128) := by
  classical
  let p := seedLatticePoint (Vertex.toPoint 0) (regularSeedMesh u) v
  let ε := regularSeedDelta/128
  simp only [seedCut, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  change a.val.2.1.1 + 2 * ε < seedLong a.val p ∧
    seedLong a.val p < a.val.2.1.2 - 2 * ε ∧
    a.val.2.2.1 - 2 * ε < seedShort a.val p ∧
    seedShort a.val p < a.val.2.2.2 + 2 * ε at h
  have hε₀ : 0 ≤ ε := by norm_num [ε, regularSeedDelta, regularSeedPieces]
  have hε : ε ≤ 1/2 := by norm_num [ε, regularSeedDelta, regularSeedPieces]
  have hb := a.property.1
  have hlo : (-16 : ℝ) ≤ a.val.2.1.1 := hb.1.2.1.1
  have hhi : a.val.2.1.2 ≤ (16 : ℝ) := hb.2.2.1.2
  have hslo : (-16 : ℝ) ≤ a.val.2.2.1 := hb.1.2.2.1
  have hshi : a.val.2.2.2 ≤ (16 : ℝ) := hb.2.2.2.2
  have hL : |seedLong a.val p| ≤ 17 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩
  have hS : |seedShort a.val p| ≤ 17 := abs_le.mpr ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have h₁ : |a.val.1.1| ≤ 1 := abs_le.mpr ⟨hb.1.1.1, hb.2.1.1⟩
  have h₂ : |a.val.1.2| ≤ 1 := abs_le.mpr ⟨hb.1.1.2, hb.2.1.2⟩
  have hu₁ := a.property.2.1
  have hx : p.1 = a.val.1.1 * seedLong a.val p - a.val.1.2 * seedShort a.val p := by
    unfold seedLong seedShort
    linear_combination -p.1 * hu₁
  have hy : p.2 = a.val.1.2 * seedLong a.val p + a.val.1.1 * seedShort a.val p := by
    unfold seedLong seedShort
    linear_combination -p.2 * hu₁
  have hx' : |p.1| ≤ 34 := by
    rw [hx]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul h₁ hL (abs_nonneg (seedLong a.val p)) zero_le_one,
      mul_le_mul h₂ hS (abs_nonneg (seedShort a.val p)) zero_le_one]
  have hy' : |p.2| ≤ 34 := by
    rw [hy]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul h₂ hL (abs_nonneg (seedLong a.val p)) zero_le_one,
      mul_le_mul h₁ hS (abs_nonneg (seedShort a.val p)) zero_le_one]
  have hm : 0 < regularSeedMesh u := by unfold regularSeedMesh; positivity
  have hprod (x : ℝ) (hh : regularSeedMesh u * |x| ≤ 34) :
      |x| ≤ 64 * (2 : ℝ)^u := by
    rw [regularSeedMesh, div_mul_eq_mul_div] at hh
    have hbound := (div_le_iff₀ (show 0 < 4 * (2 : ℝ)^u by positivity)).mp hh
    nlinarith only [hbound, (show 0 ≤ (2 : ℝ)^u by positivity)]
  have hX : |(v.1 : ℝ)| ≤ 64 * (2 : ℝ)^u := by
    apply hprod
    simpa [p, seedLatticePoint, Vertex.toPoint, abs_mul, abs_of_pos hm] using hx'
  have hY : |(v.2 : ℝ)| ≤ 64 * (2 : ℝ)^u := by
    apply hprod
    simpa [p, seedLatticePoint, Vertex.toPoint, abs_mul, abs_of_pos hm] using hy'
  simp only [mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]
  exact ⟨by exact_mod_cast (abs_le.mp hX).1, by exact_mod_cast (abs_le.mp hX).2,
    by exact_mod_cast (abs_le.mp hY).1, by exact_mod_cast (abs_le.mp hY).2⟩

end Lorentz.Geometry
