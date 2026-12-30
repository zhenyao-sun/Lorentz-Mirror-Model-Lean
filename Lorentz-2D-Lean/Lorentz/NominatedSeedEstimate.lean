module

public import Lorentz.NominatedSeedStrips
public import Lorentz.NominatedScaleConsequences

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry Exposure MeasureTheory
open scoped ENNReal Classical

theorem nominated_tile_longCount_fill_mean_eq {sites : Finset Vertex}
    (Q : NominationSquare) (exterior : Config) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hSites : Q.rectangle.vertices ⊆ sites) :
    (∫ f, (Q.longCount (fill sites exterior f) : ℝ) ∂((iidLaw q hq).map sites.restrict)) =
      ∫ ω, (Q.longCount ω : ℝ) ∂iidLaw q hq := by
  rw [integral_map (Finset.measurable_restrict sites).aemeasurable
    (measurable_of_finite fun f : sites → Pairing ↦
      (Q.longCount (fill sites exterior f) : ℝ)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with ω
  unfold NominationSquare.longCount NominationSquare.longInward
  congr 1
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z _
  rw [z.trace_eq_of_agree (ω := fill sites exterior (sites.restrict ω)) (ω' := ω) (fun x hx ↦ by simp [fill, hSites hx])]

/-- The exact axial strip count has the physical iid lower tail on
the sampled filling, before reading any nomination. -/
theorem nominatedSeedCrossings_lower_tail_of_mean {sites : Finset Vertex}
    (axis : Axis) (a : Vertex) (b k : ℕ) (exterior : Config) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hSites : nominatedSeedStrip axis a b ⊆ sites)
    (hMean : 2 * (k : ℝ) ≤
      ∫ ω, ((nominatedSeedCrossings axis a b ω).card : ℝ) ∂iidLaw q hq) :
    ((iidLaw q hq).map sites.restrict).real
      {f | (nominatedSeedCrossings axis a b (fill sites exterior f)).card < k} ≤
      Real.exp (-(k : ℝ) / 768) := by
  classical
  let cut := nominatedSeedStrip axis a b
  let test := nominatedSeedStripGate axis a b
  let μ := iidLaw q hq
  let C := LocalCounts.orientedWindowCount cut test
  let E : Set (sites → Pairing) := {f | (nominatedSeedCrossings axis a b (fill sites exterior f)).card < k}
  have he : sites.restrict ⁻¹' E = {ω | C ω < k} := by
    ext ω
    change (nominatedSeedCrossings axis a b (fill sites exterior (sites.restrict ω))).card < k ↔ _
    have h' : nominatedSeedCrossings axis a b (fill sites exterior (sites.restrict ω)) =
        nominatedSeedCrossings axis a b ω := by
      apply Finset.filter_congr
      intro z _
      rw [z.trace_eq_of_agree (ω := fill sites exterior (sites.restrict ω)) (ω' := ω) (fun v hv ↦ by simp [fill, hSites hv])]
    rw [h', nominatedSeedCrossings_card_eq]
    rfl
  have hMean' : 2 * (k : ℝ) ≤ ∫ ω, (C ω : ℝ) ∂μ := by
    simpa only [nominatedSeedCrossings_card_eq] using hMean
  have hTail := LocalCounts.windowCount_lower_tail_half_scale (sites := cut)
    (fun _ : CutStub cut ↦ ()) (fun _ ↦ cut) id (fun _ ↦ test)
    (fun _ ↦ Finset.Subset.refl _) (fun u v hn ↦ (hn (Subsingleton.elim u v)).elim)
    (fun _ _ h ↦ LocalCounts.stub_eq_of_dart_eq h) q hq (2*(k:ℝ)) hMean'
  have hSub : {ω | C ω < k} ⊆ {ω | (C ω : ℝ) ≤ (2 * (k : ℝ))/2} := by
    intro ω hw
    have hh : (C ω : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt hw)
    change (C ω : ℝ) ≤ _
    linarith
  change (μ.map sites.restrict).real E ≤ _
  rw [measureReal_def, Measure.map_apply (Finset.measurable_restrict sites) E.to_countable.measurableSet,
    he, ← measureReal_def]
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans (by convert hTail using 1; ring_nf)

/-- The joint exact axial strip supply and the actual tile cap give
a positive initial four-arm probability in the square nomination law. -/
theorem squareExposure_initial_arm_probability_of_strip_tails
    {ι : Type*} [Fintype ι] {sites : Finset Vertex} (exterior : Config)
    (tile : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (b : ℕ) (hb : 10 ≤ b)
    (η C : ℝ) (hη : 0 ≤ η) (hcap : ∀ i, (cap i : ℝ) ≤ C * κ q hq b)
    (hsmall : (4 * C^2) * η ≤ 1 / 2) (i : ι) (a : Vertex)
    (hTile : tile i = centredNominationSquare a (2 ^ (b - 1)) (by positivity))
    (hSites : (tile i).rectangle.vertices ⊆ sites)
    (B : ℝ) (hBack : BackwardPackingBound q hq B) (hCap : 0 < cap i)
    (H V : ℕ) (pH pV pCap ρ : ℝ) (hρ : 0 ≤ ρ)
    (hH : ((iidLaw q hq).map sites.restrict).real
      {f | (nominatedSeedCrossings .horizontal a b (fill sites exterior f)).card < H} ≤ pH)
    (hV : ((iidLaw q hq).map sites.restrict).real
      {f | (nominatedSeedCrossings .vertical a b (fill sites exterior f)).card < V} ≤ pV)
    (hCount : ρ * κ q hq b ^ 2 ≤ ((H * V : ℕ) : ℝ))
    (hMeanCap : (2 * (Fintype.card (ForwardPacking.DyadicGrid 1) : ℝ) * (16 * B)) *
      κ q hq b ≤ (2 * cap i : ℝ) * pCap) :
    (1 - (pH + pV + pCap)) * (ρ * (η * min (1 - q) (q / 2))) ≤
      (squareExposureLaw sites exterior tile cap q hq b η C hη hcap hsmall).real
        (armEvent exterior i (b + 10)) := by
  let hor (f : sites → Pairing) := (nominatedSeedCrossings .horizontal a b
    (fill sites exterior f)).card
  let ver (f : sites → Pairing) := (nominatedSeedCrossings .vertical a b
    (fill sites exterior f)).card
  let seed : Set (sites → Pairing) := {f | H ≤ hor f ∧ V ≤ ver f ∧
    (tile i).longCount (fill sites exterior f) ≤ 2 * cap i}
  have hMean : (∫ f, ((tile i).longCount (fill sites exterior f) : ℝ)
      ∂((iidLaw q hq).map sites.restrict)) ≤ (2 * cap i : ℝ) * pCap := by
    rw [nominated_tile_longCount_fill_mean_eq (tile i) exterior q hq hSites, hTile]
    exact (centredNominationSquare_longCount_mean q hq B hBack a b (by omega)).trans hMeanCap
  refine squareExposure_armEvent_probability_ge_of_quadratic_choices exterior tile cap q hq b η C
    hη hcap hsmall i (b + 10) (H * V) seed (1 - (pH + pV + pCap)) ρ hρ
    (zero_lt_one.trans_le (one_le_κ q hq b))
    (physicalSeed_measureReal_ge_of_crossing_tails exterior q hq (tile i) (cap i) H V hCap
      hor ver pH pV pCap hH hV hMean) hCount ?_
  rintro f ⟨hh,hv,hc⟩
  rw [hTile] at hc ⊢
  exact (Nat.mul_le_mul hh hv).trans (nominated_seed_choices_of_strip_counts a b (cap i)
    hb (fill sites exterior f) hc)

/-- The two exact seed strip means yield a uniform positive
probability of an actual four-arm nomination. The thresholds are
explicit and the long-count mean is charged to the physical tile cap. -/
theorem squareExposure_initial_arm_probability_of_strip_means
    {ι : Type*} [Fintype ι] {sites : Finset Vertex} (exterior : Config)
    (tile : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (b : ℕ) (hb : 10 ≤ b)
    (η C : ℝ) (hη : 0 ≤ η) (hcap : ∀ i, (cap i : ℝ) ≤ C * κ q hq b)
    (hsmall : (4 * C^2) * η ≤ 1 / 2) (i : ι) (a : Vertex)
    (hTile : tile i = centredNominationSquare a (2 ^ (b - 1)) (by positivity))
    (hSites : square a (2 ^ (b + 12)) ⊆ sites)
    (B γ : ℝ) (hBack : BackwardPackingBound q hq B) (hCap : 0 < cap i)
    (hγ : 0 < γ) (hLarge : 12288 ≤ γ * κ q hq b)
    (hMeans : ∀ axis : Axis, γ * κ q hq b ≤
      ∫ ω, ((nominatedSeedCrossings axis a b ω).card : ℝ) ∂iidLaw q hq)
    (hMeanCap : (2 * (Fintype.card (ForwardPacking.DyadicGrid 1) : ℝ) * (16 * B)) *
      κ q hq b ≤ (2 * cap i : ℝ) * (1/4)) :
    γ^2 / 32 * (η * min (1 - q) (q / 2)) ≤
      (squareExposureLaw sites exterior tile cap q hq b η C hη hcap hsmall).real
        (armEvent exterior i (b + 10)) := by
  let K := κ q hq b
  let m := ⌊γ*K/2⌋₊
  have hK : 0 < K := zero_lt_one.trans_le (one_le_κ q hq b)
  have hm : (m : ℝ) ≤ γ*K/2 := Nat.floor_le (by positivity)
  have hm₀ : (6144 : ℕ) ≤ m := Nat.le_floor (by
    change (6144 : ℝ) ≤ γ*K/2
    linarith)
  have hProb (axis : Axis) : ((iidLaw q hq).map sites.restrict).real
      {f | (nominatedSeedCrossings axis a b (fill sites exterior f)).card < m} ≤ 1/8 := by
    have hTail := nominatedSeedCrossings_lower_tail_of_mean axis a b m exterior q hq
      ((nominatedSeedStrip_subset axis a b).trans hSites) (by linarith [hMeans axis])
    apply hTail.trans
    have he : Real.exp (-(m : ℝ) / 768) ≤ Real.exp (-8) := by
      apply Real.exp_le_exp.mpr
      have h : (6144 : ℝ) ≤ m := by exact_mod_cast hm₀
      linarith
    apply he.trans
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (8 : ℝ)]
  have hCount : (γ^2 / 16) * K^2 ≤ ((m * m : ℕ) : ℝ) := by
    have h : γ*K/4 ≤ (m : ℝ) := by linarith [Nat.lt_floor_add_one (γ*K/2)]
    have hh := mul_le_mul h h (by positivity : 0 ≤ γ*K/4) (Nat.cast_nonneg m)
    push_cast
    convert hh using 1
    ring
  have ht : (tile i).rectangle.vertices ⊆ sites := by
    rw [hTile]
    exact (centredNominationSquare_vertices_subset a _ _).trans
      ((square_mono _ (Nat.pow_le_pow_right (by decide) (by omega))).trans hSites)
  have h := squareExposure_initial_arm_probability_of_strip_tails exterior tile cap q hq b hb η C hη
    hcap hsmall i a hTile ht B hBack hCap m m (1/8) (1/8) (1/4) (γ^2/16) (by positivity)
    (hProb .horizontal) (hProb .vertical) hCount hMeanCap
  convert h using 1
  ring

/-- A common integer cap and a positive nomination parameter for the
actual seed tiles. The same cap covers every lattice placement. -/
theorem exists_centred_nomination_seed_cap
    (q : ℝ) (hq : 0 < q ∧ q < 1) (B : ℝ) (hB : 0 < B) :
    ∃ (cap : ℕ → ℕ) (C η : ℝ), 0 < C ∧ 0 < η ∧ (4*C^2)*η ≤ 1/2 ∧
      ∀ b, 4 ≤ b → 0 < cap b ∧ (cap b : ℝ) ≤ C * κ q hq b ∧
        (2 * (Fintype.card (ForwardPacking.DyadicGrid 1) : ℝ) * (16 * B)) * κ q hq b ≤
          (2 * cap b : ℝ) * (1/4) := by
  let F := 2 * (Fintype.card (ForwardPacking.DyadicGrid 1) : ℝ) * (16 * B)
  have hF : 0 < F := by
    have hcard : 0 < Fintype.card (ForwardPacking.DyadicGrid 1) := Fintype.card_pos
    dsimp [F]
    positivity
  let C := 2 * F + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let η := 1 / (8 * C^2)
  let cap (b : ℕ) := ⌈2 * F * κ q hq b⌉₊
  have hsmall : (4*C^2)*η ≤ 1/2 := by
    dsimp [η]
    have he : (4*C^2)*(1/(8*C^2)) = 1/2 := by field_simp; norm_num
    exact he.le
  refine ⟨cap, C, η, hC, by dsimp [η]; positivity, hsmall, ?_⟩
  intro b hb
  have hK := one_le_κ q hq b
  have hp : 0 < κ q hq b := zero_lt_one.trans_le hK
  have hLower : 2 * F * κ q hq b ≤ (cap b : ℝ) := Nat.le_ceil _
  have hUpper : (cap b : ℝ) ≤ 2 * F * κ q hq b + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * F * κ q hq b)).le
  refine ⟨by exact_mod_cast (by positivity : 0 < 2 * F * κ q hq b).trans_le hLower,?_,?_⟩
  · dsimp [C]
    linarith
  · change F * κ q hq b ≤ _
    linarith

end Lorentz.ArmCollisionSums
