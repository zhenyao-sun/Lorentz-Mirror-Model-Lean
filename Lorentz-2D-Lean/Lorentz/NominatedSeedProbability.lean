module

public import Lorentz.NominatedSeedArms
public import Lorentz.NominatedSwitchLaw

@[expose] public section

namespace Lorentz.ArmCollisionSums

open MeasureTheory Exposure
open scoped ENNReal Classical

variable {ι : Type*} [Fintype ι] {sites : Finset Vertex}

/-- On the seed event, each distinct four-arm choice contributes at
least the base nomination weight. The left-hand seed probability is
the iid physical marginal with the same finite filling and exterior. -/
theorem armEvent_measure_ge_of_seedChoices (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i : ι) (v m : ℕ) (seed : Set (sites → Pairing))
    (hseed : ∀ f ∈ seed, m ≤ (((tile i).choices (fill sites exterior f)).filter
      fun x ↦ ¬ blankReturn (fill sites exterior f) x v).card) :
    (iidLaw q hq).map sites.restrict seed * ((m : ℝ≥0∞) * mass) ≤
      (finiteExposureLaw sites exterior tile q hq mass hcap) (armEvent exterior i v) := by
  classical
  let j : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self _⟩
  let E : Set (NominatedRecord sites {i}) :=
    {z | ∃ x, z.2 j = some x ∧ ¬ blankReturn (fill sites exterior z.1) x v}
  let F : Finset (sites → Pairing) := Finset.univ.filter (· ∈ seed)
  let G (f : sites → Pairing) := ((tile i).choices (fill sites exterior f)).filter
    fun x ↦ ¬ blankReturn (fill sites exterior f) x v
  let z (w : (sites → Pairing) × Vertex) : NominatedRecord sites {i} :=
    (w.1, fun _ ↦ some w.2)
  let w (f : sites → Pairing) := ∏ k : sites, pairingWeight q (f k)
  let W (r : NominatedRecord sites {i}) := nominatedWeight exterior tile q mass {i} r
  have hset : (F : Set (sites → Pairing)) = seed := by ext f; simp [F]
  have hμ : (iidLaw q hq).map sites.restrict seed = ∑ f ∈ F, w f := by
    rw [← hset, ← sum_measure_singleton, iidLaw, Measure.infinitePi_map_restrict]
    apply Finset.sum_congr rfl
    intro f _
    rw [Measure.pi_singleton]
    simp [w]
  have hz : Function.Injective z := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrFun (congrArg Prod.snd h) j
    exact Prod.ext h₁ (Option.some.inj h₂)
  let fit : (Σ _ : (sites → Pairing), Vertex) → NominatedRecord sites {i} :=
    fun t ↦ z (t.1, t.2)
  have hfit : Function.Injective fit := by
    rintro ⟨f, x⟩ ⟨g, y⟩ he
    have h := hz he
    cases h
    rfl
  have hsub : (F.sigma G).image fit ⊆ (nominatedSupport sites tile {i}).filter (· ∈ E) := by
    intro r hr
    obtain ⟨⟨f, x⟩, hfx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hf,hx⟩ := Finset.mem_sigma.mp hfx
    obtain ⟨hc,ha⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨(mem_nominatedSupport_iff _ _ _).mpr ?_, ⟨x, rfl, ha⟩⟩
    intro k y hy
    have hk : k.val = i := Finset.mem_singleton.mp k.property
    have hxy : x = y := Option.some.inj hy
    subst y
    simpa [hk] using (tile i).choices_subset _ hc
  have hweight (f : sites → Pairing) {x : Vertex} (hx : x ∈ G f) :
      w f * mass ≤ W (fit ⟨f,x⟩) := by
    have hc := (Finset.mem_filter.mp hx).1
    have hmass := (tile i).siteMass_cancel q hq mass hc
    have hw := pairingWeight_le_one q hq (fill sites exterior f x)
    have hle : mass ≤ (tile i).siteMass q mass (fill sites exterior f) x := by
      calc
        mass = _ := hmass.symm
        _ ≤ 1 * _ := mul_le_mul' hw le_rfl
        _ = _ := one_mul _
    have hi : ∀ k : ({i} : Finset ι), k = j := by
      intro k
      exact Subtype.ext (Finset.mem_singleton.mp k.property)
    let : Unique ({i} : Finset ι) := ⟨⟨j⟩, hi⟩
    change w f * mass ≤ w f * ∏ k : ({i} : Finset ι),
      (tile k.val).mass q mass (fill sites exterior f) (some x)
    rw [Fintype.prod_unique]
    exact mul_le_mul' le_rfl hle
  change _ ≤ (finiteExposureLaw sites exterior tile q hq mass hcap)
    (nominatedRecord {i} ⁻¹' E)
  rw [hμ, nominatedRecord_measure]
  calc
    (∑ f ∈ F, w f) * ((m : ℝ≥0∞) * mass) = ∑ f ∈ F, w f * ((m : ℝ≥0∞) * mass) := Finset.sum_mul ..
    _ ≤ ∑ t ∈ F.sigma G, W (fit t) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_le_sum
      intro f hf
      calc
        _ ≤ (G f).card • (w f * mass) := by
          rw [nsmul_eq_mul, mul_left_comm]
          exact mul_le_mul' (Nat.cast_le.mpr (hseed f (Finset.mem_filter.mp hf).2)) le_rfl
        _ = ∑ x ∈ G f, w f * mass := (Finset.sum_const _).symm
        _ ≤ _ := Finset.sum_le_sum fun x hx ↦ hweight f hx
    _ = ∑ r ∈ (F.sigma G).image fit, W r := (Finset.sum_image hfit.injOn).symm
    _ ≤ ∑ r ∈ (nominatedSupport sites tile {i}).filter (· ∈ E), W r :=
      Finset.sum_le_sum_of_subset hsub
    _ = _ := by
      apply Finset.sum_congr
      · ext r; simp
      · intro r _; rfl

/-- The actual nominated four-arm probability at the final radius,
given a physical starting seed and the explicit first-loss budget. -/
theorem armEvent_probability_ge_half_of_seedChoices (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i : ι) (s t m : ℕ) (hst : s ≤ t) (seed : Set (sites → Pairing))
    (hseed : ∀ f ∈ seed, m ≤ (((tile i).choices (fill sites exterior f)).filter
      fun x ↦ ¬ blankReturn (fill sites exterior f) x s).card)
    (L : ℝ)
    (hloss : ∀ v ∈ Finset.Ico s t, (finiteExposureLaw sites exterior tile q hq mass hcap).real
      (firstArmLoss exterior i v) ≤ L / κ q hq v)
    (hbudget : L * (∑ v ∈ Finset.Ico s t, (κ q hq v)⁻¹) ≤
      (((iidLaw q hq).map sites.restrict).real seed * (m * mass.toReal)) / 2) :
    (((iidLaw q hq).map sites.restrict).real seed * (m * mass.toReal)) / 2 ≤
      (finiteExposureLaw sites exterior tile q hq mass hcap).real (armEvent exterior i t) := by
  apply armEvent_probability_ge_half _ exterior i q hq hst _ hloss hbudget
  have h := armEvent_measure_ge_of_seedChoices exterior tile q hq mass hcap i s m seed hseed
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) h
  simpa [measureReal_def, ENNReal.toReal_mul] using hr

/-- On the actual square exposure, a quadratic crossing-pair count
cancels the inverse square in the nomination weight. -/
theorem squareExposure_armEvent_probability_ge_of_quadratic_choices
    (exterior : Config) (tile : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (b : ℕ) (η C : ℝ) (hη : 0 ≤ η)
    (hcap : ∀ j, (cap j : ℝ) ≤ C * κ q hq b) (hsmall : (4 * C^2) * η ≤ 1 / 2)
    (i : ι) (s m : ℕ) (seed : Set (sites → Pairing)) (p seeds : ℝ)
    (hc : 0 ≤ seeds) (hκ : 0 < κ q hq b)
    (hprob : p ≤ ((iidLaw q hq).map sites.restrict).real seed)
    (hcount : seeds * κ q hq b ^ 2 ≤ m)
    (hseed : ∀ f ∈ seed, m ≤ (((tile i).choices (cap i) (fill sites exterior f)).filter
      fun x ↦ ¬ blankReturn (fill sites exterior f) x s).card) :
    p * (seeds * (η * min (1 - q) (q / 2))) ≤
      (squareExposureLaw sites exterior tile cap q hq b η C hη hcap hsmall).real
        (armEvent exterior i s) := by
  let μ := squareExposureLaw sites exterior tile cap q hq b η C hη hcap hsmall
  let c := nominationConstant q hq b η
  let ν := (iidLaw q hq).map sites.restrict
  have hfeed : ν seed * ((m : ℝ≥0∞) * c) ≤ μ (armEvent exterior i s) := by
    unfold μ squareExposureLaw
    exact armEvent_measure_ge_of_seedChoices exterior (fun j ↦ (tile j).nominationTile (cap j))
      q hq c _ i s m seed hseed
  have hc' : c.toReal = η * min (1 - q) (q / 2) / κ q hq b ^ 2 := by
    have hmin : 0 ≤ min (1 - q) (q / 2) := le_min (by linarith [hq.2]) (div_nonneg hq.1.le (by norm_num))
    unfold c nominationConstant
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hη hmin) (sq_nonneg _))
  have hh : seeds * (η * min (1 - q) (q / 2)) ≤ (m : ℝ) * c.toReal := by
    calc
      _ = (seeds * κ q hq b ^ 2) * c.toReal := by
        rw [hc']
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount ENNReal.toReal_nonneg
  have hμ : ν.real seed * ((m : ℝ) * c.toReal) ≤ μ.real (armEvent exterior i s) := by
    simpa [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono (measure_ne_top μ _) hfeed
  exact (mul_le_mul hprob hh (mul_nonneg hc (mul_nonneg hη
    (le_min (by linarith [hq.2]) (div_nonneg hq.1.le (by norm_num))))) measureReal_nonneg).trans hμ

/-- The physical seed event keeps both crossing counts and the actual
tile cap. Each crossing failure is bounded separately, so the two
crossing families need no independence assumption. -/
theorem physicalSeed_measureReal_ge_of_crossing_tails (exterior : Config)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (Q : NominationSquare) (cap H V : ℕ)
    (hcap : 0 < cap) (horizontal vertical : (sites → Pairing) → ℕ) (pH pV pCap : ℝ)
    (hH : ((iidLaw q hq).map sites.restrict).real {f | horizontal f < H} ≤ pH)
    (hV : ((iidLaw q hq).map sites.restrict).real {f | vertical f < V} ≤ pV)
    (hMean : (∫ f, (Q.longCount (fill sites exterior f) : ℝ)
      ∂((iidLaw q hq).map sites.restrict)) ≤ (2 * cap : ℝ) * pCap) :
    1 - (pH + pV + pCap) ≤ ((iidLaw q hq).map sites.restrict).real
      {f | H ≤ horizontal f ∧ V ≤ vertical f ∧ Q.longCount (fill sites exterior f) ≤ 2 * cap} := by
  classical
  let ν := (iidLaw q hq).map sites.restrict
  have hm : Measurable (sites.restrict : Config → (sites → Pairing)) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply x.val
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let LH : Set (sites → Pairing) := {f | horizontal f < H}
  let LV : Set (sites → Pairing) := {f | vertical f < V}
  let LC : Set (sites → Pairing) := {f | 2 * cap < Q.longCount (fill sites exterior f)}
  let F (f : sites → Pairing) := (Q.longCount (fill sites exterior f) : ℝ)
  have hL : ∀ f, ‖F f‖ ≤ (Fintype.card (CutStub Q.rectangle.vertices) : ℝ) := by
    intro f
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ F f)]
    have h : Q.longCount (fill sites exterior f) ≤ Fintype.card (CutStub Q.rectangle.vertices) := by
      unfold NominationSquare.longCount
      simpa using Finset.card_filter_le Finset.univ (fun a ↦ Q.longInward a (fill sites exterior f))
    simpa only [F] using (Nat.cast_le.mpr h : ((Q.longCount (fill sites exterior f) : ℕ) : ℝ) ≤ _)
  have hInt : Integrable F ν := (integrable_const (Fintype.card (CutStub Q.rectangle.vertices) : ℝ)).mono'
    (measurable_of_finite F).aestronglyMeasurable (ae_of_all _ hL)
  have hLC : ν.real LC ≤ pCap := by
    have hTest : ∀ f, LC.indicator (fun _ ↦ (2 * cap : ℝ)) f ≤ F f := by
      intro f
      by_cases h : f ∈ LC
      · rw [Set.indicator_of_mem h]
        unfold F
        norm_cast
        exact_mod_cast (show 2 * cap ≤ Q.longCount (fill sites exterior f) from Nat.le_of_lt h)
      · rw [Set.indicator_of_notMem h]
        positivity
    have hMeas := LC.to_countable.measurableSet
    have hI := integral_mono ((integrable_const _).indicator hMeas) hInt hTest
    rw [integral_indicator_const _ hMeas, smul_eq_mul, mul_comm] at hI
    exact le_of_mul_le_mul_left (hI.trans hMean) (by positivity)
  have hfail : ν.real (LH ∪ LV ∪ LC) ≤ pH + pV + pCap := by
    apply (measureReal_union_le _ _).trans
    exact add_le_add ((measureReal_union_le _ _).trans (add_le_add hH hV)) hLC
  have hE : {f : sites → Pairing | H ≤ horizontal f ∧ V ≤ vertical f ∧
      Q.longCount (fill sites exterior f) ≤ 2 * cap} = (LH ∪ LV ∪ LC)ᶜ := by
    ext f
    simp [LH, LV, LC, not_lt, and_assoc]
  rw [hE, measureReal_compl ((LH ∪ LV ∪ LC).to_countable.measurableSet)]
  change 1 - (pH + pV + pCap) ≤ ν.real Set.univ - ν.real (LH ∪ LV ∪ LC)
  simpa using sub_le_sub_left hfail 1

end Lorentz.ArmCollisionSums
