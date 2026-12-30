module

public import Lorentz.Transport.ContactTileClock
public import Lorentz.Transport.ChosenPreclockTail

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory Filter Set
open scoped Classical ENNReal

private theorem measurableSet_contactTilePotential {ι : Type*} (S : ℝ) (owner : Option ι) :
    MeasurableSet {z | contactTilePotential S z owner} := by
  cases owner with
  | none =>
    have he : {z : ι ⊕ ι → ℝ | contactTilePotential S z none} = ∅ := by
      ext z
      simp [contactTilePotential]
    rw [he]
    exact MeasurableSet.empty
  | some i =>
    have he : {z : ι ⊕ ι → ℝ | contactTilePotential S z (some i)} = {z | S < z (.inl i)} := by
      ext z
      simp [contactTilePotential]
    rw [he]
    exact measurableSet_lt measurable_const (measurable_pi_apply _)

/-- The actual bad startup clock section for all 256 supporting units
of one physical circuit. -/
noncomputable def badTransportStartupSection {ι : Type*}
    (tile : ι → NominationTile) (ω : Config) (tag : Dart) (v : ℕ) (near : Vertex)
    (cut : Fin 256 → Finset Vertex)
    (R : ∀ k, LowerGridReturns (cut k) ω near (transportRouteUnit v k)) (S : ℝ) :
    Set (ι ⊕ ι → ℝ) :=
  {z | ∀ k : Fin 256, (R k).returns.card ≤ 2 * ((R k).returns.filter fun a ↦
    contactTilePotential S z (transportFirstContactTile tile ω tag a)).card}

theorem measurableSet_badTransportStartupSection {ι : Type*}
    (tile : ι → NominationTile) (ω : Config) (tag : Dart) (v : ℕ) (near : Vertex)
    (cut : Fin 256 → Finset Vertex)
    (R : ∀ k, LowerGridReturns (cut k) ω near (transportRouteUnit v k)) (S : ℝ) :
    MeasurableSet (badTransportStartupSection tile ω tag v near cut R S) := by
  unfold badTransportStartupSection
  rw [show {z : ι ⊕ ι → ℝ | ∀ k : Fin 256, (R k).returns.card ≤
      2 * ((R k).returns.filter fun a ↦
        contactTilePotential S z (transportFirstContactTile tile ω tag a)).card} =
      ⋂ k : Fin 256, {z | (R k).returns.card ≤
        2 * ((R k).returns.filter fun a ↦
          contactTilePotential S z (transportFirstContactTile tile ω tag a)).card} by ext z; simp]
  apply MeasurableSet.iInter
  intro k
  apply measurableSet_le measurable_const
  apply Measurable.const_mul
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  exact (R k).returns.measurable_sum fun a _ ↦ Measurable.ite
    (measurableSet_contactTilePotential S _) measurable_const measurable_const

/-- Recombine the actual startup failures on finitely many physical
fillings. Every filling can select its own complete return tubes and
all relevant tags, before the clock and nomination coordinates. -/
theorem finiteExposureLaw_chartStartup_le {ι B : Type*} [Fintype ι] [Fintype B]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ (tile i).sites,
      (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (fallback : ι) (chartTile : B → ι → NominationTile)
    (hdis : ∀ b, Pairwise fun i k ↦ Disjoint (chartTile b i).sites (chartTile b k).sites)
    (center : B → ι → Vertex) {radius : ℝ}
    (htile : ∀ b i x, x ∈ (chartTile b i).sites → dist (center b i).toPoint x.toPoint ≤ radius)
    (chartField : B → Config → Config) (chartTag : B → Dart → Dart)
    (F : Finset (sites → Pairing)) (C : F → Finset Dart)
    (N v : ℕ) (hv : 530 ≤ v) (hcount : ∀ x : F, (C x).card ≤ N)
    (hwide : ∀ k : Fin 256, 2*radius < (transportRouteUnit v k : ℝ))
    (near : (x : F) → C x → B → Vertex)
    (cut : (x : F) → C x → B → Fin 256 → Finset Vertex)
    (R : ∀ (x : F) (e : C x) b k,
      LowerGridReturns (cut x e b k) (chartField b (fill sites exterior x.val)) (near x e b) (transportRouteUnit v k))
    (hne : ∀ (x : F) (e : C x) b k, (R x e b k).returns.Nonempty)
    {S : ℝ} (hS : 0 ≤ S) :
    finiteExposureLaw sites exterior tile q hq mass hcap {a | ∃ (x : F) (e : C x) (b : B), a.1 = x.val ∧
      a.2.2 ∈ badTransportStartupSection (chartTile b) (chartField b (fill sites exterior x.val)) (chartTag b e.val) v
        (near x e b) (cut x e b) (R x e b) S} ≤
      (N : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-S)))^256 := by
  classical
  let Z := ι ⊕ ι → ℝ
  let X := sites → Pairing
  let Y := ι → Option Vertex
  let bad (x : F) (e : C x) (b : B) :=
    badTransportStartupSection (chartTile b) (chartField b (fill sites exterior x.val)) (chartTag b e.val) v
      (near x e b) (cut x e b) (R x e b) S
  let badX (x : X) : Set Z := ⋃ (p : F) (_ : x = p.val) (e : C p) (b : B), bad p e b
  let E : Set (ExposureOutcome ι sites) := {a | a.2.2 ∈ badX a.1}
  let Bnd : ℝ≥0∞ := (2 * ENNReal.ofReal (Real.exp (-S)))^256
  have hbad (p : F) (e : C p) (b : B) : MeasurableSet (bad p e b) :=
    measurableSet_badTransportStartupSection _ _ _ _ _ _ _ _
  have hbadX (x : X) : MeasurableSet (badX x) :=
    MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun e ↦
      MeasurableSet.iUnion fun b ↦ hbad p e b
  have hE : MeasurableSet E := by
    rw [show E = ⋃ x : X, {x} ×ˢ ((Set.univ : Set Y) ×ˢ badX x) by ext a; simp [E]]
    exact MeasurableSet.iUnion fun x ↦
      (measurableSet_singleton _).prod (MeasurableSet.univ.prod (hbadX x))
  have hbound (p : F) (e : C p) (b : B) : clockLaw ι (bad p e b) ≤ Bnd :=
    transportFirstContacts_all_units_clock_tail (chartTile b) fallback (hdis b) (center b) (htile b) hv (chartTag b e.val) _
      (R p e b) (hne p e b) hwide hS
  have hsection (x : X) :
      clockLaw ι (badX x) ≤ (N : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞) * Bnd := by
    by_cases hx : x ∈ F
    · let p : F := ⟨x,hx⟩
      have he : badX x = ⋃ e : C p, ⋃ b : B, bad p e b := by
        ext v
        simp only [badX,Set.mem_iUnion]
        constructor
        · rintro ⟨p',hp,e,b,h⟩
          have he : p = p' := Subtype.ext hp
          subst p'
          exact ⟨e,b,h⟩
        · rintro ⟨e,b,h⟩
          exact ⟨p,rfl,e,b,h⟩
      rw [he]
      calc
        _ ≤ ∑' e : C p, clockLaw ι (⋃ b : B, bad p e b) := measure_iUnion_le _
        _ ≤ ∑' e : C p, ∑' b : B, Bnd := ENNReal.tsum_le_tsum (fun e ↦
          (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (hbound p e)))
        _ = ((C p).card : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞) * Bnd := by
          simp [tsum_fintype,nsmul_eq_mul,mul_assoc]
        _ ≤ _ := mul_le_mul' (mul_le_mul' (Nat.cast_le.mpr (hcount p)) le_rfl) le_rfl
    · have he : badX x = ∅ := by
        ext v
        simp only [badX,Set.mem_iUnion,Set.notMem_empty,iff_false]
        rintro ⟨p,he,_,_,_⟩
        exact hx (he.symm ▸ p.property)
      rw [he,measure_empty]
      exact bot_le
  have hset : {a : ExposureOutcome ι sites | ∃ (x : F) (e : C x) (b : B), a.1 = x.val ∧
      a.2.2 ∈ bad x e b} = E := by
    ext a
    simp only [E,badX,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · rintro ⟨x,e,b,h,hbad⟩
      exact ⟨x,h,e,b,hbad⟩
    · rintro ⟨x,h,e,b,hbad⟩
      exact ⟨x,e,b,h,hbad⟩
  rw [hset,finiteExposureLaw_apply_sections _ _ _ _ _ _ _ hE]
  calc
    _ ≤ ∫⁻ _ : X, (N : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞) * Bnd
        ∂Measure.pi (fun _ : sites ↦ pairingLaw q hq) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [show Prod.mk x ⁻¹' E = (Set.univ : Set Y) ×ˢ badX x by ext a; simp [E],
        Measure.prod_prod,measure_univ,one_mul]
      exact hsection x
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]


theorem finiteExposureLaw_badTransportStartup_le {ι B : Type*} [Fintype ι] [Fintype B]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ (tile i).sites,
      (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (fallback : ι) (hdis : Pairwise fun i k ↦ Disjoint (tile i).sites (tile k).sites)
    (center : ι → Vertex) {radius : ℝ}
    (htile : ∀ i x, x ∈ (tile i).sites → dist (center i).toPoint x.toPoint ≤ radius)
    (F : Finset (sites → Pairing)) (C : F → Finset Dart)
    (N v : ℕ) (hv : 530 ≤ v) (hcount : ∀ x : F, (C x).card ≤ N)
    (hwide : ∀ k : Fin 256, 2*radius < (transportRouteUnit v k : ℝ))
    (near : (x : F) → C x → B → Vertex)
    (cut : (x : F) → C x → B → Fin 256 → Finset Vertex)
    (R : ∀ (x : F) (e : C x) b k,
      LowerGridReturns (cut x e b k) (fill sites exterior x.val) (near x e b) (transportRouteUnit v k))
    (hne : ∀ (x : F) (e : C x) b k, (R x e b k).returns.Nonempty)
    {S : ℝ} (hS : 0 ≤ S) :
    finiteExposureLaw sites exterior tile q hq mass hcap {a | ∃ (x : F) (e : C x) (b : B), a.1 = x.val ∧
      a.2.2 ∈ badTransportStartupSection tile (fill sites exterior x.val) e.val v
        (near x e b) (cut x e b) (R x e b) S} ≤
      (N : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-S)))^256 :=
  finiteExposureLaw_chartStartup_le sites exterior tile q hq mass hcap fallback (fun _ ↦ tile)
    (fun _ ↦ hdis) (fun _ ↦ center) (fun _ ↦ htile) (fun _ ↦ id) (fun _ ↦ id)
    F C N v hv hcount hwide near cut R hne hS


open ScaleParameterBudget in
/-- The chosen startup rate offsets the actual pre-clock cap
`ceil(M^52)` and any fixed number of extremum choices. -/
theorem chosenBadStartup_power_budget_eventually (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (branches power : ℕ) (hpower : power ≤ 75) :
    ∀ᶠ j in atTop,
      let M := moderate q hq n j
      ((⌈M^52⌉₊ : ℕ) : ℝ≥0∞) * (branches : ℝ≥0∞) *
        (2 * ENNReal.ofReal (Real.exp (-startTime q hq n j)))^256 ≤ ENNReal.ofReal ((M^power)⁻¹) := by
  let M := moderate q hq n
  let C : ℝ := 2 * (branches : ℝ) * 8^256
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [start_survival_eventually q hq n h, hM.eventually_ge_atTop (max 1 C)] with j hS hj
  intro x
  have hx : 1 ≤ x := (le_max_left _ _).trans hj
  have hx₀ := zero_lt_one.trans_le hx
  have hC : C ≤ x := (le_max_right _ _).trans hj
  have hxC : C ≤ x^(76-power) := hC.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hx (by omega : 1 ≤ 76-power))
  have hceil : ((⌈x^52⌉₊ : ℕ) : ℝ) ≤ 2*x^52 := by
    have h₁ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ x^52)).le
    have h₂ : 1 ≤ x^52 := one_le_pow₀ hx
    linarith only [h₁,h₂]
  change ((⌈x^52⌉₊ : ℕ) : ℝ≥0∞) * (branches : ℝ≥0∞) * _ ≤ _
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2*x^52) * (branches : ℝ) * (8 * x^(-(1/2 : ℝ)))^256 := by
      have hScale : 2 * Real.exp (-startTime q hq n j) ≤ 8 * x^(-(1/2 : ℝ)) :=
        (mul_le_mul_of_nonneg_left hS.2 (by norm_num)).trans_eq (by ring)
      gcongr
    _ = C * (x^76)⁻¹ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ x)]
      have he : (-(1/2 : ℝ)) * ((256 : ℕ) : ℝ) = -((128:ℕ) : ℝ) := by norm_num
      rw [he,Real.rpow_neg (by positivity : 0 ≤ x),Real.rpow_natCast]
      unfold C
      field_simp <;> ring
    _ ≤ x^(76-power) * (x^76)⁻¹ := mul_le_mul_of_nonneg_right hxC (by positivity)
    _ = _ := by
      have hp : x^(76-power) * x^power = x^76 := by
        rw [← pow_add,Nat.sub_add_cancel (by omega : power ≤ 76)]
      field_simp
      exact hp

open ScaleParameterBudget in
theorem chosenBadStartup_budget_eventually (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) (branches : ℕ) :
    ∀ᶠ j in atTop,
      let M := moderate q hq n j
      ((⌈M^52⌉₊ : ℕ) : ℝ≥0∞) * (branches : ℝ≥0∞) *
        (2 * ENNReal.ofReal (Real.exp (-startTime q hq n j)))^256 ≤ ENNReal.ofReal ((M^25)⁻¹) :=
  chosenBadStartup_power_budget_eventually q hq n h branches 25 (by decide)

end Lorentz.Transport
