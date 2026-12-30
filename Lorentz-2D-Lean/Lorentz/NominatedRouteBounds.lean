module

public import Lorentz.NominatedArmGeometry
public import Lorentz.NominatedCollisionGeometry
public import Lorentz.NominatedSwitchLaw

@[expose] public section

namespace Lorentz.ArmCollisionSums

open MeasureTheory Exposure Surgery Geometry
open scoped Classical ENNReal

variable {ι : Type*} [Fintype ι] {sites : Finset Vertex}

/-- First-arm loss on the actual exposure, restricted to a physical
good-template event. One nomination is retained in the inverse. -/
theorem firstArmLoss_good_measure_mul_le {Line : Type*} [Fintype Line] [Nonempty Line]
    (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i : ι) (v m : ℕ) (good : Set Config) (cut : Line → Finset Vertex)
    (hcut : ∀ l, cut l ⊆ sites)
    (hsupply : ∀ f : sites → Pairing, fill sites exterior f ∈ good →
      ∀ x ∈ (tile i).sites,
      ¬ blankReturn (fill sites exterior f) x v →
      blankReturn (fill sites exterior f) x (v + 1) →
      ∃ (l : Line) (A : BlankPortArc (fill sites exterior f) x (v + 1)) (protect : Finset Vertex),
        insert x (tile i).sites ⊆ protect ∧
        ∃ R : SupportingCircuitSupply (cut l) protect
          (switch (fill sites exterior f) x A.closure) A.first, m ≤ R.returns.card) :
    (m : ℝ≥0∞) * (finiteExposureLaw sites exterior tile q hq mass hcap)
      (firstArmLoss exterior i v ∩ {z | fill sites exterior z.1 ∈ good}) ≤
      64 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  let j : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self _⟩
  let E : Set (NominatedRecord sites {i}) := {z | fill sites exterior z.1 ∈ good ∧
    ∃ x ∈ (tile i).sites, z.2 j = some x ∧ ¬ blankReturn (fill sites exterior z.1) x v ∧
      blankReturn (fill sites exterior z.1) x (v + 1)}
  let back (l : Line) (z : NominatedRecord sites {i}) :=
    match z.2 j with
    | none => ∅
    | some x => blankArcCandidates (cut l) (fill sites exterior z.1) x
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let G : Set (ExposureOutcome ι sites) := {z | fill sites exterior z.1 ∈ good}
  let N : Set (ExposureOutcome ι sites) := {z | ∀ x, z.2.1 i = some x → x ∈ (tile i).sites}
  have hN : μ Nᶜ = 0 := ae_iff.mp (ae_nomination_mem_tile exterior tile q hq mass hcap i)
  have hE : nominatedRecord {i} ⁻¹' E = (firstArmLoss exterior i v ∩ G) ∩ N := by
    ext z
    change (_ ∧ ∃ x ∈ (tile i).sites, z.2.1 i = some x ∧ _ ∧ _) ↔
      ((∃ y, z.2.1 i = some y ∧ _ ∧ _) ∧ _) ∧
        ∀ x, z.2.1 i = some x → x ∈ (tile i).sites
    constructor
    · rintro ⟨hg, x, hx, he, hn, hy⟩
      exact ⟨⟨⟨x, he, hn, hy⟩, hg⟩, fun y hy ↦ Option.some.inj (he.symm.trans hy) ▸ hx⟩
    · rintro ⟨⟨⟨x, hx, hn, hy⟩, hg⟩, hN'⟩
      exact ⟨hg, x, hN' x hx, hx, hn, hy⟩
  change (m : ℝ≥0∞) * μ (firstArmLoss exterior i v ∩ G) ≤ _
  rw [← measure_inter_conull hN, ← hE]
  refine nominatedSwitch_measure_mul_le_of_families exterior tile q hq mass hcap
    {i} E m 64 back ?_ ?_
  · intro l z
    cases h : z.2 j with
    | none => simp [back, h]
    | some x => simpa [back, h] using blankArcCandidates_card_le (cut l) (fill sites exterior z.1) x
  · rintro z ⟨hg, x, hx, hnom, hlo, hhi⟩
    obtain ⟨l, A, protect, hp, R, hm⟩ := hsupply z.1 hg x hx hlo hhi
    obtain ⟨C, hC, hsw⟩ := A.switches (hcut l) (hp (Finset.mem_insert_self _ _)) R
    refine ⟨l, C, hC.symm ▸ hm, fun y hy ↦ ?_⟩
    obtain ⟨hmiss, p, hne, hb⟩ := hsw y hy
    refine ⟨fun k hk hmem ↦ hmiss (hp (Finset.mem_insert_of_mem ?_)), p, ?_, ?_⟩
    · simpa [Finset.mem_singleton.mp hk] using hmem
    · simpa [fill, y.property] using hne
    · simpa [back, hnom, fill_update_eq_switch] using hb

/-- A collision slice selects actual nominated pairs and terminal traces
satisfying a specified scale predicate. -/
def nominatedCollisionSlice (exterior : Config) (inside core : Finset Vertex) (i j : ι)
    (bin : Config → CutStub inside → Vertex → Vertex → Prop) (good : Set Config) :
    Set (ExposureOutcome ι sites) :=
  {z | let ω := fill sites exterior z.1
       ω ∈ good ∧ ∃ x ∈ core, ∃ y ∈ core, z.2.1 i = some x ∧ z.2.1 j = some y ∧
        ∃ a ∈ terminals inside ω, touches x (a.trace ω) ∧ touches y (a.trace ω) ∧ bin ω a x y}

/-- The actual collision comparison on the good-template part of a
scale slice retains just the two nominations and the support line. -/
theorem nominatedCollisionSlice_good_measure_mul_le {Line : Type*} [Fintype Line] [Nonempty Line]
    (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (inside core : Finset Vertex) (i j : ι) (m : ℕ)
    (bin : Config → CutStub inside → Vertex → Vertex → Prop) (good : Set Config)
    (cut : Line → Finset Vertex) (hcut : ∀ l, cut l ⊆ sites)
    (hsupply : ∀ f : sites → Pairing, let ω := fill sites exterior f
      ω ∈ good → ∀ (a : CutStub inside) (x y : Vertex), x ∈ core → y ∈ core →
      bin ω a x y → touches x (a.trace ω) → touches y (a.trace ω) →
      ∃ (l : Line) (S : NominatedArcSegment ω a x y) (protect : Finset Vertex),
        (tile i).sites ∪ (tile j).sites ⊆ protect ∧
        ∃ R : TaggedArcLineSupply (cut l) protect ω S.first S.second, m ≤ R.returns.card) :
    (m : ℝ≥0∞) * (finiteExposureLaw sites exterior tile q hq mass hcap)
      (nominatedCollisionSlice exterior inside core i j bin good) ≤
      256 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  let marked : Finset ι := {i,j}
  let i' : marked := ⟨i, Finset.mem_insert_self _ _⟩
  let j' : marked := ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let E : Set (NominatedRecord sites marked) := {z | let ω := fill sites exterior z.1
       ω ∈ good ∧ ∃ x ∈ core, ∃ y ∈ core, z.2 i' = some x ∧ z.2 j' = some y ∧
        ∃ a ∈ terminals inside ω, touches x (a.trace ω) ∧ touches y (a.trace ω) ∧ bin ω a x y}
  let back (l : Line) (z : NominatedRecord sites marked) :=
    match z.2 i', z.2 j' with
    | some x, some y => twoNomineeCandidates (cut l) (fill sites exterior z.1) x y
    | _, _ => ∅
  change (m : ℝ≥0∞) * (finiteExposureLaw sites exterior tile q hq mass hcap)
    (nominatedRecord marked ⁻¹' E) ≤ _
  refine nominatedSwitch_measure_mul_le_of_families exterior tile q hq mass hcap
    marked E m 256 back ?_ ?_
  · intro l z
    cases hi : z.2 i' <;> cases hj : z.2 j' <;>
      simp [back, hi, hj, twoNomineeCandidates_card_le]
  · rintro z ⟨hg, x, hx, y, hy, hni, hnj, a, _, ht₁, ht₂, hb⟩
    obtain ⟨l, S, protect, hp, R, hm⟩ := hsupply z.1 hg a x y hx hy hb ht₁ ht₂
    obtain ⟨C, hC, hsw⟩ := nominated_collision_switches (hcut l) S.endpoints R
    refine ⟨l, C, hC.symm ▸ hm, fun k hk ↦ ?_⟩
    obtain ⟨hmiss, p, hne, hback⟩ := hsw k hk
    refine ⟨fun u hu hmem ↦ hmiss (hp ?_), p, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hu with hu | hu
      · exact Finset.mem_union_left _ (hu ▸ hmem)
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mp hu ▸ hmem)
    · simpa [fill, k.property] using hne
    · simpa [back, hni, hnj, fill_update_eq_switch] using hback

/-- The bad-template term is charged to the unconditional iid filling
law. Neither the nomination event nor its probability enters this term. -/
theorem nominated_probability_le_of_good_switches
    (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (E : Set (ExposureOutcome ι sites)) (good : Set (sites → Pairing))
    (m : ℕ) (hm : 0 < m) (bound : ℝ≥0∞) (hb : bound ≠ ⊤)
    (hs : (m : ℝ≥0∞) * (finiteExposureLaw sites exterior tile q hq mass hcap)
      (E ∩ Prod.fst ⁻¹' good) ≤ bound) :
    (finiteExposureLaw sites exterior tile q hq mass hcap).real E ≤
      bound.toReal / m + ((iidLaw q hq).map sites.restrict).real goodᶜ := by
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let G : Set (ExposureOutcome ι sites) := Prod.fst ⁻¹' good
  have hr : μ.real (E ∩ G) ≤ bound.toReal / m := by
    apply (le_div_iff₀ (by exact_mod_cast hm)).mpr
    have h := ENNReal.toReal_mono hb hs
    simpa [G, ENNReal.toReal_mul, measureReal_def, mul_comm] using h
  have he : μ.real Gᶜ = ((iidLaw q hq).map sites.restrict).real goodᶜ := by
    simp only [measureReal_def, G, ← Set.preimage_compl]
    rw [← Measure.map_apply measurable_fst goodᶜ.to_countable.measurableSet,
      finiteExposureLaw_physical_marginal]
  have hE : E ⊆ (E ∩ G) ∪ Gᶜ := by
    intro u hu
    by_cases h : u ∈ G
    · exact Or.inl ⟨hu,h⟩
    · exact Or.inr h
  calc
    μ.real E ≤ μ.real ((E ∩ G) ∪ Gᶜ) := measureReal_mono hE (measure_ne_top _ _)
    _ ≤ μ.real (E ∩ G) + μ.real Gᶜ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hr he.le

/-- A finite catalog of physical return failures with exponential
tails and a good-part switch comparison gives the reciprocal packing
bound used by the first-loss telescope and the collision scale sum. -/
theorem nominated_probability_le_of_template_tail {Template : Type*} [Fintype Template]
    (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (E : Set (ExposureOutcome ι sites)) (failure : Template → Set (sites → Pairing))
    (k m : ℕ) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (hκ : 0 < κ q hq k)
    (hm : c * κ q hq k ≤ m) (bound : ℝ≥0∞) (hb : bound ≠ ⊤)
    (hfail : ∀ l, ((iidLaw q hq).map sites.restrict).real (failure l) ≤
      Real.exp (-(δ * κ q hq k)))
    (hs : (m : ℝ≥0∞) * (finiteExposureLaw sites exterior tile q hq mass hcap)
      (E ∩ Prod.fst ⁻¹' (⋃ l, failure l)ᶜ) ≤ bound) :
    (finiteExposureLaw sites exterior tile q hq mass hcap).real E ≤
      (bound.toReal / c + (Fintype.card Template : ℝ) / δ) / κ q hq k := by
  let K := κ q hq k
  let M : ℝ := Fintype.card Template
  let ν := (iidLaw q hq).map sites.restrict
  have hm' : 0 < m := by exact_mod_cast (mul_pos hc hκ).trans_le hm
  have hbound := nominated_probability_le_of_good_switches exterior tile q hq mass hcap E
    (⋃ l, failure l)ᶜ m hm' bound hb hs
  have htail : Real.exp (-(δ * K)) ≤ (δ * K)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (mul_pos hδ hκ)).mpr
    have hh := Real.mul_exp_neg_le_exp_neg_one (δ * K)
    rw [mul_comm] at hh
    exact hh.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hbad : ν.real (⋃ l, failure l) ≤ M * (δ * K)⁻¹ := by
    calc
      _ ≤ ∑ l, ν.real (failure l) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Template, (δ * K)⁻¹ :=
        Finset.sum_le_sum fun l _ ↦ (hfail l).trans htail
      _ = _ := by simp [M, nsmul_eq_mul]
  have hmain : bound.toReal / m ≤ bound.toReal / (c * K) := by
    exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg (mul_pos hc hκ) hm
  calc
    _ ≤ bound.toReal / m + ν.real (⋃ l, failure l) := by simpa [ν] using hbound
    _ ≤ bound.toReal / (c * K) + M * (δ * K)⁻¹ := add_le_add hmain hbad
    _ = _ := by change _ = (bound.toReal / c + M / δ) / K; field_simp

/-- A catalog-level failure bound can already include all rotations
and grid cells. Its prefactor goes into the reciprocal-scale rate. -/
theorem nominated_probability_le_of_catalog_failure
    (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (E : Set (ExposureOutcome ι sites)) (bad : Set (sites → Pairing))
    (m : ℕ) (K c δ F : ℝ) (hK : 0 < K) (hc : 0 < c) (hδ : 0 < δ) (hF : 0 ≤ F)
    (hm : c * K ≤ m) (bound : ℝ≥0∞) (hb : bound ≠ ⊤)
    (hfail : ((iidLaw q hq).map sites.restrict).real bad ≤ F * Real.exp (-(δ * K)))
    (hs : (m : ℝ≥0∞) * (finiteExposureLaw sites exterior tile q hq mass hcap)
      (E ∩ Prod.fst ⁻¹' badᶜ) ≤ bound) :
    (finiteExposureLaw sites exterior tile q hq mass hcap).real E ≤
      (bound.toReal / c + F / δ) / K := by
  have hm' : 0 < m := by exact_mod_cast (mul_pos hc hK).trans_le hm
  have he := nominated_probability_le_of_good_switches exterior tile q hq mass hcap E
    badᶜ m hm' bound hb hs
  have he' : Real.exp (-(δ*K)) ≤ 1 / (δ*K) := by
    apply (le_div_iff₀ (mul_pos hδ hK)).mpr
    rw [mul_comm]
    exact (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  calc
    _ ≤ bound.toReal / m + ((iidLaw q hq).map sites.restrict).real bad := by
      simpa only [compl_compl] using he
    _ ≤ _ := by
      rw [add_div, div_div, div_div]
      exact add_le_add (div_le_div_of_nonneg_left ENNReal.toReal_nonneg (mul_pos hc hK) hm)
        (hfail.trans ((mul_le_mul_of_nonneg_left he' hF).trans_eq (by ring)))

end Lorentz.ArmCollisionSums
