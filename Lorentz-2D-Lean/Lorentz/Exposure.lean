module

public import Lorentz.Surgery
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section

namespace Lorentz.Exposure

open Function MeasureTheory
open scoped ENNReal

/-- The geometric choice rule must depend only on the physical tile, and an
already chosen site must remain a choice under a change of its own pairing. -/
structure NominationTile where
  sites : Finset Vertex
  choices : Config → Finset Vertex
  choices_subset : ∀ ω, choices ω ⊆ sites
  choices_congr : ∀ {ω ω'}, (∀ x ∈ sites, ω x = ω' x) → choices ω = choices ω'
  choice_update : ∀ {ω x}, x ∈ choices ω → ∀ p, x ∈ choices (Function.update ω x p)

/-- The common physical times nomination factor at a nominated site. -/
noncomputable def nominationConstant (q : ℝ) (hq : 0 < q ∧ q < 1)
    (b : ℕ) (η : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (η * min (1 - q) (q / 2) / κ q hq b ^ 2)

noncomputable def NominationTile.siteMass (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) (ω : Config) (x : Vertex) : ℝ≥0∞ :=
  if x ∈ tile.choices ω then c / pairingWeight q (ω x) else 0

noncomputable def NominationTile.emptyMass (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) (ω : Config) : ℝ≥0∞ :=
  1 - ∑ x ∈ tile.sites, tile.siteMass q c ω x

noncomputable def NominationTile.mass (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) (ω : Config) : Option Vertex → ℝ≥0∞
  | none => tile.emptyMass q c ω
  | some x => tile.siteMass q c ω x

theorem NominationTile.siteMass_cancel (tile : NominationTile) (q : ℝ)
    (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) {ω : Config} {x : Vertex}
    (hx : x ∈ tile.choices ω) :
    pairingWeight q (ω x) * tile.siteMass q c ω x = c := by
  rw [siteMass, ite_eq_left hx]
  exact ENNReal.mul_div_cancel (pairingWeight_pos q hq _).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (pairingWeight_le_one q hq _))

theorem NominationTile.sum_siteMass_le (tile : NominationTile) (q : ℝ)
    (c u : ℝ≥0∞) (ω : Config)
    (h : ∀ x ∈ tile.choices ω, c / pairingWeight q (ω x) ≤ u) :
    (∑ x ∈ tile.sites, tile.siteMass q c ω x) ≤ (tile.choices ω).card • u := by
  classical
  calc
    _ = ∑ x ∈ tile.choices ω, c / pairingWeight q (ω x) := by
      simp only [siteMass, ← Finset.sum_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hx ↦ ⟨tile.choices_subset ω hx, hx⟩⟩
    _ ≤ ∑ _x ∈ tile.choices ω, u := Finset.sum_le_sum h
    _ = _ := Finset.sum_const u

theorem NominationTile.nominationConstant_cap (tile : NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (b : ℕ) (η C : ℝ) (ω : Config)
    (hη : 0 ≤ η) (hcap : ((tile.choices ω).card : ℝ) ≤ C * κ q hq b ^ 2)
    (hsmall : C * η ≤ 1 / 2) :
    (∑ x ∈ tile.sites, tile.siteMass q (nominationConstant q hq b η) ω x) ≤ 1 / 2 := by
  let k := κ q hq b ^ 2
  have hk : 0 < k := pow_pos (lt_of_lt_of_le zero_lt_one (one_le_κ q hq b)) _
  have htax : 0 ≤ η / k := div_nonneg hη hk.le
  have hsite (x : Vertex) :
      nominationConstant q hq b η / pairingWeight q (ω x) ≤ ENNReal.ofReal (η / k) := by
    apply ENNReal.div_le_of_le_mul
    have hmin : ENNReal.ofReal (min (1 - q) (q / 2)) ≤ pairingWeight q (ω x) := by
      cases ω x
      · exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      · exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      · exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    unfold nominationConstant
    rw [show η * min (1 - q) (q / 2) / κ q hq b ^ 2 =
      (η / k) * min (1 - q) (q / 2) by dsimp [k]; ring, ENNReal.ofReal_mul htax]
    gcongr
  calc
    _ ≤ (tile.choices ω).card • ENNReal.ofReal (η / k) :=
      tile.sum_siteMass_le q _ _ ω (fun x _ ↦ hsite x)
    _ = ENNReal.ofReal (((tile.choices ω).card : ℝ) * (η / k)) := by
      rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (1 / 2) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (C * k) * (η / k) := mul_le_mul_of_nonneg_right hcap htax
        _ = C * η := by field_simp
        _ ≤ _ := hsmall
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num

theorem NominationTile.half_le_emptyMass (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) (ω : Config)
    (h : (∑ x ∈ tile.sites, tile.siteMass q c ω x) ≤ 1 / 2) :
    1 / 2 ≤ tile.emptyMass q c ω := by
  rw [emptyMass, ← ENNReal.sub_half ENNReal.one_ne_top]
  exact tsub_le_tsub_left h 1

theorem NominationTile.sum_mass (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) (ω : Config) (h : (∑ x ∈ tile.sites, tile.siteMass q c ω x) ≤ 1) :
    (∑ x ∈ insert none (tile.sites.image some), tile.mass q c ω x) = 1 := by
  classical
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  change (1 - ∑ x ∈ tile.sites, tile.siteMass q c ω x) + _ = 1
  exact tsub_add_cancel_of_le h

/-- The tile conditional kernel, with empty and all physical tile sites in
its support set. Sites absent from the choice rule have zero mass. -/
noncomputable def NominationTile.law (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) (ω : Config) (h : (∑ x ∈ tile.sites, tile.siteMass q c ω x) ≤ 1) :
    PMF (Option Vertex) := by
  classical
  refine PMF.ofFinset (tile.mass q c ω) (insert none (tile.sites.image some))
    (tile.sum_mass q c ω h) ?_
  intro x hx
  cases x with
  | none => exact False.elim (hx (by simp))
  | some x =>
    have hsite : x ∉ tile.sites := fun hs ↦ hx (by simp [hs])
    have hchoice : x ∉ tile.choices ω := fun hs ↦ hsite (tile.choices_subset ω hs)
    simp [mass, siteMass, hchoice]

@[simp] theorem NominationTile.law_apply (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) (ω : Config) (h : (∑ x ∈ tile.sites, tile.siteMass q c ω x) ≤ 1)
    (n : Option Vertex) : tile.law q c ω h n = tile.mass q c ω n := by
  rw [law, PMF.ofFinset_apply]

/-- Summing the input choices at a cleared center costs at most a factor of
two relative to the output empty outcome. -/
theorem NominationTile.restoredMass_le (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) (old new : Config) (restored : Finset (Option Vertex))
    (hsub : restored ⊆ insert none (tile.sites.image some))
    (hold : (∑ x ∈ tile.sites, tile.siteMass q c old x) ≤ 1)
    (hnew : (∑ x ∈ tile.sites, tile.siteMass q c new x) ≤ 1 / 2) :
    (∑ x ∈ restored, tile.mass q c old x) ≤ 2 * tile.mass q c new none := by
  calc
    _ ≤ ∑ x ∈ insert none (tile.sites.image some), tile.mass q c old x :=
      Finset.sum_le_sum_of_subset hsub
    _ = 1 := tile.sum_mass q c old hold
    _ ≤ _ := by
      have he := tile.half_le_emptyMass q c new hnew
      change (1 : ℝ≥0∞) ≤ 2 * tile.emptyMass q c new
      rw [two_mul, ← ENNReal.add_halves (1 : ℝ≥0∞)]
      exact add_le_add he he

/-- The finite joint factor on one tile, including its physical pairings. -/
noncomputable def NominationTile.jointMass (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) (ω : Config) (x : Option Vertex) : ℝ≥0∞ :=
  (∏ y ∈ tile.sites, pairingWeight q (ω y)) * tile.mass q c ω x

theorem NominationTile.jointMass_congr (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) {ω ω' : Config} (x : Option Vertex)
    (h : ∀ y ∈ tile.sites, ω y = ω' y) :
    tile.jointMass q c ω x = tile.jointMass q c ω' x := by
  unfold jointMass
  congr 1
  · exact Finset.prod_congr rfl (fun y hy ↦ congrArg (pairingWeight q) (h y hy))
  · have hc := tile.choices_congr h
    have hs : ∀ y, tile.siteMass q c ω y = tile.siteMass q c ω' y := by
      intro y
      unfold siteMass
      rw [← hc]
      split
      · rename_i hy
        rw [h y (tile.choices_subset ω hy)]
      · rfl
    cases x with
    | none => simp only [mass, emptyMass, hs]
    | some _ => exact hs _

theorem NominationTile.jointMass_some (tile : NominationTile) (q : ℝ)
    (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) {ω : Config} {x : Vertex}
    (hx : x ∈ tile.choices ω) :
    tile.jointMass q c ω (some x) =
      (∏ y ∈ tile.sites.erase x, pairingWeight q (ω y)) * c := by
  classical
  rw [jointMass, mass, ← Finset.prod_erase_mul _ _ (tile.choices_subset ω hx),
    mul_assoc, tile.siteMass_cancel q hq c hx]

theorem NominationTile.choice_of_agree_off (tile : NominationTile)
    {ω ω' : Config} {x : Vertex} (hx : x ∈ tile.choices ω)
    (h : ∀ y ∈ tile.sites.erase x, ω y = ω' y) :
    x ∈ tile.choices ω' := by
  classical
  have he : tile.choices (Function.update ω x (ω' x)) = tile.choices ω' := by
    apply tile.choices_congr
    intro y hy
    by_cases hyx : y = x
    · subst y
      simp
    · rw [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  rw [← he]
  exact tile.choice_update hx (ω' x)

/-- The restored nominee factor is charged once per distinct cleared
center, including when two switches clear the same center. -/
theorem restoredMass_product_le {ι : Type*}
    (cleared : Finset ι) (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞)
    (old new : Config) (restored : ι → Finset (Option Vertex))
    (hsub : ∀ i ∈ cleared, restored i ⊆ insert none ((tile i).sites.image some))
    (hold : ∀ i ∈ cleared, (∑ x ∈ (tile i).sites, (tile i).siteMass q c old x) ≤ 1)
    (hnew : ∀ i ∈ cleared, (∑ x ∈ (tile i).sites, (tile i).siteMass q c new x) ≤ 1 / 2) :
    (∏ i ∈ cleared, ∑ x ∈ restored i, (tile i).mass q c old x) ≤
      2 ^ cleared.card * ∏ i ∈ cleared, (tile i).mass q c new none := by
  calc
    _ ≤ ∏ i ∈ cleared, 2 * (tile i).mass q c new none :=
      Finset.prod_le_prod fun i hi ↦
        (tile i).restoredMass_le q c old new _ (hsub i hi) (hold i hi) (hnew i hi)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- A finite record after nominations and the active set have been exposed.
The exterior sites and the tiles are the disjoint blocks of the finite cylinder
used in the physical density. -/
structure NominationRecord (ι : Type*) where
  tile : ι → NominationTile
  exterior : Finset Vertex
  pairwise_disjoint : Pairwise (fun i j ↦ Disjoint (tile i).sites (tile j).sites)
  exterior_disjoint : ∀ i, Disjoint exterior (tile i).sites
  nominated : ι → Option Vertex
  hidden : Finset Vertex

noncomputable def NominationRecord.mass {ι : Type*} [Fintype ι]
    (D : NominationRecord ι) (q : ℝ) (c : ℝ≥0∞) (ω : Config) : ℝ≥0∞ :=
  (∏ x ∈ D.exterior, pairingWeight q (ω x)) *
    ∏ i, (D.tile i).jointMass q c ω (D.nominated i)

/-- The finite physical cylinder used by the nominal sampling kernel. -/
noncomputable def NominationRecord.sites {ι : Type*} [Fintype ι]
    (D : NominationRecord ι) : Finset Vertex :=
  D.exterior ∪ Finset.univ.biUnion (fun i ↦ (D.tile i).sites)

theorem NominationRecord.mass_eq_cylinder_mul {ι : Type*} [Fintype ι]
    (D : NominationRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ≥0∞) (ω : Config) :
    D.mass q c ω = iidLaw q hq (patternCylinder D.sites ω) *
      ∏ i, (D.tile i).mass q c ω (D.nominated i) := by
  classical
  have hd : Disjoint D.exterior (Finset.univ.biUnion fun i ↦ (D.tile i).sites) := by
    apply Finset.disjoint_left.mpr
    intro y hy hyt
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hyt
    exact Finset.disjoint_left.mp (D.exterior_disjoint i) hy hi
  have hp : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) (fun i ↦ (D.tile i).sites) :=
    fun _ _ _ _ hij ↦ D.pairwise_disjoint hij
  rw [iidLaw_patternCylinder, sites, Finset.prod_union hd, Finset.prod_biUnion hp,
    mass]
  simp only [NominationTile.jointMass, Finset.prod_mul_distrib, mul_assoc]

/-- If each hidden site is the nominated site of its tile, changing arbitrary
hidden pairings preserves the joint density of the nominated record. -/
theorem NominationRecord.mass_congr_of_agree_visible {ι : Type*} [Fintype ι]
    (D : NominationRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    {ω ω' : Config}
    (hext : Disjoint D.hidden D.exterior)
    (hhid : ∀ i x, x ∈ D.hidden → x ∈ (D.tile i).sites → D.nominated i = some x)
    (hchoice : ∀ i x, D.nominated i = some x → x ∈ (D.tile i).choices ω)
    (hvis : ∀ x ∉ D.hidden, ω x = ω' x) :
    D.mass q c ω = D.mass q c ω' := by
  classical
  unfold mass
  congr 1
  · apply Finset.prod_congr rfl
    intro x hx
    rw [hvis x (fun hh ↦ Finset.disjoint_left.mp hext hh hx)]
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hi : ∃ x ∈ D.hidden, x ∈ (D.tile i).sites
    · obtain ⟨x, hx, hxt⟩ := hi
      have hn := hhid i x hx hxt
      have hc := hchoice i x hn
      have hagree : ∀ y ∈ (D.tile i).sites.erase x, ω y = ω' y := by
        intro y hy
        obtain ⟨hne, hyt⟩ := Finset.mem_erase.mp hy
        exact hvis y (fun hyh ↦ hne (Option.some.inj ((hhid i y hyh hyt).symm.trans hn)))
      rw [hn, (D.tile i).jointMass_some q hq c hc,
        (D.tile i).jointMass_some q hq c ((D.tile i).choice_of_agree_off hc hagree)]
      rw [Finset.prod_congr rfl
        (fun y hy ↦ congrArg (pairingWeight q) (hagree y hy))]
    · exact (D.tile i).jointMass_congr q c _ (fun x hx ↦ hvis x (fun hh ↦ hi ⟨x, hh, hx⟩))

/-- Replace the pairings at the hidden sites while fixing the visible field. -/
def fill (hidden : Finset Vertex) (ω : Config) (p : (x : hidden) → Pairing) : Config :=
  fun x ↦ if h : x ∈ hidden then p ⟨x, h⟩ else ω x

@[simp] theorem fill_visible (hidden : Finset Vertex) (ω : Config)
    (p : (x : hidden) → Pairing) {x : Vertex} (hx : x ∉ hidden) :
    fill hidden ω p x = ω x := dite_eq_right hx

/-- Conditioning on the finite exposure fiber gives uniform mass to each
complete hidden filling, hence the product of the three-point uniform laws.
The active-set fiber must be stable under every filling. -/
theorem NominationRecord.conditional_mass {ι : Type*} [Fintype ι]
    (D : NominationRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (ω : Config) (stable : Config → Prop) [DecidablePred stable]
    (hext : Disjoint D.hidden D.exterior)
    (hhid : ∀ i x, x ∈ D.hidden → x ∈ (D.tile i).sites → D.nominated i = some x)
    (hchoice : ∀ i x, D.nominated i = some x → x ∈ (D.tile i).choices ω)
    (hstable : ∀ p, stable (fill D.hidden ω p))
    (hpos : D.mass q c ω ≠ 0) (hfin : D.mass q c ω ≠ ⊤)
    (p : (x : D.hidden) → Pairing) :
    D.mass q c (fill D.hidden ω p) /
      (∑ a : (x : D.hidden) → Pairing,
        if stable (fill D.hidden ω a) then D.mass q c (fill D.hidden ω a) else 0) =
        (3 : ℝ≥0∞)⁻¹ ^ D.hidden.card := by
  classical
  have hc : ∀ a : (x : D.hidden) → Pairing,
      D.mass q c (fill D.hidden ω a) = D.mass q c ω :=
    fun a ↦ (D.mass_congr_of_agree_visible q hq c hext hhid hchoice
      (fun x hx ↦ (fill_visible _ _ a hx).symm)).symm
  have hcard : Fintype.card Pairing = 3 := by decide
  simp only [hstable, ite_true, hc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_coe, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = (1 * D.mass q c ω) / ((3 : ℝ≥0∞) ^ D.hidden.card * D.mass q c ω) := by
      rw [one_mul]
    _ = _ := by rw [ENNReal.mul_div_mul_right _ _ hpos hfin, one_div, ENNReal.inv_pow]

section Clocks

variable {ι : Type*}

/-- Empty and rejected nominations both remain obstacles until the lifetime ends. -/
def Potential (lifetime : ι → ℝ) (s : ℝ) (x : ι) : Prop :=
  s < lifetime x

/-- The entire separation history is a function of the clocks and centers. -/
def Eligible (lifetime : ι → ℝ) (distance : ι → ι → ℝ)
    (g : ℝ → ℝ) (z : ι → ℝ) (S s : ℝ) (x : ι) : Prop :=
  Potential lifetime s x ∧
    ∀ t ∈ Set.Icc S s, ∀ y, y ≠ x → Potential lifetime t y →
      g t * Real.exp (-z x) < distance x y

theorem eligible_of_eligible_later (lifetime : ι → ℝ) (distance : ι → ι → ℝ)
    (g : ℝ → ℝ) (z : ι → ℝ) (S : ℝ) {s t : ℝ} (hst : s ≤ t) {x : ι}
    (h : Eligible lifetime distance g z S t x) :
    Eligible lifetime distance g z S s x :=
  ⟨hst.trans_lt h.1, fun r hr ↦ h.2 r ⟨hr.1, hr.2.trans hst⟩⟩

noncomputable def scale (d s : ℝ) : ℝ :=
  d * Real.exp (s / 2)

noncomputable def proximityThreshold (d M S s : ℝ) : ℝ :=
  max (scale d S * M ^ (-(1 / 20 : ℝ))) (scale d s / M)

theorem proximityThreshold_growth {d M S s t : ℝ} (hd : 0 ≤ d) (hM : 0 < M)
    (hst : s ≤ t) :
    proximityThreshold d M S t ≤
      proximityThreshold d M S s * Real.exp ((t - s) / 2) := by
  have he : 1 ≤ Real.exp ((t - s) / 2) := by
    rw [Real.one_le_exp_iff]
    linarith
  have hconstant : 0 ≤ scale d S * M ^ (-(1 / 20 : ℝ)) := by
    unfold scale
    exact mul_nonneg (mul_nonneg hd (Real.exp_pos _).le) (Real.rpow_nonneg hM.le _)
  unfold proximityThreshold
  apply max_le
  · calc
      _ ≤ (scale d S * M ^ (-(1 / 20 : ℝ))) * Real.exp ((t - s) / 2) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hconstant
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hscale : scale d t / M = scale d s / M * Real.exp ((t - s) / 2) := by
      unfold scale
      rw [show t / 2 = s / 2 + (t - s) / 2 by ring, Real.exp_add]
      ring
    rw [hscale]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- A clock must survive its lifetime and its lower threshold for the auxiliary
exponential. The candidate bad events depend only on its two residual clocks. -/
theorem clock_removal_dominated {s h lifetime z lowerNow lowerLater : ℝ}
    (hgrowth : lowerLater ≤ lowerNow + h / 2)
    (hlater : ¬(s + h < lifetime ∧ lowerLater < z)) :
    lifetime - s ≤ h ∨ z - lowerNow ≤ h / 2 := by
  push Not at hlater
  by_cases hlife : lifetime - s ≤ h
  · exact Or.inl hlife
  · exact Or.inr (by linarith [hlater (by linarith)])

/-- For residual exponential clocks of rates 1 and 4000, the two-event
union bound is at most the desired infinitesimal rate times the interval. -/
theorem removal_probability_bound (h : ℝ) :
    (1 - Real.exp (-h)) + (1 - Real.exp (-(4000 * (h / 2)))) ≤ 2001 * h := by
  linarith [Real.add_one_le_exp (-h), Real.add_one_le_exp (-(4000 * (h / 2)))]

/-- The survival function of the actual exponential clock law. -/
theorem expMeasure_tail {rate s : ℝ} (hrate : 0 < rate) (hs : 0 ≤ s) :
    (ProbabilityTheory.expMeasure rate).real (Set.Ioi s) = Real.exp (-(rate * s)) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hrate,
    ite_eq_left hs]
  ring

/-- Under the exponential law restricted to the clock surviving time s, the
conditional chance of a ring within h is the fresh-clock probability. -/
theorem expMeasure_conditional_ring {rate s h : ℝ}
    (hrate : 0 < rate) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    (ProbabilityTheory.expMeasure rate).real (Set.Ioc s (s + h)) /
      (ProbabilityTheory.expMeasure rate).real (Set.Ioi s) =
      1 - Real.exp (-(rate * h)) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  rw [← Set.Ioi_sdiff_Ioi, measureReal_sdiff (Set.Ioi_subset_Ioi (by linarith)) measurableSet_Ioi,
    expMeasure_tail hrate hs, expMeasure_tail hrate (add_nonneg hs hh)]
  rw [show -(rate * (s + h)) = -(rate * h) + -(rate * s) by ring, Real.exp_add,
    sub_div, div_self (Real.exp_ne_zero _), mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

/-- Restricting independent clocks to coordinatewise survival events
preserves the product of the residual clock probabilities. -/
theorem conditional_rings_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rate threshold duration : ι → ℝ) (marked : Finset ι)
    (hrate : ∀ i, 0 < rate i) (hthreshold : ∀ i, 0 ≤ threshold i)
    (hduration : ∀ i, 0 ≤ duration i) :
    (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (rate i)).real
          (Set.pi Set.univ (fun i ↦ if i ∈ marked then
            Set.Ioc (threshold i) (threshold i + duration i) else Set.Ioi (threshold i))) /
      (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (rate i)).real
          (Set.pi Set.univ (fun i ↦ Set.Ioi (threshold i))) =
        ∏ i ∈ marked, (1 - Real.exp (-(rate i * duration i))) := by
  classical
  let _ : ∀ i, IsProbabilityMeasure (ProbabilityTheory.expMeasure (rate i)) :=
    fun i ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hrate i)
  unfold Measure.real
  simp only [Measure.pi_pi, ENNReal.toReal_prod]
  rw [← Finset.prod_div_distrib]
  trans ∏ i, if i ∈ marked then 1 - Real.exp (-(rate i * duration i)) else 1
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ marked
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact expMeasure_conditional_ring (hrate i) (hthreshold i) (hduration i)
    · rw [ite_eq_right hi, ite_eq_right hi]
      change (ProbabilityTheory.expMeasure (rate i)).real (Set.Ioi (threshold i)) /
        (ProbabilityTheory.expMeasure (rate i)).real (Set.Ioi (threshold i)) = 1
      rw [expMeasure_tail (hrate i) (hthreshold i), div_self (Real.exp_ne_zero _)]
  · simp [Finset.prod_ite_mem]

/-- The set of separation thresholds tested up to time s. Taking the
supremum with zero accounts for the support of the exponential variable. -/
def separationLogTests {ι : Type*} (lifetime : ι → ℝ) (distance : ι → ι → ℝ)
    (g : ℝ → ℝ) (S s : ℝ) (i : ι) : Set ℝ :=
  insert 0 {b | ∃ t ∈ Set.Icc S s, ∃ j, j ≠ i ∧ Potential lifetime t j ∧
    b = Real.log (g t / distance i j)}

noncomputable def separationLogBound {ι : Type*} (lifetime : ι → ℝ)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s : ℝ) (i : ι) : ℝ :=
  sSup (separationLogTests lifetime distance g S s i)

/-- A newly restrictive competitor was also potential at the earlier time.
The running supremum can therefore grow at most by the log-scale increment. -/
theorem separationLogBound_growth {ι : Type*} (lifetime : ι → ℝ) (distance : ι → ι → ℝ)
    (g : ℝ → ℝ) (S : ℝ) {s t : ℝ} (i : ι) (hSs : S ≤ s) (hst : s ≤ t)
    (hdist : ∀ j, j ≠ i → 0 < distance i j) (hg : ∀ u, 0 < g u)
    (hgrowth : ∀ u v, u ≤ v → g v ≤ g u * Real.exp ((v - u) / 2))
    (hbdd : BddAbove (separationLogTests lifetime distance g S s i)) :
    separationLogBound lifetime distance g S t i ≤
      separationLogBound lifetime distance g S s i + (t - s) / 2 := by
  unfold separationLogBound
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro b hb
  rcases Set.mem_insert_iff.mp hb with (rfl | hb)
  · have hz := le_csSup hbdd (Set.mem_insert 0 _)
    linarith
  · obtain ⟨u, hu, j, hji, hlife, rfl⟩ := hb
    by_cases hus : u ≤ s
    · have hmem : Real.log (g u / distance i j) ∈ separationLogTests lifetime distance g S s i :=
        Set.mem_insert_of_mem _ ⟨u, ⟨hu.1, hus⟩, j, hji, hlife, rfl⟩
      have hle := le_csSup hbdd hmem
      linarith
    · have hmem : Real.log (g s / distance i j) ∈ separationLogTests lifetime distance g S s i :=
        Set.mem_insert_of_mem _ ⟨s, ⟨hSs, le_rfl⟩, j, hji,
          (le_of_not_ge hus).trans_lt hlife, rfl⟩
      have hle := le_csSup hbdd hmem
      have hlog := (Real.log_le_log_iff (hg u)
        (mul_pos (hg s) (Real.exp_pos _))).mpr (hgrowth s u (le_of_not_ge hus))
      rw [Real.log_mul (hg s).ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
      rw [Real.log_div (hg s).ne' (hdist j hji).ne'] at hle
      rw [Real.log_div (hg u).ne' (hdist j hji).ne']
      linarith [hu.2]

private theorem separationLog_lt_iff {g distance z : ℝ} (hg : 0 < g)
    (hdistance : 0 < distance) :
    Real.log (g / distance) < z ↔ g * Real.exp (-z) < distance := by
  rw [Real.log_lt_iff_lt_exp (div_pos hg hdistance), div_lt_iff₀ hdistance,
    Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos z), mul_comm distance]

theorem eligible_of_separationLogBound_lt {ι : Type*} (lifetime : ι → ℝ)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (z : ι → ℝ) {S s : ℝ} {i : ι}
    (hdist : ∀ j, j ≠ i → 0 < distance i j) (hg : ∀ t, 0 < g t)
    (hbdd : BddAbove (separationLogTests lifetime distance g S s i))
    (hpotential : Potential lifetime s i)
    (hbound : separationLogBound lifetime distance g S s i < z i) :
    Eligible lifetime distance g z S s i := by
  refine ⟨hpotential, fun t ht j hji hp ↦ ?_⟩
  apply (separationLog_lt_iff (hg t) (hdist j hji)).mp
  exact (le_csSup hbdd (Set.mem_insert_of_mem _
    ⟨t, ht, j, hji, hp, rfl⟩)).trans_lt hbound

theorem separationLogBound_le_of_eligible {ι : Type*} (lifetime : ι → ℝ)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (z : ι → ℝ) {S s : ℝ} {i : ι}
    (hdist : ∀ j, j ≠ i → 0 < distance i j) (hg : ∀ t, 0 < g t)
    (hz : 0 ≤ z i) (heligible : Eligible lifetime distance g z S s i) :
    separationLogBound lifetime distance g S s i ≤ z i := by
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro b hb
  rcases Set.mem_insert_iff.mp hb with (rfl | hb)
  · exact hz
  · obtain ⟨t, ht, j, hji, hp, rfl⟩ := hb
    exact ((separationLog_lt_iff (hg t) (hdist j hji)).mpr
      (heligible.2 t ht j hji hp)).le

end Clocks

section InspectionGeometry

variable {X : Type*} [PseudoMetricSpace X]

/-- A proximity-limited inspection ball misses a nominee in a different
potential tile. Use the sup metric on the real coordinate pairs. -/
theorem nominee_outside_inspection {center other nominee otherNominee : X}
    {d α R : ℝ} (hd : 1 ≤ d) (hα : α ≤ 1 / 4)
    (hcenters : 20 * d ≤ dist center other) (hR : 0 ≤ R)
    (hnear : R ≤ dist center other)
    (hnom : dist center nominee ≤ d) (hother : dist other otherNominee ≤ d) :
    α * R + 2 < dist nominee otherNominee := by
  have htriangle : dist center other ≤
      dist center nominee + dist nominee otherNominee + dist other otherNominee := by
    calc
      _ ≤ dist center otherNominee + dist otherNominee other := dist_triangle _ _ _
      _ ≤ _ := by
        rw [dist_comm otherNominee other]
        exact add_le_add (dist_triangle center nominee otherNominee) le_rfl
  have hsize : α * R ≤ dist center other / 4 := by
    calc
      _ ≤ (1 / 4) * R := mul_le_mul_of_nonneg_right hα hR
      _ ≤ _ := by linarith
  linarith

/-- Every switch can clear at most one eligible tile. Each radius input is
bounded by the distance to any other potential center. -/
theorem one_center_cleared_per_switch {center other switch : X} {d α r t : ℝ}
    (hd : 1 ≤ d) (hα : α ≤ 1 / 4) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hcenters : 20 * d ≤ dist center other)
    (hrdist : r ≤ dist center other) (htdist : t ≤ dist center other)
    (hleft : dist center switch ≤ 2 * d + 2 + α * r)
    (hright : dist other switch ≤ 2 * d + 2 + α * t) : False := by
  have htriangle := dist_triangle center switch other
  rw [dist_comm switch other] at htriangle
  have hrα := mul_le_mul_of_nonneg_right hα hr
  have htα := mul_le_mul_of_nonneg_right hα ht
  linarith

end InspectionGeometry

/-- The first matching scale is within one adjacent packing comparison.
At the initial scale the base estimate supplies the upper bound. -/
theorem matchedScale_bounds (q : ℝ) (hq : 0 < q ∧ q < 1) {i a : ℕ}
    {lam B C : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hia : i ≤ a)
    (hmatch : lam ≤ (2 : ℝ) ^ a / Real.sqrt (κ q hq a))
    (hmin : ∀ j, i ≤ j → j < a → (2 : ℝ) ^ j / Real.sqrt (κ q hq j) < lam)
    (hbase : (2 : ℝ) ^ i ≤ B * (lam * Real.sqrt (κ q hq i)))
    (hback : ∀ j, κ q hq j ≤ C * κ q hq (j + 1)) :
    lam * Real.sqrt (κ q hq a) ≤ (2 : ℝ) ^ a ∧
      (2 : ℝ) ^ a ≤ max B (2 * Real.sqrt C) * (lam * Real.sqrt (κ q hq a)) := by
  have hs (j : ℕ) : 0 < Real.sqrt (κ q hq j) :=
    Real.sqrt_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_κ q hq j))
  constructor
  · exact (le_div_iff₀ (hs a)).mp hmatch
  · by_cases hae : a = i
    · subst a
      exact hbase.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg hlam (hs i).le))
    · obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by omega)
      have hstage := (div_lt_iff₀ (hs j)).mp (hmin j (by omega) (by omega))
      have hroot := Real.sqrt_le_sqrt (hback j)
      rw [Real.sqrt_mul hC] at hroot
      calc
        _ = 2 * (2 : ℝ) ^ j := by rw [pow_succ, mul_comm]
        _ ≤ 2 * (lam * Real.sqrt (κ q hq j)) :=
          mul_le_mul_of_nonneg_left hstage.le (by norm_num)
        _ ≤ 2 * (lam * (Real.sqrt C * Real.sqrt (κ q hq (j + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hlam) (by norm_num)
        _ = (2 * Real.sqrt C) * (lam * Real.sqrt (κ q hq (j + 1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg hlam (hs (j + 1)).le)

section Wires

/-- Active sites and sites outside the cut are both stopping vertices. -/
def spliceInterior (inside active : Finset Vertex) : Finset Vertex := inside \ active

/-- The outward dart names the incidence even when two wires have the same end
vertices or a wire has both ends at one active site. -/
structure WireEnd (inside active : Finset Vertex) where
  dart : Dart
  atStop : dart.tail ∉ spliceInterior inside active
  crossesOrInside : dart.tail ∈ inside ∨ dart.head ∈ inside
  deriving DecidableEq

theorem WireEnd.dart_injective {inside active : Finset Vertex} :
    Injective (WireEnd.dart (inside := inside) (active := active)) := by
  intro a b h
  cases a
  cases b
  cases h
  rfl

instance {inside active : Finset Vertex} : Finite (WireEnd inside active) := by
  let darts : Set Dart := {e | e.tail ∈ inside} ∪ Dart.reverse '' {e | e.tail ∈ inside}
  have hf : darts.Finite :=
    (finite_darts_of_tails inside).union ((finite_darts_of_tails inside).image Dart.reverse)
  let _ : Finite darts := hf
  refine Finite.of_injective (fun a : WireEnd inside active ↦ (⟨a.dart, ?_⟩ : darts)) ?_
  · rcases a.crossesOrInside with h | h
    · exact Or.inl h
    · exact Or.inr ⟨a.dart.reverse, h, a.dart.reverse_reverse⟩
  · intro a b h
    exact WireEnd.dart_injective (congrArg Subtype.val h)

/-- The ordinary terminal trace through inactive vertices is reused here. A
single bond with two stopping endpoints is also a wire. -/
noncomputable def WireEnd.trace {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) : List Dart :=
  if h : a.dart.head ∈ spliceInterior inside active then
    (CutStub.mk a.dart h a.atStop).trace ω
  else [a.dart]

theorem WireEnd.trace_eq_of_agree_inactive {inside active : Finset Vertex}
    (a : WireEnd inside active) {ω ω' : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = ω' x) :
    a.trace ω = a.trace ω' := by
  unfold trace
  split
  · exact CutStub.trace_eq_of_agree _ h
  · rfl

theorem WireEnd.trace_bond_nodup {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) : (a.trace ω |>.map Dart.bond).Nodup := by
  unfold trace
  split
  · exact CutStub.trace_bond_nodup _ _
  · simp

noncomputable def WireEnd.lastDart {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) : Dart :=
  if h : a.dart.head ∈ spliceInterior inside active then
    (successor ω)^[(CutStub.mk a.dart h a.atStop).exitIndex ω] a.dart
  else a.dart

theorem WireEnd.lastDart_head_stop {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) :
    (a.lastDart ω).head ∉ spliceInterior inside active := by
  unfold lastDart
  split
  · exact CutStub.head_exitIndex _ _
  · assumption

theorem WireEnd.lastDart_crossesOrInside {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) :
    (a.lastDart ω).tail ∈ inside ∨ (a.lastDart ω).head ∈ inside := by
  classical
  unfold lastDart
  split
  · rename_i h
    let stub := CutStub.mk a.dart h a.atStop
    change (((successor ω)^[stub.exitIndex ω] a.dart).tail ∈ inside ∨ _)
    left
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (CutStub.exitIndex_pos stub ω).ne'
    rw [hn, Function.iterate_succ_apply', successor_tail]
    have hi := CutStub.head_before_exitIndex stub ω (n := n) (hn ▸ Nat.lt_succ_self n)
    exact Finset.mem_sdiff.mp hi |>.1
  · exact a.crossesOrInside

/-- The incidence at the other end, directed back into the same wire. -/
noncomputable def WireEnd.other {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) : WireEnd inside active where
  dart := (a.lastDart ω).reverse
  atStop := a.lastDart_head_stop ω
  crossesOrInside := by
    change (a.lastDart ω).head ∈ inside ∨ (a.lastDart ω).reverse.head ∈ inside
    rw [Dart.head_reverse]
    exact (a.lastDart_crossesOrInside ω).symm

theorem reverse_iterate_suffix (ω : Config) (a : Dart) (n : ℕ) :
    ∀ j ≤ n, (successor ω)^[j] (((successor ω)^[n] a).reverse) =
      ((successor ω)^[n - j] a).reverse := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hindex : n - j = (n - (j + 1)) + 1 := by omega
    rw [iterate_succ_apply', ih (by omega), hindex, iterate_succ_apply',
      reverse_successor, Equiv.apply_symm_apply]

theorem WireEnd.other_other {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) : (a.other ω).other ω = a := by
  classical
  apply dart_injective
  change ((a.other ω).lastDart ω).reverse = a.dart
  by_cases hfirst : a.dart.head ∈ spliceInterior inside active
  · let f := CutStub.mk a.dart hfirst a.atStop
    let n := f.exitIndex ω
    have hn : 0 < n := f.exitIndex_pos ω
    have hr : (a.other ω).dart = (((successor ω)^[n] a.dart).reverse) := by
      change (a.lastDart ω).reverse = _
      simp [lastDart, hfirst, f, n]
    have hs : (a.other ω).dart.head ∈ spliceInterior inside active := by
      have hn' : n = (n - 1) + 1 := by omega
      rw [hr, Dart.head_reverse, hn', iterate_succ_apply', successor_tail]
      exact f.head_before_exitIndex ω (by change n - 1 < n; omega)
    let b := CutStub.mk (a.other ω).dart hs (a.other ω).atStop
    have hreplay (j : ℕ) (hj : j ≤ n) :
        (successor ω)^[j] b.dart = ((successor ω)^[n - j] a.dart).reverse := by
      change (successor ω)^[j] (a.other ω).dart = _
      rw [hr, reverse_iterate_suffix ω a.dart n j hj]
    have hlast : ((successor ω)^[n] b.dart).head ∉ spliceInterior inside active := by
      simpa only [hreplay n le_rfl, Nat.sub_self, iterate_zero, id_eq, Dart.head_reverse]
        using a.atStop
    have hbefore : ∀ j < n, ((successor ω)^[j] b.dart).head ∈ spliceInterior inside active := by
      intro j hj
      have hl : n - j = (n - j - 1) + 1 := by omega
      rw [hreplay j hj.le, Dart.head_reverse, hl, iterate_succ_apply', successor_tail]
      exact f.head_before_exitIndex ω (by change n - j - 1 < n; omega)
    have hb : b.exitIndex ω = n := by
      apply le_antisymm
      · by_contra! h
        exact hlast (b.head_before_exitIndex ω h)
      · by_contra! h
        exact b.head_exitIndex ω (hbefore _ h)
    unfold lastDart
    rw [dite_eq_left hs]
    change ((successor ω)^[b.exitIndex ω] b.dart).reverse = a.dart
    simp [hb, hreplay n le_rfl]
  · have hr : (a.other ω).dart = a.dart.reverse := by
      simp [other, lastDart, hfirst]
    have hs : (a.other ω).dart.head ∉ spliceInterior inside active := by
      simpa [hr] using a.atStop
    rw [lastDart, dite_eq_right hs, hr, Dart.reverse_reverse]

theorem WireEnd.other_ne_self {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) : a.other ω ≠ a := by
  classical
  intro h
  have he := congrArg WireEnd.dart h
  change (a.lastDart ω).reverse = a.dart at he
  have he' : a.lastDart ω = a.dart.reverse := by
    simpa using congrArg Dart.reverse he
  unfold lastDart at he'
  split at he'
  · exact iterate_ne_reverse ω _ a.dart he'
  · exact a.dart.reverse_ne he'.symm

/-- The unordered pair gives a wire ID without coalescing parallel wires. -/
noncomputable def WireEnd.wireId {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) : Finset (WireEnd inside active) :=
  {a, a.other ω}

theorem WireEnd.wireId_eq_iff {inside active : Finset Vertex}
    (a b : WireEnd inside active) (ω : Config) :
    a.wireId ω = b.wireId ω ↔ a = b ∨ a = b.other ω := by
  constructor
  · intro h
    have ha : a ∈ a.wireId ω := by simp [wireId]
    rw [h] at ha
    simpa [wireId] using ha
  · rintro (rfl | rfl)
    · rfl
    · simp [wireId, other_other, Finset.pair_comm]

/-- Evaluate after the switch. The result uses the arriving directed bond
and therefore distinguishes the two possible visits to a lattice site. -/
noncomputable def firstActiveArrival {inside : Finset Vertex} (active : Finset Vertex)
    (a : CutStub inside) (ω : Config) : Option Dart :=
  let start : WireEnd inside active :=
    ⟨a.dart, fun h ↦ a.tail_outside (Finset.mem_sdiff.mp h).1, Or.inr a.head_inside⟩
  let arrival := start.lastDart ω
  if arrival.head ∈ inside then some arrival else none

theorem firstActiveArrival_head_mem {inside active : Finset Vertex}
    (a : CutStub inside) (ω : Config) {arriving : Dart}
    (h : firstActiveArrival active a ω = some arriving) :
    arriving.head ∈ active ∧ arriving.head ∈ inside := by
  unfold firstActiveArrival at h
  dsimp only at h
  split at h
  · rename_i hinside
    cases h
    constructor
    · by_contra hna
      apply WireEnd.lastDart_head_stop _ ω
      exact Finset.mem_sdiff.mpr ⟨hinside, hna⟩
    · exact hinside
  · contradiction

theorem firstActiveArrival_first {inside active : Finset Vertex}
    (a : CutStub inside) (ω : Config) {arriving : Dart}
    (h : firstActiveArrival active a ω = some arriving) :
    ∃ n : ℕ, (successor ω)^[n] a.dart = arriving ∧
      ∀ j < n, ((successor ω)^[j] a.dart).head ∈ inside ∧
        ((successor ω)^[j] a.dart).head ∉ active := by
  classical
  let start : WireEnd inside active :=
    ⟨a.dart, fun h ↦ a.tail_outside (Finset.mem_sdiff.mp h).1, Or.inr a.head_inside⟩
  change (if (start.lastDart ω).head ∈ inside then some (start.lastDart ω) else none) =
    some arriving at h
  split at h
  · have he : start.lastDart ω = arriving := Option.some.inj h
    by_cases hi : a.dart.head ∈ spliceInterior inside active
    · let cut := CutStub.mk a.dart hi start.atStop
      have hlast : start.lastDart ω = (successor ω)^[cut.exitIndex ω] a.dart := by
        simp [WireEnd.lastDart, start, cut, hi]
      refine ⟨cut.exitIndex ω, hlast.symm.trans he, fun j hj ↦ ?_⟩
      exact Finset.mem_sdiff.mp (cut.head_before_exitIndex ω hj)
    · refine ⟨0, ?_, fun _ hj ↦ False.elim (Nat.not_lt_zero _ hj)⟩
      simpa [WireEnd.lastDart, start, hi] using he
  · contradiction

/-- Trace backwards from the modified first active arrival to the local
test boundary. The reverse of the first outgoing dart gives the oriented
local start. -/
noncomputable def recoverLocalStub (inside : Finset Vertex) (ω : Config)
    (arriving : Dart) : Option (CutStub inside) := by
  classical
  exact if h : ∃ j, ((successor ω)^[j] arriving.reverse).head ∉ inside then
    let inward := ((successor ω)^[Nat.find h] arriving.reverse).reverse
    if hb : inward.head ∈ inside ∧ inward.tail ∉ inside then
      some ⟨inward, hb.1, hb.2⟩
    else none
  else none

theorem recoverLocalStub_eq {inside : Finset Vertex} (ω : Config) (a : CutStub inside)
    {i : ℕ} (hi : i ≤ a.exitIndex ω) :
    recoverLocalStub inside ω ((successor ω)^[i] a.dart) = some a := by
  classical
  have hstay : ∀ j < i,
      ((successor ω)^[j] (((successor ω)^[i] a.dart).reverse)).head ∈ inside := by
    intro j hj
    rw [reverse_iterate_suffix ω a.dart i j hj.le, Dart.head_reverse,
      show i - j = (i - j - 1) + 1 by omega, iterate_succ_apply', successor_tail]
    exact a.head_before_exitIndex ω (by omega)
  have he : ∃ j, ((successor ω)^[j] (((successor ω)^[i] a.dart).reverse)).head ∉ inside := by
    refine ⟨i, ?_⟩
    simpa only [reverse_iterate_suffix ω a.dart i i le_rfl, Nat.sub_self,
      iterate_zero, id_eq, Dart.head_reverse] using a.tail_outside
  have hfind : Nat.find he = i := by
    apply le_antisymm
    · apply Nat.find_min'
      simpa only [reverse_iterate_suffix ω a.dart i i le_rfl, Nat.sub_self,
        iterate_zero, id_eq, Dart.head_reverse] using a.tail_outside
    · by_contra! hj
      exact Nat.find_spec he (hstay _ hj)
  unfold recoverLocalStub
  rw [dite_eq_left he]
  dsimp only
  have hback :
      ((successor ω)^[Nat.find he] (((successor ω)^[i] a.dart).reverse)).reverse = a.dart := by
    simp only [hfind, reverse_iterate_suffix ω a.dart i i le_rfl, Nat.sub_self,
      iterate_zero, id_eq, Dart.reverse_reverse]
  split
  · have hinj : Injective (CutStub.dart (inside := inside)) := by
      intro a b h
      cases a
      cases b
      cases h
      rfl
    exact congrArg some (hinj hback)
  · rename_i htest
    apply False.elim (htest ?_)
    rw [hback]
    exact ⟨a.head_inside, a.tail_outside⟩

/-- The diameter event uses the interpolated physical bonds, including when a
wire has both endpoints at one lattice site. The inside cut coordinates may
truncate the first and last bond. -/
def WireEnd.hasSpan {inside active : Finset Vertex} (a : WireEnd inside active)
    (ω : Config) (start finish span : ℝ) : Prop :=
  ∃ p ∈ TraceSegment.trimmedPoints (a.trace ω) start finish,
    ∃ q ∈ TraceSegment.trimmedPoints (a.trace ω) start finish, span ≤ euclideanDistance p q

end Wires

section Returns

/-- Initial dart and successive directed bonds, ending at the bond of index n. -/
def dartPrefix (ω : Config) (e : Dart) (n : ℕ) : List Dart :=
  List.ofFn fun i : Fin (n + 1) ↦ (successor ω)^[i.val] e

private theorem iterate_agree_on_heads {ω ω' : Config} {e : Dart} {n : ℕ}
    (h : ∀ i < n, ω (((successor ω)^[i] e).head) = ω' (((successor ω)^[i] e).head)) :
    ∀ i ≤ n, (successor ω)^[i] e = (successor ω')^[i] e := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    rw [iterate_succ_apply', iterate_succ_apply', ← ih (by omega)]
    have he := h i (by omega)
    let a := (successor ω)^[i] e
    change (⟨a.head, (ω a.head).mate a.direction.opposite⟩ : Dart) =
      ⟨a.head, (ω' a.head).mate a.direction.opposite⟩
    rw [he]

/-- Test for a first return to the blank site. The interior restriction permits
a local inspection region or a physical cut. The trace test concerns physical
darts only and does not inspect the blank pairing. -/
def ReturnWithin (ω : Config) (x : Vertex) (interior : Set Vertex)
    (traceTest : List Dart → Prop) : Prop :=
  ∃ (dir : Direction) (n : ℕ),
    let e : Dart := ⟨x, dir⟩
    ((successor ω)^[n] e).head = x ∧
    (∀ i < n, ((successor ω)^[i] e).head ∈ interior ∧ ((successor ω)^[i] e).head ≠ x) ∧
    traceTest (dartPrefix ω e n)

theorem ReturnWithin.mono {ω : Config} {x : Vertex} {interior interior' : Set Vertex}
    {test test' : List Dart → Prop} (hinterior : interior ⊆ interior')
    (htest : ∀ a, test a → test' a) (h : ReturnWithin ω x interior test) :
    ReturnWithin ω x interior' test' := by
  obtain ⟨dir, n, hlast, hreads, htestω⟩ := h
  exact ⟨dir, n, hlast, fun i hi ↦ ⟨hinterior (hreads i hi).1, (hreads i hi).2⟩, htest _ htestω⟩

theorem ReturnWithin.congr {ω ω' : Config} {x : Vertex} {interior : Set Vertex}
    {test : List Dart → Prop}
    (h : ∀ y ∈ interior, y ≠ x → ω y = ω' y) :
    ReturnWithin ω x interior test ↔ ReturnWithin ω' x interior test := by
  suffices step : ∀ {a b : Config}, (∀ y ∈ interior, y ≠ x → a y = b y) →
      ReturnWithin a x interior test → ReturnWithin b x interior test from
    ⟨step h, step (fun y hy hne ↦ (h y hy hne).symm)⟩
  intro a b hab hreturn
  obtain ⟨dir, n, hlast, hreads, htest⟩ := hreturn
  let e : Dart := ⟨x, dir⟩
  have hagree := iterate_agree_on_heads (ω := a) (ω' := b) (e := e) (n := n)
    (fun i hi ↦ hab _ (hreads i hi).1 (hreads i hi).2)
  have hp : dartPrefix a e n = dartPrefix b e n := by
    unfold dartPrefix
    congr
    funext i
    exact hagree i (Nat.le_of_lt_succ i.isLt)
  refine ⟨dir, n, ?_, ?_, hp ▸ htest⟩
  · rw [← hagree n le_rfl]
    exact hlast
  · intro i hi
    rw [← hagree i hi.le]
    exact hreads i hi

/-- Deferred inspection for any test in a region that misses all other hidden
sites. This includes the site's own pairing among the coordinates one can
replace. -/
theorem returnWithin_fill_iff (hidden : Finset Vertex) (ω : Config)
    (p : (x : hidden) → Pairing) (x : Vertex) (interior : Set Vertex)
    (test : List Dart → Prop)
    (h : ∀ y ∈ interior, y ≠ x → y ∉ hidden) :
    ReturnWithin (fill hidden ω p) x interior test ↔ ReturnWithin ω x interior test :=
  ReturnWithin.congr fun y hy hne ↦ fill_visible hidden ω p (h y hy hne)

/-- The active set decreases as more sites fail the clock history or grow a
short return. The return predicate is tested on the fixed physical field. -/
theorem active_antitone {ι : Type*} (lifetime : ι → ℝ) (distance : ι → ι → ℝ)
    (g : ℝ → ℝ) (z : ι → ℝ) (S : ℝ) (ω : Config) (interior : Set Vertex)
    (test : ℝ → List Dart → Prop)
    (htest : ∀ {s t}, s ≤ t → ∀ a, test s a → test t a)
    (x : ι) (nominee : Vertex) {s t : ℝ} (hst : s ≤ t)
    (h : Eligible lifetime distance g z S t x ∧
      ¬ ReturnWithin ω nominee interior (test t)) :
    Eligible lifetime distance g z S s x ∧
      ¬ ReturnWithin ω nominee interior (test s) :=
  ⟨eligible_of_eligible_later lifetime distance g z S hst h.1,
    fun hs ↦ h.2 (hs.mono (fun _ hy ↦ hy) (htest hst))⟩

/-- The diameter test includes the points between lattice vertices. -/
def diameterAtMost (r : ℝ) (trace : List Dart) : Prop :=
  ∀ e ∈ trace, ∀ f ∈ trace, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
    euclideanDistance (e.point u) (f.point v) ≤ r

private theorem dist_le_euclideanDistance (x y : Point) :
    dist x y ≤ euclideanDistance x y := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, euclideanDistance]
  refine max_le ?_ ?_
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- A short return can be recognized inside the sup ball of its diameter.
This applies unchanged when the search also stops at a physical cut. -/
theorem shortReturn_iff_in_ball (ω : Config) (x : Vertex)
    (inside : Set Vertex) (r : ℝ) :
    ReturnWithin ω x inside (diameterAtMost r) ↔
      ReturnWithin ω x (inside ∩ {y | dist x.toPoint y.toPoint ≤ r}) (diameterAtMost r) := by
  constructor
  · rintro ⟨dir, n, hlast, hreads, hdiam⟩
    let e : Dart := ⟨x, dir⟩
    refine ⟨dir, n, hlast, fun i hi ↦ ⟨⟨(hreads i hi).1, ?_⟩, (hreads i hi).2⟩, hdiam⟩
    have hstart : e ∈ dartPrefix ω e n := by
      unfold dartPrefix
      exact List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩
    have hdart : (successor ω)^[i] e ∈ dartPrefix ω e n := by
      unfold dartPrefix
      exact List.mem_ofFn.mpr ⟨⟨i, by omega⟩, rfl⟩
    have h := hdiam e hstart ((successor ω)^[i] e) hdart 0 (by simp) 1 (by simp)
    exact (dist_le_euclideanDistance _ _).trans (by simpa [Dart.point, e] using h)
  · exact ReturnWithin.mono Set.inter_subset_left (fun _ h ↦ h)

/-- The complete clock-only and short-return test at a sampled nominee. -/
def SampledActive {ι : Type*} (lifetime : ι → ℝ) (distance : ι → ι → ℝ)
    (g : ℝ → ℝ) (z : ι → ℝ) (S s α : ℝ) (nomination : ι → Option Vertex)
    (ω : Config) (inside : Set Vertex) (i : ι) : Prop :=
  Eligible lifetime distance g z S s i ∧
    ∃ x ∈ inside, nomination i = some x ∧
      ¬ ReturnWithin ω x inside (diameterAtMost (α * (g s * Real.exp (-z i))))

theorem sampledActive_mono_inside {ι : Type*} (lifetime : ι → ℝ) (distance : ι → ι → ℝ)
    (g : ℝ → ℝ) (z : ι → ℝ) (S s α : ℝ) (nomination : ι → Option Vertex)
    (ω : Config) {cut : Set Vertex} {i : ι} {x : Vertex}
    (hactive : SampledActive lifetime distance g z S s α nomination ω Set.univ i)
    (hnom : nomination i = some x) (hcut : x ∈ cut) :
    SampledActive lifetime distance g z S s α nomination ω cut i := by
  obtain ⟨he, y, _, hny, hr⟩ := hactive
  cases Option.some.inj (hny.symm.trans hnom)
  exact ⟨he, x, hcut, hnom, fun h ↦ hr (h.mono (Set.subset_univ _) (fun _ h ↦ h))⟩

/-- If a clock-limited ball excludes every other hidden nominee, replacing
any collection of active pairings preserves the test at this center. -/
theorem sampledActive_fill_iff {ι : Type*} (lifetime : ι → ℝ) (distance : ι → ι → ℝ)
    (g : ℝ → ℝ) (z : ι → ℝ) (S s α : ℝ) (nomination : ι → Option Vertex)
    (ω : Config) (inside : Set Vertex) (hidden : Finset Vertex)
    (p : (x : hidden) → Pairing) (i : ι)
    (hmiss : Eligible lifetime distance g z S s i → ∀ x ∈ inside,
      nomination i = some x → ∀ y ∈ inside, y ≠ x →
      dist x.toPoint y.toPoint ≤ α * (g s * Real.exp (-z i)) → y ∉ hidden) :
    SampledActive lifetime distance g z S s α nomination (fill hidden ω p) inside i ↔
      SampledActive lifetime distance g z S s α nomination ω inside i := by
  unfold SampledActive
  apply and_congr_right
  intro he
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  apply and_congr_right
  intro hn
  rw [shortReturn_iff_in_ball (fill _ _ _) x,
    shortReturn_iff_in_ball ω x, returnWithin_fill_iff]
  exact fun y hy hne ↦ hmiss he x hx hn y hy.1 hne hy.2

/-- The geometric separation proves fiber stability whenever every hidden
site is nominated by a potential center. Empty or ineligible centers can
still enter the separation test. -/
theorem sampledActive_fill_iff_of_spacing {ι : Type*}
    (center : ι → Point) (lifetime : ι → ℝ) (g : ℝ → ℝ) (z : ι → ℝ)
    {S s α d : ℝ} (hSs : S ≤ s) (hd : 1 ≤ d) (hα : α ≤ 1 / 4) (hg : 0 ≤ g s)
    (nomination : ι → Option Vertex) (ω : Config) (inside : Set Vertex)
    (hidden : Finset Vertex) (p : (x : hidden) → Pairing) (i : ι)
    (hspacing : ∀ a b, a ≠ b → 20 * d ≤ dist (center a) (center b))
    (hnear : ∀ a x, nomination a = some x → dist (center a) x.toPoint ≤ d)
    (hhidden : ∀ y ∈ hidden, ∃ a, Potential lifetime s a ∧ nomination a = some y) :
    SampledActive lifetime (fun a b ↦ dist (center a) (center b)) g z S s α
        nomination (fill hidden ω p) inside i ↔
      SampledActive lifetime (fun a b ↦ dist (center a) (center b)) g z S s α
        nomination ω inside i := by
  apply sampledActive_fill_iff
  intro heligible x _ hnom y _ hyx hy hyhidden
  obtain ⟨j, hp, hnj⟩ := hhidden y hyhidden
  have hji : j ≠ i := by
    rintro rfl
    exact hyx (Option.some.inj (hnj.symm.trans hnom))
  have hr := heligible.2 s ⟨hSs, le_rfl⟩ j hji hp
  have hout := nominee_outside_inspection hd hα (hspacing i j hji.symm)
    (mul_nonneg hg (Real.exp_pos _).le) hr.le (hnear i x hnom) (hnear j y hnj)
  linarith

open Classical in
/-- The finite pairing law conditional on the actual clock tests and their
active set. The rectangle law for the residual clocks is separate. -/
theorem NominationRecord.conditional_mass_at_clocks {ι : Type*} [Fintype ι]
    (D : NominationRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (center : ι → Point) (lifetime : ι → ℝ) (g : ℝ → ℝ) (z : ι → ℝ)
    {S s α d : ℝ} (hSs : S ≤ s) (hd : 1 ≤ d) (hα : α ≤ 1 / 4) (hg : 0 ≤ g s)
    (ω : Config) (inside : Set Vertex)
    (hspacing : ∀ a b, a ≠ b → 20 * d ≤ dist (center a) (center b))
    (hnear : ∀ a x, D.nominated a = some x → dist (center a) x.toPoint ≤ d)
    (hhidden : ∀ y ∈ D.hidden, ∃ a, Potential lifetime s a ∧ D.nominated a = some y)
    (hext : Disjoint D.hidden D.exterior)
    (hhid : ∀ i x, x ∈ D.hidden → x ∈ (D.tile i).sites → D.nominated i = some x)
    (hchoice : ∀ i x, D.nominated i = some x → x ∈ (D.tile i).choices ω)
    (hpos : D.mass q c ω ≠ 0) (hfin : D.mass q c ω ≠ ⊤)
    (p : (x : D.hidden) → Pairing) :
    let active (field : Config) := SampledActive lifetime
      (fun a b ↦ dist (center a) (center b)) g z S s α D.nominated field inside
    D.mass q c (fill D.hidden ω p) /
      (∑ a : (x : D.hidden) → Pairing,
        if ∀ i, active (fill D.hidden ω a) i ↔ active ω i
        then D.mass q c (fill D.hidden ω a) else 0) =
      (3 : ℝ≥0∞)⁻¹ ^ D.hidden.card := by
  let active (field : Config) := SampledActive lifetime
    (fun a b ↦ dist (center a) (center b)) g z S s α D.nominated field inside
  let stable (field : Config) : Prop := ∀ i, active field i ↔ active ω i
  have hstable (a : (x : D.hidden) → Pairing) : stable (fill D.hidden ω a) := by
    intro i
    exact sampledActive_fill_iff_of_spacing center lifetime g z hSs hd hα hg
      D.nominated ω inside D.hidden a i hspacing hnear hhidden
  exact D.conditional_mass q hq c ω stable hext hhid hchoice hstable hpos hfin p

end Returns

/-- The leftover is oriented from its gap-window end. The target path can be
read in a different field during the second undo. -/
noncomputable def leftoverContact {inside : Finset Vertex}
    (leftover : CutStub inside) (field : Config) (target : CutStub inside)
    (targetField : Config) : Option Surgery.Arrival :=
  Surgery.firstContact (fun y ↦ decide (y ∈ target.readSites targetField))
    (Surgery.eraseCutTrace leftover field)

theorem leftoverContact_eq_of_prefix {inside : Finset Vertex}
    (leftover : CutStub inside) (field : Config) (target : CutStub inside) (targetField : Config)
    (older later : List Surgery.Arrival) (base : Surgery.Arrival)
    (herase : Surgery.eraseCutTrace leftover field =
      (Surgery.eraseFrom Surgery.Arrival.site (base :: older) later).reverse)
    (havoid : ∀ a ∈ later, a.site ∉ (base :: older).map Surgery.Arrival.site)
    (hmiss : ∀ a ∈ older, a.site ∉ target.readSites targetField)
    (hbase : base.site ∈ target.readSites targetField) :
    leftoverContact leftover field target targetField = some base := by
  rw [leftoverContact, herase]
  exact Surgery.firstContact_after_suffix_replacement _ _ _ _ havoid
    (fun a ha ↦ by simpa using hmiss a ha) (by simpa using hbase)

/-- An earlier traversal has one oriented leftover, taken from the window
where that traversal departed. -/
noncomputable def restoreEarlierTraversal {inside : Finset Vertex}
    (modified : Config) (joined leftover : CutStub inside) (old : Pairing) : Option Config := do
  let contact ← leftoverContact leftover modified joined modified
  return Surgery.switch modified contact.site old

theorem restoreEarlierTraversal_eq {inside : Finset Vertex}
    (original : Config) (joined leftover : CutStub inside) (switch : Surgery.Arrival)
    (p : Pairing)
    (h : leftoverContact leftover (Surgery.switch original switch.site p) joined
      (Surgery.switch original switch.site p) = some switch) :
    restoreEarlierTraversal (Surgery.switch original switch.site p) joined leftover
      (original switch.site) = some original := by
  simp [restoreEarlierTraversal, h, Surgery.switch_restore]

/-- In the two-switch case restore the left contact first, then trace from its
window again to find the contact with the original right leftover. -/
noncomputable def restoreFreshTraversal {inside : Finset Vertex}
    (modified : Config) (joined left right : CutStub inside) (oldLeft oldRight : Pairing) :
    Option Config := do
  let first ← leftoverContact left modified joined modified
  let partialField := Surgery.switch modified first.site oldLeft
  let second ← leftoverContact left partialField right modified
  return Surgery.switch partialField second.site oldRight

theorem restoreFreshTraversal_eq {inside : Finset Vertex}
    (original : Config) (joined left right : CutStub inside)
    (first second : Surgery.Arrival) (p q : Pairing)
    (hdistinct : first.site ≠ second.site)
    (hfirst : leftoverContact left (Surgery.switch (Surgery.switch original first.site p)
      second.site q) joined (Surgery.switch (Surgery.switch original first.site p) second.site q) =
      some first)
    (hsecond : leftoverContact left (Surgery.switch original second.site q) right
      (Surgery.switch (Surgery.switch original first.site p) second.site q) = some second) :
    restoreFreshTraversal (Surgery.switch (Surgery.switch original first.site p) second.site q)
      joined left right (original first.site) (original second.site) = some original := by
  have hpartial : Surgery.switch (Surgery.switch (Surgery.switch original first.site p)
      second.site q) first.site (original first.site) = Surgery.switch original second.site q := by
    rw [Surgery.switch_comm _ hdistinct, ← Surgery.switch_eq_of_ne original second.site
      first.site q hdistinct, Surgery.switch_restore]
  simp [restoreFreshTraversal, hfirst, hpartial, hsecond, Surgery.switch_restore]

/-- The original start is fixed. This selects the last lower-depth bond
before the first upper-depth bond, with a depth hit anywhere along a bond. -/
noncomputable def entranceBand {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (depth : Point → ℝ) (low high : ℝ) : Option (List Dart) := by
  classical
  let hit (level : ℝ) (e : Dart) : Bool :=
    decide (∃ t ∈ Set.Icc (0 : ℝ) 1, depth (e.point t) = level)
  let trace := a.trace ω
  exact do
    let top ← trace.findIdx? (hit high)
    let beforeTop := trace.take top
    let fromEnd ← beforeTop.reverse.findIdx? (hit low)
    return trace.drop (top - (fromEnd + 1)) |>.take (fromEnd + 2)

/-- Use the earliest bond of the selected portion that meets the cell.
Disjoint cell ownership resolves ties on their common boundaries. -/
noncomputable def firstBandVisit (band : List Dart) (belongs : Point → Prop) : Option ℕ := by
  classical
  exact band.findIdx? fun e ↦ decide (∃ t ∈ Set.Icc (0 : ℝ) 1, belongs (e.point t))

theorem firstBandVisit_spec {band : List Dart} {belongs : Point → Prop} {i : ℕ}
    (h : firstBandVisit band belongs = some i) :
    ∃ hi : i < band.length,
      (∃ t ∈ Set.Icc (0 : ℝ) 1, belongs (band[i].point t)) ∧
      ∀ j (hj : j < i), ¬∃ t ∈ Set.Icc (0 : ℝ) 1,
        belongs ((band[j]'(hj.trans hi)).point t) := by
  classical
  unfold firstBandVisit at h
  obtain ⟨hi, he⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp h
  refine ⟨hi, ?_, ?_⟩
  · simpa using (List.findIdx_eq (p := fun e ↦
      decide (∃ t ∈ Set.Icc (0 : ℝ) 1, belongs (e.point t))) hi).mp he |>.1
  · intro j hj
    simpa using (List.findIdx_eq (p := fun e ↦
      decide (∃ t ∈ Set.Icc (0 : ℝ) 1, belongs (e.point t))) hi).mp he |>.2 j hj

/-- Once the entrance witness count supplies the one-step recurrence, its
error stays bounded by twice the single-step error throughout the iteration. -/
theorem entrance_iteration (A : ℕ → ℝ) (ratio error : ℝ)
    (hmin : 0 ≤ ratio) (hmax : ratio ≤ 1 / 2) (herr : 0 ≤ error)
    (hstep : ∀ j, A (j + 1) ≤ ratio * A j + error) (j : ℕ) :
    A j ≤ ratio ^ j * A 0 + 2 * error := by
  induction j with
  | zero => simp only [pow_zero, one_mul]; linarith
  | succ j ih =>
    calc
      A (j + 1) ≤ ratio * A j + error := hstep j
      _ ≤ ratio * (ratio ^ j * A 0 + 2 * error) + error :=
        add_le_add (mul_le_mul_of_nonneg_left ih hmin) le_rfl
      _ ≤ ratio ^ (j + 1) * A 0 + 2 * error := by
        have he := mul_le_mul_of_nonneg_right hmax herr
        rw [pow_succ]
        linarith only [he]

end Lorentz.Exposure
