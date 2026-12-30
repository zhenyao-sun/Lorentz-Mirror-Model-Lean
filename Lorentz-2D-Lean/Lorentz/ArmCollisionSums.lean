module

public import Lorentz.ArmCollisionSums.Arms
public import Lorentz.ArmCollisionSums.PairBound
public import Lorentz.ArmCollisionSums.Terminal
public import Lorentz.ArmCollisionSums.Thinning
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ArmCollisionSums

open MeasureTheory Lorentz.Exposure
open Classical

variable {ι : Type*} [Fintype ι] {sites : Finset Vertex}

def terminalUsesNominee {inside : Finset Vertex} (core : Finset Vertex) (ω : Config)
    (a : CutStub inside) (nominee : Option Vertex) : Prop :=
  ∃ x ∈ core, nominee = some x ∧ touches x (a.trace ω)

def terminalUses {inside : Finset Vertex} (core : Finset Vertex) (ω : Config)
    (nom : ι → Option Vertex) (a : CutStub inside) (i : ι) : Prop :=
  terminalUsesNominee core ω a (nom i)

def collisionSnapshot (i j : ι) (z : ExposureOutcome ι sites) :
    (sites → Pairing) × (Option Vertex × Option Vertex) :=
  (z.1, (z.2.1 i, z.2.1 j))

omit [Fintype ι] in
private theorem measurable_collisionSnapshot (i j : ι) :
    Measurable (collisionSnapshot (sites := sites) i j) := by
  unfold collisionSnapshot
  exact measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd.fst).prodMk
    ((measurable_pi_apply j).comp measurable_snd.fst))

def collisionSnapshots (sites : Finset Vertex) (exterior : Config)
    (inside core : Finset Vertex) : Set ((sites → Pairing) × (Option Vertex × Option Vertex)) :=
  {z | ∃ a ∈ terminals inside (fill sites exterior z.1),
    terminalUsesNominee core (fill sites exterior z.1) a z.2.1 ∧
      terminalUsesNominee core (fill sites exterior z.1) a z.2.2}

private theorem measurableSet_collisionSnapshots (sites : Finset Vertex) (exterior : Config)
    (inside core : Finset Vertex) : MeasurableSet (collisionSnapshots sites exterior inside core) :=
  (collisionSnapshots sites exterior inside core).to_countable.measurableSet

/-- The unthinned collision event for the two recorded nominations.
On the diagonal this is the event that the nominee hits a terminal path. -/
def collisionEvent (exterior : Config) (inside core : Finset Vertex) (i j : ι) :
    Set (ExposureOutcome ι sites) :=
  collisionSnapshot i j ⁻¹' collisionSnapshots sites exterior inside core

omit [Fintype ι] in
theorem measurableSet_collisionEvent (exterior : Config) (inside core : Finset Vertex)
    (i j : ι) : MeasurableSet (collisionEvent (sites := sites) exterior inside core i j) :=
  (measurableSet_collisionSnapshots sites exterior inside core).preimage
    (measurable_collisionSnapshot i j)

omit [Fintype ι] in
/-- The segment-scale witnesses may overlap. A cover by their measured
events still provides the route input to the collision moment estimate. -/
theorem collisionEvent_probability_le_of_scaleCover
    (μ : Measure (ExposureOutcome ι sites)) [IsFiniteMeasure μ]
    (exterior : Config) (inside core : Finset Vertex) (i j : ι)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (l a : ℕ) (L : ℝ)
    (E : ℕ → Set (ExposureOutcome ι sites))
    (hcover : collisionEvent exterior inside core i j ⊆
      ⋃ k ∈ Finset.Icc (l - 1) (a + 5), E k)
    (hroute : ∀ k ∈ Finset.Icc (l - 1) (a + 5), μ.real (E k) ≤ L / κ q hq k) :
    μ.real (collisionEvent exterior inside core i j) ≤
      L * ∑ k ∈ Finset.Icc (l - 1) (a + 5), (κ q hq k)⁻¹ := by
  calc
    _ ≤ μ.real (⋃ k ∈ Finset.Icc (l - 1) (a + 5), E k) :=
      measureReal_mono hcover (measure_ne_top μ _)
    _ ≤ ∑ k ∈ Finset.Icc (l - 1) (a + 5), μ.real (E k) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => by simpa [div_eq_mul_inv] using hroute k hk

noncomputable def retainedCount {inside : Finset Vertex} (core : Finset Vertex)
    (ω : Config) (nom : ι → Option Vertex) (keep : ι → Bool) (a : CutStub inside) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => keep i = true ∧ terminalUses core ω nom a i).card

/-- The source statistic, with one count per retained nominated site on
each unoriented terminal path. For the tile implementation, nominations
in different tiles are at distinct sites. -/
noncomputable def terminalMoment (exterior : Config) (inside core : Finset Vertex)
    (z : ExposureOutcome ι sites × (ι → Bool)) : ℝ :=
  ∑ a ∈ terminals inside (fill sites exterior z.1.1),
    (retainedCount core (fill sites exterior z.1.1) z.1.2.1 z.2 a : ℝ)^2

omit [Fintype ι] in
private theorem card_terminal_pair_le {inside core : Finset Vertex} (hcore : core ⊆ inside)
    (ω : Config) (nom : ι → Option Vertex) (i j : ι) :
    ((terminals inside ω).filter fun a =>
      terminalUses core ω nom a i ∧ terminalUses core ω nom a j).card ≤ 2 := by
  classical
  let S := (terminals inside ω).filter fun a =>
    terminalUses core ω nom a i ∧ terminalUses core ω nom a j
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    obtain ⟨x, hx, hn, _⟩ := (Finset.mem_filter.mp ha).2.1
    have hsub : S ⊆ (terminals inside ω).filter (fun a => touches x (a.trace ω)) := by
      intro c hc
      have hc' := Finset.mem_filter.mp hc
      obtain ⟨y, _, hy, htouch⟩ := hc'.2.1
      have he := Option.some.inj (hy.symm.trans hn)
      subst y
      exact Finset.mem_filter.mpr ⟨hc'.1, htouch⟩
    exact (Finset.card_le_card hsub).trans (terminals_touching_card_le_two (hcore hx) ω)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hS
    change S.card ≤ 2
    simp [he]

private theorem terminalMoment_le_indicator {inside core : Finset Vertex} (hcore : core ⊆ inside)
    (exterior : Config) (z : ExposureOutcome ι sites × (ι → Bool)) :
    terminalMoment exterior inside core z ≤
      2 * ∑ i : ι, ∑ j : ι,
        (collisionEvent exterior inside core i j ×ˢ keptPair i j).indicator (fun _ => (1 : ℝ)) z := by
  classical
  let ω := fill sites exterior z.1.1
  let nom := z.1.2.1
  let keep := z.2
  let hit (a : CutStub inside) (i : ι) : Prop := keep i = true ∧ terminalUses core ω nom a i
  let S := terminals inside ω
  have hN (a : CutStub inside) :
      (retainedCount core ω nom keep a : ℝ) = ∑ i, if hit a i then 1 else 0 := by
    unfold retainedCount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp [hit]
  have hterm (a : CutStub inside) (i j : ι) :
      (if hit a i then (1 : ℝ) else 0) * (if hit a j then 1 else 0) =
        if hit a i ∧ hit a j then 1 else 0 := by
    by_cases hi : hit a i <;> by_cases hj : hit a j <;> simp [hi, hj]
  have hpair (i j : ι) :
      (∑ a ∈ S, if hit a i ∧ hit a j then (1 : ℝ) else 0) ≤
        2 * (collisionEvent exterior inside core i j ×ˢ keptPair i j).indicator
          (fun _ => (1 : ℝ)) z := by
    have hcard : (∑ a ∈ S, if hit a i ∧ hit a j then (1 : ℝ) else 0) =
        ((S.filter fun a => hit a i ∧ hit a j).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp
    rw [hcard]
    by_cases hE : z ∈ collisionEvent exterior inside core i j ×ˢ keptPair i j
    · rw [Set.indicator_of_mem hE, mul_one]
      have hsub : S.filter (fun a => hit a i ∧ hit a j) ⊆
          S.filter (fun a => terminalUses core ω nom a i ∧ terminalUses core ω nom a j) := by
        intro a ha
        have h := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨h.1, h.2.1.2, h.2.2.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (card_terminal_pair_le hcore ω nom i j)
    · rw [Set.indicator_of_notMem hE, mul_zero]
      have he : S.filter (fun a => hit a i ∧ hit a j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        have h := Finset.mem_filter.mp ha
        exact hE ⟨⟨a, h.1, h.2.1.2, h.2.2.2⟩, h.2.1.1, h.2.2.1⟩
      simp [he]
  calc
    _ = ∑ a ∈ S, ∑ i : ι, ∑ j : ι, if hit a i ∧ hit a j then (1 : ℝ) else 0 := by
      unfold terminalMoment
      change (∑ a ∈ S, (retainedCount core ω nom keep a : ℝ)^2) = _
      simp only [hN, pow_two, Finset.sum_mul, Finset.mul_sum, hterm, and_comm]
    _ = ∑ i : ι, ∑ j : ι, ∑ a ∈ S, if hit a i ∧ hit a j then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ _ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j

theorem terminalMoment_integral_le_pair_sum (μ : Measure (ExposureOutcome ι sites))
    [IsFiniteMeasure μ] (p : Set.Icc (0 : ℝ) 1)
    (exterior : Config) {inside core : Finset Vertex} (hcore : core ⊆ inside) :
    (∫ z, terminalMoment exterior inside core z ∂(μ.prod (thinningLaw ι p))) ≤
      2 * ∑ i : ι, ∑ j : ι, μ.real (collisionEvent exterior inside core i j) *
        thinningPairWeight p i j := by
  classical
  let ν := μ.prod (thinningLaw ι p)
  let E (i j : ι) := collisionEvent (sites := sites) exterior inside core i j ×ˢ keptPair i j
  let f (i j : ι) := (E i j).indicator (fun _ => (1 : ℝ))
  have hE (i j : ι) : MeasurableSet (E i j) :=
    (measurableSet_collisionEvent exterior inside core i j).prod (measurableSet_keptPair i j)
  have hf (i j : ι) : Integrable (f i j) ν := (integrable_const _).indicator (hE i j)
  have hi (i : ι) : Integrable (fun z => ∑ j, f i j z) ν :=
    integrable_finsetSum _ fun j _ => hf i j
  have hs : Integrable (fun z => ∑ i, ∑ j, f i j z) ν :=
    integrable_finsetSum _ fun i _ => hi i
  calc
    _ ≤ ∫ z, 2 * ∑ i, ∑ j, f i j z ∂ν :=
      integral_mono_of_nonneg (ae_of_all _ fun z => by unfold terminalMoment; positivity)
        (hs.const_mul 2) (ae_of_all _ (terminalMoment_le_indicator hcore exterior))
    _ = 2 * ∑ i : ι, ∑ j : ι, ν.real (E i j) := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hf i j)]
      exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hE i j)
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j _ =>
        measureReal_collision_after_thinning μ p _ i j

/-- The actual collision second moment after independent thinning. The
input `hroute` is the two-nomination switch and template-failure estimate
on the physical collision event, before thinning. -/
theorem terminalMoment_integral_le_kappa {tiles : Finset Vertex}
    (μ : Measure (ExposureOutcome tiles sites)) [IsProbabilityMeasure μ]
    (p : Set.Icc (0 : ℝ) 1) (exterior : Config) {inside core : Finset Vertex}
    (hcore : core ⊆ inside) (q : ℝ) (hq : 0 < q ∧ q < 1)
    {b a : ℕ} (hba : b ≤ a) (hgrid : tiles ⊆ square 0 (2 ^ (a - b)))
    {U B L : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hback : BackwardPackingBound q hq B)
    (hthin : (p : ℝ) * ((2 : ℝ) ^ a / 2 ^ b)^2 ≤ U * κ q hq a)
    (hroute : ∀ i j : tiles, ∀ l, b + 30 ≤ l → l ≤ a + 5 →
      2 ^ l ≤ tileSeparation b i j → tileSeparation b i j < 2 ^ (l + 1) →
      μ.real (collisionEvent exterior inside core i j) ≤
        L * ∑ k ∈ Finset.Icc (l - 1) (a + 5), (κ q hq k)⁻¹) :
    (∫ z, terminalMoment exterior inside core z ∂(μ.prod (thinningLaw tiles p))) ≤
      18 * (25 * (2 : ℝ)^58 * U + 1600 * (L * (2892 + 5120 * B)) * U^2) *
        κ q hq a := by
  classical
  let D := L * (2892 + 5120 * B)
  let F (i j : tiles) := μ.real (collisionEvent exterior inside core i j) *
    thinningPairWeight p i j
  have hnear (i j : tiles) : F i j ≤ p := by
    let f := thinningPairWeight p i j
    have hf : 0 ≤ f := by
      dsimp [f, thinningPairWeight]
      split
      · exact p.property.1
      · exact sq_nonneg _
    have hf' : f ≤ (p : ℝ) := by
      dsimp [f, thinningPairWeight]
      split
      · rfl
      · rw [pow_two]
        exact mul_le_of_le_one_right p.property.1 p.property.2
    exact (mul_le_of_le_one_left hf measureReal_le_one).trans hf'
  have hfar (i j : tiles) (l : ℕ) (h₁ : b + 30 ≤ l) (h₂ : l ≤ a + 5)
      (h₃ : 2 ^ l ≤ tileSeparation b i j) (h₄ : tileSeparation b i j < 2 ^ (l + 1)) :
      F i j ≤ (p : ℝ)^2 * D * ((2 : ℝ) ^ a / 2 ^ l) / κ q hq a := by
    have hne : i ≠ j := by
      rintro rfl
      have hself : tileSeparation b i i = 0 := by simp [tileSeparation, latticeSeparation]
      rw [hself] at h₃
      exact (not_le_of_gt (by positivity : 0 < 2 ^ l)) h₃
    dsimp [F, thinningPairWeight]
    rw [ite_eq_right hne]
    calc
      _ ≤ (L * ∑ k ∈ Finset.Icc (l - 1) (a + 5), (κ q hq k)⁻¹) * (p : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (hroute i j l h₁ h₂ h₃ h₄) (sq_nonneg _)
      _ ≤ (L * ((2892 + 5120 * B) * ((2 : ℝ) ^ a / 2 ^ l) / κ q hq a)) * (p : ℝ)^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (collision_reciprocal_sum q hq hB hback h₂) hL) (sq_nonneg _)
      _ = _ := by dsimp [D]; ring
  have hK := zero_lt_one.trans_le (one_le_κ q hq a)
  have hD : 0 ≤ D := mul_nonneg hL (by linarith)
  have hsum := grid_pair_sum_le_on_tiles tiles hba hgrid F p.property.1 hU hK hD hthin
    (fun i j _ => hnear i j) hfar
  calc
    _ ≤ 2 * ∑ i : tiles, ∑ j : tiles, F i j :=
      terminalMoment_integral_le_pair_sum μ p exterior hcore
    _ ≤ 2 * (9 * (25 * (2 : ℝ)^58 * U + 1600 * D * U^2) * κ q hq a) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by dsimp [D]; ring

end Lorentz.ArmCollisionSums
