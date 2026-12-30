module

public import Lorentz.UniqueRay.TagRetention
public import Lorentz.SpanPiece

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory
open scoped ENNReal Topology

def flaggedPhysical (ω : FlaggedConfig) : Config := fun x ↦ (ω x).1

theorem measurable_flaggedPhysical : Measurable flaggedPhysical :=
  Measurable.of_eval fun x ↦ measurable_fst.comp (measurable_pi_apply x)

def flaggedFiniteTouch (root : Dart) : Set FlaggedConfig :=
  {ω | Periodic (flaggedPhysical ω) root ∧
    ∃ j : ℕ, (ω (((successor (flaggedPhysical ω))^[j] root).tail)).2 = true}

def finiteOrbitOutside (root : Dart) (r : ℕ) : Set Config :=
  {ω | Periodic ω root ∧ ∃ j : ℕ, ((successor ω)^[j] root).tail ∉ square 0 r}

theorem measurableSet_finiteOrbitOutside (root : Dart) (r : ℕ) :
    MeasurableSet (finiteOrbitOutside root r) := by
  have hEq : finiteOrbitOutside root r = {ω | Periodic ω root} ∩
      ⋃ j : ℕ, (fun ω ↦ ((successor ω)^[j] root).tail) ⁻¹' (↑(square 0 r) : Set Vertex)ᶜ := by
    ext ω
    simp [finiteOrbitOutside]
  rw [hEq]
  exact (measurableSet_periodic root).inter (MeasurableSet.iUnion fun j ↦
    ((measurable_of_countable Dart.tail).comp (measurable_forwardOrbit root j))
      (square 0 r).finite_toSet.measurableSet.compl)

/-- A finite physical orbit is contained in some finite square. Its
probability of leaving a growing square therefore tends to zero. -/
theorem tendsto_measure_finiteOrbitOutside (q : ℝ) (hq : 0 < q ∧ q < 1) (root : Dart) :
    Tendsto (fun r ↦ iidLaw q hq (finiteOrbitOutside root r)) atTop (𝓝 0) := by
  have hmono : Antitone (finiteOrbitOutside root) := by
    intro r t hrt ω hω
    obtain ⟨hp, j, hj⟩ := hω
    refine ⟨hp, j, fun h ↦ hj ?_⟩
    rw [mem_square] at h ⊢
    omega
  have hEmpty : (⋂ r, finiteOrbitOutside root r) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω h
    have hall := Set.mem_iInter.mp h
    have hp := (hall 0).1
    let tails := ((periodic_iff_finite_forwardOrbit ω root).mp hp).image Dart.tail
    let r := tails.toFinset.sup fun x ↦ (Geometry.supRadius 0 x).toNat
    obtain ⟨_, j, hj⟩ := hall r
    apply hj
    rw [← Geometry.supRadius_le_iff_mem_square]
    have htail : ((successor ω)^[j] root).tail ∈ tails.toFinset :=
      tails.mem_toFinset.mpr ⟨_, ⟨j, rfl⟩, rfl⟩
    have hr : (Geometry.supRadius 0 ((successor ω)^[j] root).tail).toNat ≤ r :=
      Finset.le_sup (f := fun x ↦ (Geometry.supRadius 0 x).toNat) htail
    omega
  have h := tendsto_measure_iInter_atTop
    (μ := iidLaw q hq) (fun r ↦ (measurableSet_finiteOrbitOutside root r).nullMeasurableSet)
    hmono ⟨0, measure_ne_top _ _⟩
  simpa [hEmpty, Function.comp_def] using h

theorem flaggedLaw_flag_at_le (q rate : ℝ) (sites : Finset Vertex)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) (x : Vertex) :
    flaggedLaw q rate sites hq hrate hsmall {ω | (ω x).2 = true} ≤ ENNReal.ofReal rate := by
  let μ := flaggedLaw q rate sites hq hrate hsmall
  have hEq : {ω : FlaggedConfig | (ω x).2 = true} =
      ⋃ b : Pairing, Set.pi (↑({x} : Finset Vertex) : Set Vertex) (fun _ ↦ {(b, true)}) := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨(ω x).1, fun y hy ↦ by
        have he : y = x := by simpa using hy
        subst y
        exact Prod.ext rfl h⟩
    · intro h
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
      exact congrArg Prod.snd (hb x (by simp))
  rw [hEq]
  apply (measure_iUnion_le (μ := μ) _).trans
  simp only [tsum_fintype]
  rw [show ENNReal.ofReal rate = ∑ _ : Pairing, ENNReal.ofReal (rate / 3) by
    have hcard : Fintype.card Pairing = 3 := by decide
    rw [Finset.sum_const, Finset.card_univ, hcard, ← ENNReal.ofReal_nsmul]
    congr 1
    simp [nsmul_eq_mul]
    ring]
  apply Finset.sum_le_sum
  intro b _
  have h := flaggedLaw_cylinder q rate sites hq hrate hsmall {x} (fun _ ↦ (b, true))
  rw [h, Finset.prod_singleton, flagMass, ite_eq_left rfl]
  split <;> simp

/-- The probability that the finite physical circuit of a fixed dart
touches a flag can be made arbitrarily small uniformly over all flag
windows. This proof uses a deterministic square cutoff. -/
theorem flaggedLaw_finiteTouch_uniform_small (q : ℝ) (hq : 0 < q ∧ q < 1) (root : Dart)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ rateLimit > 0, ∀ (rate : ℝ) (sites : Finset Vertex) (hrate : 0 ≤ rate)
      (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal),
      rate ≤ rateLimit → flaggedLaw q rate sites hq hrate hsmall (flaggedFiniteTouch root) ≤
        ENNReal.ofReal ε := by
  have hlim := tendsto_measure_finiteOrbitOutside q hq root
  have hev := hlim.eventually_lt_const (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 2))
  obtain ⟨r, hr⟩ := hev.exists
  let S := square 0 r
  let rateLimit := ε / (2 * ((S.card : ℝ) + 1))
  refine ⟨rateLimit, by dsimp [rateLimit]; positivity, ?_⟩
  intro rate sites hrate hsmall hRate
  let μ := flaggedLaw q rate sites hq hrate hsmall
  let tail := flaggedPhysical ⁻¹' finiteOrbitOutside root r
  let near := ⋃ x : ↥S, {ω : FlaggedConfig | (ω x).2 = true}
  have hsub : flaggedFiniteTouch root ⊆ tail ∪ near := by
    rintro ω ⟨hp, j, hj⟩
    let x := ((successor (flaggedPhysical ω))^[j] root).tail
    by_cases hx : x ∈ S
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hj⟩)
    · exact Or.inl ⟨hp, j, hx⟩
  have hμ : μ tail = iidLaw q hq (finiteOrbitOutside root r) := by
    have hmarg : μ.map flaggedPhysical = iidLaw q hq :=
      flaggedLaw_physical_marginal q rate sites hq hrate hsmall
    rw [← hmarg, Measure.map_apply measurable_flaggedPhysical
      (measurableSet_finiteOrbitOutside root r)]
  have hnear : μ near ≤ ENNReal.ofReal (ε / 2) := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _ : ↥S, ENNReal.ofReal rate := Finset.sum_le_sum fun x _ ↦
        flaggedLaw_flag_at_le q rate sites hq hrate hsmall x
      _ = ENNReal.ofReal ((S.card : ℝ) * rate) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, ← ENNReal.ofReal_nsmul]
        congr 1
        simp [nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (ε / 2) := by
        apply ENNReal.ofReal_le_ofReal
        have hRate' := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((S.card : ℝ) + 1))).mp hRate
        nlinarith
  calc
    μ (flaggedFiniteTouch root) ≤ μ tail + μ near := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by rw [hμ]; exact add_le_add hr.le hnear
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end Lorentz.UniqueRay
