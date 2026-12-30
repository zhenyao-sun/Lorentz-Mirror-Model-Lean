module

public import Lorentz.Adaptive.ProductEntropy
public import Lorentz.FiniteTrace
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The Lorentz finite filling and oriented terminal-trace stopped observations. -/

namespace Lorentz.Adaptive

open Function MeasureTheory
open scoped BigOperators ENNReal
open Classical

/-- Complete a finite filling by straight pairings outside its domain. -/
def extendFilling (sites : Finset Vertex) (x : sites → Pairing) : Config :=
  fun v => if hv : v ∈ sites then x ⟨v, hv⟩ else .straight

@[simp] theorem extendFilling_apply {sites : Finset Vertex} (x : sites → Pairing) (v : sites) :
    extendFilling sites x v = x v := by simp [extendFilling]

/-- The one-site pairing law in real atom masses. -/
noncomputable def pairingFiniteLaw (q : ℝ) (hq : 0 < q ∧ q < 1) : FiniteLaw Pairing where
  mass a := (pairingWeight q a).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_mass := by
    rw [← ENNReal.toReal_sum (fun a _ => (pairingWeight_le_one q hq a).trans_lt
      ENNReal.one_lt_top |>.ne), pairing_sum q hq, ENNReal.toReal_one]

/-- The finite marginal of the iid configuration law, in real atom masses. -/
noncomputable def fillingLaw (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex) :
    FiniteLaw (sites → Pairing) :=
  FiniteLaw.product fun _ => pairingFiniteLaw q hq

/-- The finite atom weight agrees with the actual iid measure on its cylinder. -/
theorem fillingLaw_mass_eq_iid_cylinder (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex)
    (x : sites → Pairing) :
    (fillingLaw q hq sites).mass x =
      (iidLaw q hq (patternCylinder sites (extendFilling sites x))).toReal := by
  rw [iidLaw_patternCylinder, ENNReal.toReal_prod]
  change (∏ v : sites, (pairingWeight q (x v)).toReal) =
    ∏ v ∈ sites, (pairingWeight q (extendFilling sites x v)).toReal
  rw [← Finset.prod_attach sites, Finset.attach_eq_univ]
  simp

/-- The mass of any finite-filling event equals the measure of its preimage under
restriction of the full iid configuration. -/
theorem fillingLaw_eventMass_eq_iid (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex)
    (E : Finset (sites → Pairing)) :
    eventMass (fillingLaw q hq sites).mass E =
      (iidLaw q hq).real ((fun (ω : Config) (v : sites) => ω v) ⁻¹' (E : Set (sites → Pairing))) := by
  let cylinder x := patternCylinder sites (extendFilling sites x)
  let restrictConfig (ω : Config) (v : sites) := ω v
  have hC (x : sites → Pairing) : cylinder x = restrictConfig ⁻¹' {x} := by
    ext ω
    simp only [cylinder, patternCylinder, Set.mem_pi, Set.mem_singleton_iff,
      Set.mem_preimage, Finset.mem_coe]
    constructor
    · intro h
      funext v
      simpa only [restrictConfig, extendFilling_apply] using h v v.property
    · intro h v hv
      simpa only [restrictConfig, extendFilling, dite_eq_left hv] using congrFun h ⟨v, hv⟩
  have hpre : restrictConfig ⁻¹' (E : Set (sites → Pairing)) = ⋃ x ∈ E, cylinder x := by
    ext ω
    simp [hC]
  have hdisj : Set.PairwiseDisjoint (↑E : Set (sites → Pairing)) cylinder := by
    intro x _ y _ hne
    change Disjoint (cylinder x) (cylinder y)
    rw [hC, hC]
    exact (Set.disjoint_singleton.mpr hne).preimage _
  change _ = (iidLaw q hq).real (restrictConfig ⁻¹' (E : Set (sites → Pairing)))
  rw [hpre, measureReal_biUnion_finset hdisj
    (fun x _ => measurableSet_patternCylinder sites (extendFilling sites x))
    (fun _ _ => measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun x _ => fillingLaw_mass_eq_iid_cylinder q hq sites x

/-- Integrating any statistic of a finite filling agrees with its finite marginal mean. -/
theorem fillingLaw_mean_eq_iid (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex)
    (f : (sites → Pairing) → ℝ) :
    (fillingLaw q hq sites).mean f =
      ∫ ω, f (fun v => ω v) ∂iidLaw q hq := by
  let restrictConfig (ω : Config) (v : sites) := ω v
  have hm : Measurable restrictConfig := .of_eval fun v => measurable_pi_apply v.val
  have hf : Measurable f := measurable_of_finite f
  let μ := iidLaw q hq
  let ν := μ.map restrictConfig
  change _ = ∫ ω, f (restrictConfig ω) ∂μ
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change _ = ∫ x, f x ∂ν
  rw [integral_fintype (Integrable.of_finite (μ := ν))]
  exact Finset.sum_congr rfl fun x _ => by
    rw [smul_eq_mul, show ν.real {x} = μ.real (restrictConfig ⁻¹' {x}) by
      simp [ν, measureReal_def, Measure.map_apply hm (measurableSet_singleton x)]]
    have he := fillingLaw_eventMass_eq_iid q hq sites {x}
    rw [Finset.coe_singleton] at he
    change eventMass (fillingLaw q hq sites).mass {x} =
      μ.real (restrictConfig ⁻¹' ({x} : Set (sites → Pairing))) at he
    simp only [eventMass, Finset.sum_singleton] at he
    rw [he]

/-- The oriented terminal exploration observes exactly the interior pairings it reads. -/
noncomputable def traceQuery {sites inside : Finset Vertex} (hinside : inside ⊆ sites)
    (a : CutStub inside) : StoppedSet (fun _ : sites => Pairing) where
  sites x := Finset.univ.filter fun v => v.val ∈ a.readSites (extendFilling sites x)
  stable {x y} h := by
    have hω : ∀ v ∈ a.readSites (extendFilling sites x),
        extendFilling sites x v = extendFilling sites y v := by
      intro v hv
      have hm := hinside (a.readSites_subset _ hv)
      simpa only [extendFilling, dite_eq_left hm] using
        h ⟨v, hm⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    rw [← a.readSites_eq_of_agree_on_reads hω]

@[simp] theorem mem_traceQuery_sites {sites inside : Finset Vertex} (hinside : inside ⊆ sites)
    (a : CutStub inside) (x : sites → Pairing) (v : sites) :
    v ∈ (traceQuery hinside a).sites x ↔ v.val ∈ a.readSites (extendFilling sites x) := by
  simp [traceQuery]

theorem traceQuery_determines {sites inside : Finset Vertex} (hinside : inside ⊆ sites)
    (a : CutStub inside) :
    (traceQuery hinside a).Determines (fun x => a.trace (extendFilling sites x)) := by
  intro x y hxy
  apply a.trace_eq_of_agree_on_reads
  intro v hv
  have hm := hinside (a.readSites_subset _ hv)
  simpa only [extendFilling, dite_eq_left hm] using
    hxy ⟨v, hm⟩ ((mem_traceQuery_sites hinside a x ⟨v, hm⟩).mpr hv)

private theorem cutStub_eq_of_same_incoming_dart {inside : Finset Vertex}
    (a b : CutStub inside) (ω : Config) {i j : ℕ}
    (hi : i < a.exitIndex ω) (hj : j < b.exitIndex ω)
    (he : (successor ω)^[i] a.dart = (successor ω)^[j] b.dart) : a = b := by
  wlog hij : i ≤ j generalizing a b i j
  · exact (this b a hj hi he.symm (by omega)).symm
  have he' : a.dart = (successor ω)^[j - i] b.dart := by
    apply ((successor ω).injective.iterate i)
    rw [← iterate_add_apply, Nat.add_sub_of_le hij]
    exact he
  have heq : j = i := by
    by_contra hne
    have hp : j - i = (j - i - 1) + 1 := by omega
    have hins := b.head_before_exitIndex ω (n := j - i - 1) (by omega)
    rw [hp, iterate_succ_apply'] at he'
    rw [← successor_tail, ← he'] at hins
    exact a.tail_outside hins
  subst j
  rw [Nat.sub_self, iterate_zero, id_eq] at he'
  cases a
  cases b
  cases he'
  rfl

private theorem dart_eq_of_head_direction {a b : Dart}
    (hhead : a.head = b.head) (hdir : a.direction = b.direction) : a = b := by
  have h : a.reverse = b.reverse := by
    exact Dart.ext hhead (congrArg Direction.opposite hdir)
  simpa using congrArg Dart.reverse h

/-- Distinct inward starts which read a vertex are assigned distinct incoming ports. -/
theorem traceQuery_multiplicity_le_four {sites inside : Finset Vertex}
    (hinside : inside ⊆ sites) {σ : Type*} [Fintype σ]
    (a : σ → CutStub inside) (ha : Injective a) (x : sites → Pairing) (v : sites) :
    multiplicity (fun s => traceQuery hinside (a s)) x v ≤ 4 := by
  let ω := extendFilling sites x
  let Q := (Finset.univ : Finset σ).filter fun s => v ∈ (traceQuery hinside (a s)).sites x
  have hvisit (s : σ) (hs : s ∈ Q) :
      ∃ i < (a s).exitIndex ω, ((successor ω)^[i] (a s).dart).head = v.val := by
    have hread := (mem_traceQuery_sites hinside (a s) x v).mp (Finset.mem_filter.mp hs).2
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hread
    exact ⟨i, Finset.mem_range.mp hi, he⟩
  let port (s : σ) : Direction := if hs : s ∈ Q then
    ((successor ω)^[Classical.choose (hvisit s hs)] (a s).dart).direction else .east
  have hinj : (Q : Set σ).InjOn port := by
    intro s hs t ht hst
    change s ∈ Q at hs
    change t ∈ Q at ht
    have hs' := Classical.choose_spec (hvisit s hs)
    have ht' := Classical.choose_spec (hvisit t ht)
    have hdir :
        ((successor ω)^[Classical.choose (hvisit s hs)] (a s).dart).direction =
        ((successor ω)^[Classical.choose (hvisit t ht)] (a t).dart).direction := by
      simpa only [port, dite_eq_left hs, dite_eq_left ht] using hst
    exact ha (cutStub_eq_of_same_incoming_dart (a s) (a t) ω hs'.1 ht'.1
      (dart_eq_of_head_direction (hs'.2.trans ht'.2.symm) hdir))
  have hcard : Q.card ≤ (Finset.univ : Finset Direction).card :=
    Finset.card_le_card_of_injOn port (fun _ _ => Finset.mem_univ _) hinj
  have hfour : (Finset.univ : Finset Direction).card = 4 := by decide
  exact hcard.trans_eq hfour

private theorem CutStub.readSites_transport {I J : Finset Vertex} (h : I = J)
    (a : CutStub I) (ω : Config) :
    (⟨a.dart, h ▸ a.head_inside, h ▸ a.tail_outside⟩ : CutStub J).readSites ω =
      a.readSites ω := by
  subst J
  cases a
  rfl

/-- Disjoint windows retain the same four-read bound, even when all their traces are
treated as one family on an ambient finite filling. -/
theorem disjointTraceQuery_multiplicity_le_four {sites : Finset Vertex}
    {W J : Type*} [Fintype J] (window : J → W) (inside : W → Finset Vertex)
    (hinside : ∀ w, inside w ⊆ sites)
    (hdisj : Pairwise fun u v => Disjoint (inside u) (inside v))
    (a : ∀ j, CutStub (inside (window j)))
    (ha : ∀ j k, (a j).dart = (a k).dart → j = k)
    (x : sites → Pairing) (v : sites) :
    multiplicity (fun j => traceQuery (hinside (window j)) (a j)) x v ≤ 4 := by
  let Q := (Finset.univ : Finset J).filter
    fun j => v ∈ (traceQuery (hinside (window j)) (a j)).sites x
  change Q.card ≤ 4
  rcases Q.eq_empty_or_nonempty with hQ | ⟨j₀, hj₀⟩
  · simp [hQ]
  have hv (j : J) (hj : j ∈ Q) : v.val ∈ inside (window j) :=
    (a j).readSites_subset _ ((mem_traceQuery_sites _ _ _ _).mp (Finset.mem_filter.mp hj).2)
  have hw (j : Q) : window j.val = window j₀ := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (hv j j.property) (hv j₀ hj₀)
  let b (j : Q) : CutStub (inside (window j₀)) :=
    ⟨(a j.val).dart, hw j ▸ (a j.val).head_inside, hw j ▸ (a j.val).tail_outside⟩
  have hb : Injective b := fun _ _ he =>
    Subtype.ext (ha _ _ (congrArg CutStub.dart he))
  have h := traceQuery_multiplicity_le_four (hinside (window j₀)) b hb x v
  have hread (j : Q) : v ∈ (traceQuery (hinside (window j₀)) (b j)).sites x := by
    have hOld := (Finset.mem_filter.mp j.property).2
    rw [mem_traceQuery_sites] at hOld ⊢
    simpa only [b, CutStub.readSites_transport (congrArg inside (hw j))] using hOld
  have heq :
      (Finset.univ.filter (fun j : Q => v ∈ (traceQuery (hinside (window j₀)) (b j)).sites x)) =
        Finset.univ := Finset.filter_true_of_mem (fun j _ => hread j)
  simpa only [multiplicity, heq, Finset.card_univ, Fintype.card_coe] using h

/-- The terminal-trace statistic is unaffected by the exterior of the finite filling. -/
theorem trace_eq_extendFilling_restrict {sites inside : Finset Vertex}
    (hinside : inside ⊆ sites) (a : CutStub inside) (ω : Config) :
    a.trace (extendFilling sites (fun v => ω v)) = a.trace ω := by
  apply a.trace_eq_of_agree
  intro v hv
  simp [extendFilling, hinside hv]

section DisjointWindows

variable {sites : Finset Vertex} {W J : Type*} [Fintype J]
    (window : J → W) (inside : W → Finset Vertex)
    (hinside : ∀ w, inside w ⊆ sites)
    (a : ∀ j, CutStub (inside (window j)))

/-- Sum a terminal-trace statistic over oriented inward starts, including starts
at the two ends if both are listed. -/
noncomputable def terminalScore (stat : J → List Dart → ℝ) (ω : Config) : ℝ :=
  ∑ j, stat j ((a j).trace ω)

include hinside

theorem terminalScore_extendFilling_restrict (stat : J → List Dart → ℝ) (ω : Config) :
    terminalScore window inside a stat (extendFilling sites (fun v => ω v)) =
      terminalScore window inside a stat ω := by
  unfold terminalScore
  exact Finset.sum_congr rfl fun j _ => by
    rw [trace_eq_extendFilling_restrict (hinside (window j))]

/-- The four-incidence exponential moment bound for actual iid terminal traces
in disjoint windows. The statistic of each trace lies in the unit interval. -/
theorem disjointTerminal_log_moment (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hdisj : Pairwise fun u v => Disjoint (inside u) (inside v))
    (ha : ∀ j k, (a j).dart = (a k).dart → j = k)
    (stat : J → List Dart → ℝ) (h₀ : ∀ j l, 0 ≤ stat j l) (h₁ : ∀ j l, stat j l ≤ 1)
    (t : ℝ) :
    let X := terminalScore window inside a stat
    Real.log (∫ ω, Real.exp (t * X ω) ∂iidLaw q hq) ≤
      (Real.exp (96 * t) - 1) * (∫ ω, X ω ∂iidLaw q hq) / 96 := by
  let u (_ : sites) := pairingFiniteLaw q hq
  let S (j : J) := traceQuery (hinside (window j)) (a j)
  let F (j : J) (x : sites → Pairing) := stat j ((a j).trace (extendFilling sites x))
  have hF (j : J) : (S j).Determines (F j) :=
    fun _ _ h => congrArg (stat j) (traceQuery_determines (hinside (window j)) (a j) h)
  have h := log_moment_sum_le_product u S 4 (by decide)
    (fun x _ v => disjointTraceQuery_multiplicity_le_four window inside hinside hdisj a ha x v)
    F hF (fun j _ => h₀ j _) (fun j _ => h₁ j _) t
  change Real.log ((fillingLaw q hq sites).mean (fun x => Real.exp
    (t * terminalScore window inside a stat (extendFilling sites x)))) ≤
      (Real.exp ((6 * ((4 : ℕ) : ℝ) ^ 2) * t) - 1) *
      (fillingLaw q hq sites).mean (fun x => terminalScore window inside a stat
        (extendFilling sites x)) / (6 * ((4 : ℕ) : ℝ) ^ 2) at h
  simpa only [fillingLaw_mean_eq_iid, terminalScore_extendFilling_restrict window inside hinside a,
    show (6 : ℝ) * ((4 : ℕ) : ℝ) ^ 2 = 96 by norm_num] using h

/-- The corresponding iid event bound. Positive and negative exponents yield upper
and lower tails of the terminal trace count. -/
theorem disjointTerminal_tail (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hdisj : Pairwise fun u v => Disjoint (inside u) (inside v))
    (ha : ∀ j k, (a j).dart = (a k).dart → j = k)
    (stat : J → List Dart → ℝ) (h₀ : ∀ j l, 0 ≤ stat j l) (h₁ : ∀ j l, stat j l ≤ 1)
    (t level : ℝ) :
    let X := terminalScore window inside a stat
    (iidLaw q hq).real {ω | level ≤ t * X ω} ≤
      Real.exp ((Real.exp (96 * t) - 1) * (∫ ω, X ω ∂iidLaw q hq) / 96 - level) := by
  let u (_ : sites) := pairingFiniteLaw q hq
  let S (j : J) := traceQuery (hinside (window j)) (a j)
  let F (j : J) (x : sites → Pairing) := stat j ((a j).trace (extendFilling sites x))
  have hF (j : J) : (S j).Determines (F j) :=
    fun _ _ h => congrArg (stat j) (traceQuery_determines (hinside (window j)) (a j) h)
  have h := tail_sum_le_product u S 4 (by decide)
    (fun x _ v => disjointTraceQuery_multiplicity_le_four window inside hinside hdisj a ha x v)
    F hF (fun j _ => h₀ j _) (fun j _ => h₁ j _) t level
  let Δ (x : sites → Pairing) := terminalScore window inside a stat (extendFilling sites x)
  let event : Finset (sites → Pairing) := Finset.univ.filter fun x => level ≤ t * Δ x
  change eventMass (fillingLaw q hq sites).mass event ≤
    Real.exp ((Real.exp ((6 * ((4 : ℕ) : ℝ) ^ 2) * t) - 1) *
      (fillingLaw q hq sites).mean Δ / (6 * ((4 : ℕ) : ℝ) ^ 2) - level) at h
  have hevent : (fun (ω : Config) (v : sites) => ω v) ⁻¹' (event : Set _) =
      {ω | level ≤ t * terminalScore window inside a stat ω} := by
    ext ω
    simp [event, Δ, terminalScore_extendFilling_restrict window inside hinside a]
  rw [fillingLaw_eventMass_eq_iid, hevent, fillingLaw_mean_eq_iid] at h
  simpa only [Δ, terminalScore_extendFilling_restrict window inside hinside a,
    show (6 : ℝ) * ((4 : ℕ) : ℝ) ^ 2 = 96 by norm_num] using h

omit hinside in
/-- The number of terminal traces whose indexed path satisfies a given test. -/
noncomputable def terminalCount (test : J → List Dart → Prop) (ω : Config) : ℕ :=
  (Finset.univ.filter fun j => test j ((a j).trace ω)).card

omit hinside in
private theorem terminalScore_indicator (test : J → List Dart → Prop) (ω : Config) :
    terminalScore window inside a (fun j l => if test j l then 1 else 0) ω =
      (terminalCount window inside a test ω : ℝ) := by
  simp only [terminalScore, terminalCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : test j ((a j).trace ω) <;> simp [h]

/-- The iid concentration estimate for a count of selected oriented terminal traces
over disjoint windows, with the four-incidence constant 96. -/
theorem disjointTerminal_count_tail (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hdisj : Pairwise fun u v => Disjoint (inside u) (inside v))
    (ha : ∀ j k, (a j).dart = (a k).dart → j = k)
    (test : J → List Dart → Prop) (t level : ℝ) :
    let N := terminalCount window inside a test
    (iidLaw q hq).real {ω | level ≤ t * (N ω : ℝ)} ≤
      Real.exp ((Real.exp (96 * t) - 1) * (∫ ω, (N ω : ℝ) ∂iidLaw q hq) / 96 - level) := by
  simpa only [terminalScore_indicator] using
    disjointTerminal_tail window inside hinside a q hq hdisj ha
      (fun j l => if test j l then 1 else 0)
      (fun j l => by split <;> norm_num) (fun j l => by split <;> norm_num) t level

end DisjointWindows

end Lorentz.Adaptive
