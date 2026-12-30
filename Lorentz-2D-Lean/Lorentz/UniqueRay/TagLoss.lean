module

public import Lorentz.UniqueRay.LostTag
public import Lorentz.UniqueRay.FlagDisintegration

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped Classical ENNReal

def flaggedLostTag (sites : Finset Vertex) (tag : Dart) (backward : Bool := false) :
    Set FlaggedConfig :=
  {ω | flaggedPhysical ω ∈ LostTag sites (flagsIn sites ω) tag backward}

theorem measurableSet_flaggedLostTag (sites : Finset Vertex) (tag : Dart)
    (backward : Bool := false) :
    MeasurableSet (flaggedLostTag sites tag backward) := by
  have he : flaggedLostTag sites tag backward = ⋃ flags : Finset Vertex,
      {ω | flagsIn sites ω = flags} ∩ flaggedPhysical ⁻¹' LostTag sites flags tag backward := by
    ext ω
    simp [flaggedLostTag]
  rw [he]
  exact MeasurableSet.iUnion fun flags ↦ (measurableSet_flagsIn_eq sites flags).inter
    ((measurableSet_lostTag sites flags tag backward).preimage measurable_flaggedPhysical)

theorem measurableSet_flaggedFiniteTouch (tag : Dart) : MeasurableSet (flaggedFiniteTouch tag) := by
  have he : flaggedFiniteTouch tag = flaggedPhysical ⁻¹' {ω | Periodic ω tag} ∩
      ⋃ n : ℕ, ⋃ x : Vertex,
        ((fun ω ↦ (((successor (flaggedPhysical ω))^[n] tag).tail)) ⁻¹' {x}) ∩
          {ω : FlaggedConfig | (ω x).2 = true} := by
    ext ω
    simp [flaggedFiniteTouch]
  rw [he]
  refine ((measurableSet_periodic _).preimage measurable_flaggedPhysical).inter
    (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun x ↦ ?_)
  exact (((measurable_of_countable Dart.tail).comp
    ((measurable_forwardOrbit tag n).comp measurable_flaggedPhysical))
    (measurableSet_singleton x)).inter
      (measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply x)) measurable_const)

private theorem flagsIn_subset (sites : Finset Vertex) (ω : FlaggedConfig) : flagsIn sites ω ⊆ sites :=
  Finset.filter_subset _ _

private theorem joinFlags_snd_of_inside {sites : Finset Vertex} {out : OutsideFlags sites}
    {p : InsideFlags sites} {x : Vertex} (hx : x ∈ sites) :
    (joinFlags sites (out, p) x).2 = (p ⟨x, hx⟩).2 := by
  simp [joinFlags, hx]

private structure FillRelease (sites : Finset Vertex) (out : OutsideFlags sites)
    (p : InsideFlags sites) (tag : Dart) (backward : Bool) where
  root : Dart
  last : Dart
  directedTag : Dart
  gap : AnchoredGap (flaggedPhysical (joinFlags sites (out, p))) root last directedTag
    (flagsIn sites (joinFlags sites (out, p)))
  boundary : OrderedWindowBoundary (flaggedPhysical (joinFlags sites (out, p))) sites root last backward
  orientation : directedTag = tag ∨ directedTag = tag.reverse

namespace FillRelease

variable {sites : Finset Vertex} {out : OutsideFlags sites} {p : InsideFlags sites} {tag : Dart} {backward : Bool}

private noncomputable def updated (g : FillRelease sites out p tag backward) : InsideFlags sites :=
  fun x ↦ (g.gap.released x, (p x).2)

private theorem physical_updated (g : FillRelease sites out p tag backward) :
    flaggedPhysical (joinFlags sites (out, g.updated)) = g.gap.released := by
  funext x
  by_cases hx : x ∈ sites
  · simp [flaggedPhysical, joinFlags, hx, updated]
  · have hbase : x ≠ g.gap.base := by
      intro h
      exact hx (h.symm ▸ flagsIn_subset sites _ g.gap.base_flagged)
    rw [g.gap.released_eq_of_ne_base x hbase]
    simp [flaggedPhysical, joinFlags, hx]

private theorem flags_updated (g : FillRelease sites out p tag backward) (x : Vertex) :
    (joinFlags sites (out, g.updated) x).2 = (joinFlags sites (out, p) x).2 := by
  by_cases hx : x ∈ sites <;> simp [joinFlags, hx, updated]

private theorem touch_of_bond_orientation {ω : Config} {tag d : Dart} {x : Vertex}
    (hs : d = tag ∨ d = tag.reverse) (hp : Periodic ω d)
    (h : ∃ n : ℕ, ((successor ω)^[n] d).tail = x) :
    Periodic ω tag ∧ ∃ n : ℕ, ((successor ω)^[n] tag).tail = x := by
  rcases hs with rfl | hd
  · exact ⟨hp, h⟩
  · subst d
    have ht := (periodic_reverse ω tag).mp hp
    exact ⟨ht, (exists_forward_visit_reverse_iff ht x).mp h⟩

private theorem updated_mem_finiteTouch (g : FillRelease sites out p tag backward) :
    joinFlags sites (out, g.updated) ∈ flaggedFiniteTouch tag := by
  obtain ⟨hd, n, hn⟩ := g.gap.released_periodic_touch
  let x := ((successor g.gap.released)^[n] g.directedTag).tail
  obtain ⟨hp, j, hj⟩ := touch_of_bond_orientation g.orientation hd (x := x) ⟨n, rfl⟩
  change Periodic (flaggedPhysical (joinFlags sites (out, g.updated))) tag ∧ _
  rw [g.physical_updated]
  refine ⟨hp, j, ?_⟩
  rw [hj, g.flags_updated]
  exact (Finset.mem_filter.mp hn).2

private theorem insideWeight_updated (q rate : ℝ) (g : FillRelease sites out p tag backward) :
    insideFlagWeight q rate sites p = insideFlagWeight q rate sites g.updated := by
  unfold insideFlagWeight
  apply Finset.prod_congr rfl
  intro x _
  by_cases hx : (x : Vertex) = g.gap.base
  · have hFlag := (Finset.mem_filter.mp g.gap.base_flagged).2
    rw [← hx, joinFlags_snd_of_inside x.property] at hFlag
    simp [updated, flagMass, hFlag]
  · have hEq := g.gap.released_eq_of_ne_base x hx
    have hEq' : g.gap.released x = (p x).1 := by
      simpa [flaggedPhysical, joinFlags, x.property] using hEq
    simp [updated, hEq']

private theorem outside_unique_fills (good : GoodFlagExterior sites out) (p : InsideFlags sites) :
    HasUniqueDoubleRay (flaggedPhysical (joinFlags sites (out, p))) := by
  convert good (fun x ↦ (p x).1) using 1
  funext x
  by_cases hx : x ∈ sites <;> simp [flaggedPhysical, joinFlags, fill, hx]

private theorem same_base_of_same_output {a b : InsideFlags sites}
    (ga : FillRelease sites out a tag backward) (gb : FillRelease sites out b tag backward)
    (good : GoodFlagExterior sites out) (h : ga.updated = gb.updated) :
    ga.gap.base = gb.gap.base := by
  let φ := flaggedPhysical (joinFlags sites (out, ga.updated))
  have hua : HasUniqueDoubleRay φ := outside_unique_fills good _
  have ha : ga.gap.released = φ := ga.physical_updated.symm
  have hb : gb.gap.released = φ := gb.physical_updated.symm.trans
    (congrArg (fun p ↦ flaggedPhysical (joinFlags sites (out, p))) h.symm)
  have hba := ga.gap.released_orderedBoundary (flagsIn_subset sites _) ga.boundary
  have hbb := gb.gap.released_orderedBoundary (flagsIn_subset sites _) gb.boundary
  rw [ha] at hba
  rw [hb] at hbb
  obtain ⟨hRoot, hLast⟩ := hba.unique hua hbb
  have hda := ga.gap.decode_fixed_bond ga.orientation
  have hdb := gb.gap.decode_fixed_bond gb.orientation
  have hFlags : flagsIn sites (joinFlags sites (out, a)) = flagsIn sites (joinFlags sites (out, b)) := by
    ext x
    have hflag := congrArg (fun p ↦ (joinFlags sites (out, p) x).2) h
    rw [ga.flags_updated, gb.flags_updated] at hflag
    simp [flagsIn, hflag]
  rw [ha] at hda
  rw [hb] at hdb
  have heq : decodeReleasedBase φ ga.root tag (releasedLengthThrough φ ga.root ga.last)
        (flagsIn sites (joinFlags sites (out, a))) =
      decodeReleasedBase φ gb.root tag (releasedLengthThrough φ gb.root gb.last)
        (flagsIn sites (joinFlags sites (out, b))) := by rw [hRoot, hLast, hFlags]
  exact Option.some.inj (hda.symm.trans (heq.trans hdb))

end FillRelease

private theorem exists_fillRelease {sites : Finset Vertex} {out : OutsideFlags sites}
    {p : InsideFlags sites} {tag : Dart} {backward : Bool}
    (h : joinFlags sites (out, p) ∈ flaggedLostTag sites tag backward) :
    Nonempty (FillRelease sites out p tag backward) := by
  obtain ⟨r, l, d, g, hb, hd⟩ := exists_release_of_lostTag h
  exact ⟨⟨r, l, d, g, hb, hd⟩⟩

private theorem flagSection_lostTag_le (q rate : ℝ) (sites : Finset Vertex)
    (outside : OutsideFlags sites) (tag : Dart) (backward : Bool) (good : GoodFlagExterior sites outside) :
    (∑ p ∈ Finset.univ.filter (fun p ↦ joinFlags sites (outside, p) ∈ flaggedLostTag sites tag backward),
      insideFlagWeight q rate sites p) ≤
    2 * ∑ p ∈ Finset.univ.filter (fun p ↦ joinFlags sites (outside, p) ∈ flaggedFiniteTouch tag),
      insideFlagWeight q rate sites p := by
  let inputs := Finset.univ.filter fun p ↦ joinFlags sites (outside, p) ∈ flaggedLostTag sites tag backward
  let outputs := Finset.univ.filter fun p ↦ joinFlags sites (outside, p) ∈ flaggedFiniteTouch tag
  let g (p : ↥inputs) : FillRelease sites outside p tag backward :=
    Classical.choice (exists_fillRelease (Finset.mem_filter.mp p.property).2)
  let output (p : InsideFlags sites) := if h : p ∈ inputs then (g ⟨p, h⟩).updated else p
  have hu (p : ↥inputs) : output p = (g p).updated := dite_eq_left p.property
  have hmass := Surgery.sum_le_of_bounded_preimages inputs outputs output
    (insideFlagWeight q rate sites) (insideFlagWeight q rate sites) 1 2
  simp only [one_mul, Nat.cast_ofNat, mul_one] at hmass
  apply hmass
  · intro p hp
    rw [show output p = (g ⟨p, hp⟩).updated from hu ⟨p, hp⟩]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (g ⟨p, hp⟩).updated_mem_finiteTouch⟩
  · intro p hp
    rw [show output p = (g ⟨p, hp⟩).updated from hu ⟨p, hp⟩]
    exact ((g ⟨p, hp⟩).insideWeight_updated q rate).le
  · intro target _
    let fiber := inputs.filter fun p ↦ output p = target
    change fiber.card ≤ 2
    by_cases hEmpty : fiber.Nonempty
    · obtain ⟨p₀, hp⟩ := hEmpty
      obtain ⟨hp₀, ht₀⟩ := Finset.mem_filter.mp hp
      let g₀ := g ⟨p₀, hp₀⟩
      let base := g₀.gap.base
      have hBase : base ∈ sites := flagsIn_subset sites _ g₀.gap.base_flagged
      let bx : ↥sites := ⟨base, hBase⟩
      have hProps (p : InsideFlags sites) (hp : p ∈ fiber) :
          (p bx).1 ≠ (target bx).1 ∧ (∀ x : ↥sites, (p x).2 = (target x).2) ∧
          ∀ x : ↥sites, (x : Vertex) ≠ base → p x = target x := by
        obtain ⟨hp', hr⟩ := Finset.mem_filter.mp hp
        let gp := g ⟨p, hp'⟩
        have hpU : gp.updated = target := (hu ⟨p, hp'⟩).symm.trans hr
        have hSame : gp.gap.base = base := gp.same_base_of_same_output g₀ good
          (hpU.trans ((hu ⟨p₀, hp₀⟩).symm.trans ht₀).symm)
        rw [← hpU]
        refine ⟨?_, fun _ ↦ rfl, ?_⟩
        · have hh := gp.gap.released_ne_base.symm
          change flaggedPhysical (joinFlags sites (outside, p)) gp.gap.base ≠
            gp.gap.released gp.gap.base at hh
          rw [hSame] at hh
          simpa [flaggedPhysical, joinFlags, hBase, FillRelease.updated, bx] using hh
        · intro x hx
          apply Prod.ext
          · have hne : (x : Vertex) ≠ gp.gap.base := by rwa [hSame]
            have hh := gp.gap.released_eq_of_ne_base x hne
            simpa [flaggedPhysical, joinFlags, x.property, FillRelease.updated] using hh.symm
          · rfl
      have hcap := Finset.card_le_card_of_injOn (s := fiber)
        (t := Finset.univ.erase ((target bx).1)) (fun p : InsideFlags sites ↦ (p bx).1)
        (fun p hp ↦ Finset.mem_erase.mpr ⟨(hProps p hp).1, Finset.mem_univ _⟩)
        (by
          intro p hp p' hp' hpEq
          funext x
          by_cases hx : (x : Vertex) = base
          · have hx' : x = bx := Subtype.ext hx
            rw [hx']
            exact Prod.ext hpEq (((hProps p hp).2.1 bx).trans ((hProps p' hp').2.1 bx).symm)
          · exact ((hProps p hp).2.2 x hx).trans ((hProps p' hp').2.2 x hx).symm)
      exact hcap.trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty]
      simp

/-- Under exterior-wise uniqueness the exact weighted inverse count
bounds the probability of a lost tagged bond by twice that of its
finite physical circuit touching a flag. -/
theorem LastRayHypotheses.flaggedLaw_lostTag_le {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (rate : ℝ) (sites : Finset Vertex) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) (tag : Dart)
    (backward : Bool := false) :
    flaggedLaw q rate sites hq hrate hsmall (flaggedLostTag sites tag backward) ≤
      2 * flaggedLaw q rate sites hq hrate hsmall (flaggedFiniteTouch tag) := by
  rw [flaggedLaw_integrate_finite_fills q rate sites hq hrate hsmall (measurableSet_flaggedLostTag _ _ backward),
    flaggedLaw_integrate_finite_fills q rate sites hq hrate hsmall (measurableSet_flaggedFiniteTouch _),
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono_ae ((h.ae_goodFlagExterior rate sites hrate hsmall).mono
    (fun outside good ↦ flagSection_lostTag_le q rate sites outside tag backward good))


theorem LastRayHypotheses.flaggedLaw_lostTag_uniform_small {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (tag : Dart) {ε : ℝ} (hε : 0 < ε)
    (backward : Bool := false) :
    ∃ rateLimit > 0, ∀ (rate : ℝ) (sites : Finset Vertex) (hrate : 0 ≤ rate)
      (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal),
      rate ≤ rateLimit → flaggedLaw q rate sites hq hrate hsmall (flaggedLostTag sites tag backward) ≤
        ENNReal.ofReal ε := by
  obtain ⟨rateLimit, hRate, hSmall⟩ :=
    flaggedLaw_finiteTouch_uniform_small q hq tag (show 0 < ε / 2 by positivity)
  refine ⟨rateLimit, hRate, fun rate sites hrate hsmall hrateLimit ↦ ?_⟩
  calc
    _ ≤ 2 * flaggedLaw q rate sites hq hrate hsmall (flaggedFiniteTouch tag) :=
      h.flaggedLaw_lostTag_le rate sites hrate hsmall tag backward
    _ ≤ 2 * ENNReal.ofReal (ε / 2) := by
      gcongr
      exact hSmall rate sites hrate hsmall hrateLimit
    _ = _ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring


/-- A fixed directed mark may use either boundary ordering. The uniform
tag-loss estimate therefore applies on any exploration window bracketing
all visits to the flag sites. -/
theorem LastRayHypotheses.flaggedLaw_window_omission_uniform_small {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (tag : Dart) {ε : ℝ} (hε : 0 < ε) :
    ∃ rateLimit > 0, ∀ (rate : ℝ) (sites : Finset Vertex) (hrate : 0 ≤ rate)
      (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal),
      rate ≤ rateLimit →
      flaggedLaw q rate sites hq hrate hsmall
        {ω | ¬ Periodic (flaggedPhysical ω) tag ∧
          ∃ lo hi : ℤ, lo ≤ 1 ∧ 1 ≤ hi ∧
            (∀ i, (orbit (flaggedPhysical ω) tag i).tail ∈ sites → lo ≤ i ∧ i < hi) ∧
            orbitVisit (flaggedPhysical ω) tag 1 ∉ sparseErase (flagsIn sites ω)
              (windowVisits (flaggedPhysical ω) tag lo hi)} ≤ ENNReal.ofReal ε := by
  obtain ⟨rateLimit, hRate, hSmall⟩ :=
    flaggedLaw_finiteTouch_uniform_small q hq tag (show 0 < ε / 4 by positivity)
  refine ⟨rateLimit, hRate, fun rate sites hrate hw hr ↦ ?_⟩
  let μ := flaggedLaw q rate sites hq hrate hw
  have hsub : {ω | ¬ Periodic (flaggedPhysical ω) tag ∧
      ∃ lo hi : ℤ, lo ≤ 1 ∧ 1 ≤ hi ∧
        (∀ i, (orbit (flaggedPhysical ω) tag i).tail ∈ sites → lo ≤ i ∧ i < hi) ∧
        orbitVisit (flaggedPhysical ω) tag 1 ∉ sparseErase (flagsIn sites ω)
          (windowVisits (flaggedPhysical ω) tag lo hi)} ⊆
      flaggedLostTag sites tag false ∪ flaggedLostTag sites tag true := by
    rintro ω ⟨he, lo, hi, hlo, hhi, hwindow, hlost⟩
    have htag := lostTag_of_window_omission he (flagsIn_subset sites ω)
      (k := 0) hlo hhi hwindow hlost
    have hzero : orbit (flaggedPhysical ω) tag 0 = tag := by simp [orbit]
    rw [hzero] at htag
    exact htag
  calc
    _ ≤ μ (flaggedLostTag sites tag false) + μ (flaggedLostTag sites tag true) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ 2 * μ (flaggedFiniteTouch tag) + 2 * μ (flaggedFiniteTouch tag) :=
      add_le_add (h.flaggedLaw_lostTag_le rate sites hrate hw tag false)
        (h.flaggedLaw_lostTag_le rate sites hrate hw tag true)
    _ ≤ 2 * ENNReal.ofReal (ε / 4) + 2 * ENNReal.ofReal (ε / 4) := by
      have hBound := hSmall rate sites hrate hw hr
      gcongr
    _ = _ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end Lorentz.UniqueRay
