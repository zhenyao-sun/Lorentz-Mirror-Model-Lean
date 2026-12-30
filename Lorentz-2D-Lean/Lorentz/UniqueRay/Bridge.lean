module

public import Lorentz.UniqueRay.Confinement

@[expose] public section

namespace Lorentz.UniqueRay

open ProbabilityTheory MeasureTheory
open scoped ENNReal

inductive Bridge where
  | straight
  | lateral

def Bridge.duration : Bridge → ℕ
  | .straight => 1
  | .lateral => 2

def Bridge.sites (bridge : Bridge) (x : Vertex) (d : Direction) : Finset Vertex :=
  match bridge with
  | .straight => {x}
  | .lateral => {x, x + d.quarterTurn.step}

def Bridge.pattern (bridge : Bridge) (x : Vertex) (d : Direction) : Config :=
  match bridge with
  | .straight => fun _ ↦ .straight
  | .lateral => fun y ↦
    if y = x then Surgery.pairingFor d.opposite d.quarterTurn
    else Surgery.pairingFor d.quarterTurn.opposite d

/-- The outward dart entering the fresh half-plane. Both choices use the
same direction, and the lateral entrance is translated by one unit. -/
def Bridge.entrance (bridge : Bridge) (x : Vertex) (d : Direction) : Dart :=
  match bridge with
  | .straight => ⟨x, d⟩
  | .lateral => ⟨x + d.quarterTurn.step, d⟩

private theorem lateral_site_ne (x : Vertex) (d : Direction) :
    x + d.quarterTurn.step ≠ x := by
  rcases x with ⟨a, b⟩
  cases d <;> simp [Direction.step, Direction.quarterTurn]

theorem Bridge.entrance_eq_iterate (bridge : Bridge) {ω : Config} (e : Dart)
    (h : ω ∈ patternCylinder (bridge.sites e.head e.direction)
      (bridge.pattern e.head e.direction)) :
    (successor ω)^[bridge.duration] e = bridge.entrance e.head e.direction := by
  cases bridge with
  | straight =>
    have hpair : ω e.head = Pairing.straight := h e.head (by simp [sites])
    change successor ω e = ⟨e.head, e.direction⟩
    apply Dart.ext
    · rfl
    · change (ω e.head).mate e.direction.opposite = e.direction
      simp [hpair, Pairing.mate]
  | lateral =>
    let x := e.head
    let d := e.direction
    let w := d.quarterTurn
    have h₁ : ω x = Surgery.pairingFor d.opposite w := by
      have hh : ω x = Bridge.lateral.pattern x d x := h x (by simp [sites, x])
      simpa [pattern, w] using hh
    have h₂ : ω (x + w.step) = Surgery.pairingFor w.opposite d := by
      have hh : ω (x + w.step) = Bridge.lateral.pattern x d (x + w.step) :=
        h (x + w.step) (by simp [sites, x, d, w])
      change ω (x + w.step) =
        (if x + w.step = x then Surgery.pairingFor d.opposite w
          else Surgery.pairingFor w.opposite d) at hh
      rw [ite_eq_right (lateral_site_ne x d)] at hh
      exact hh
    have hports₁ (u : Direction) : u.opposite ≠ u.quarterTurn := by cases u <;> decide
    have hports₂ (u : Direction) : u.quarterTurn.opposite ≠ u := by cases u <;> decide
    have hstep : successor ω e = ⟨x, w⟩ := by
      apply Dart.ext
      · rfl
      · change (ω x).mate d.opposite = w
        rw [h₁, Surgery.pairingFor_mate (hports₁ d)]
    rw [duration, Function.iterate_succ_apply', Function.iterate_one, hstep]
    apply Dart.ext
    · rfl
    · change (ω (x + w.step)).mate w.opposite = d
      rw [h₂, Surgery.pairingFor_mate (hports₂ d)]

theorem Bridge.iidLaw_pattern (bridge : Bridge) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (x : Vertex) (d : Direction) :
    iidLaw q hq (patternCylinder (bridge.sites x d) (bridge.pattern x d)) =
      match bridge with
      | .straight => ENNReal.ofReal (1 - q)
      | .lateral => (ENNReal.ofReal (q / 2)) ^ 2 := by
  rw [iidLaw_patternCylinder]
  cases bridge with
  | straight => simp [sites, pattern, pairingWeight]
  | lateral =>
    have hne := lateral_site_ne x d
    simp only [sites, pattern, ite_eq_right hne, Finset.prod_insert,
      Finset.mem_singleton, Ne.symm hne, not_false_eq_true, Finset.prod_singleton]
    cases d <;> simp [Surgery.pairingFor, Pairing.mate, Direction.opposite,
      Direction.quarterTurn, pairingWeight, pow_two]

def forwardHeight (d : Direction) (x : Vertex) : ℤ :=
  match d with
  | .east => x.1
  | .north => x.2
  | .west => -x.1
  | .south => -x.2

theorem forwardHeight_add_step (d : Direction) (x : Vertex) :
    forwardHeight d (x + d.step) = forwardHeight d x + 1 := by
  cases d <;> simp [forwardHeight, Direction.step] <;> omega

theorem forwardHeight_add_quarter (d : Direction) (x : Vertex) :
    forwardHeight d (x + d.quarterTurn.step) = forwardHeight d x := by
  cases d <;> simp [forwardHeight, Direction.quarterTurn, Direction.step]

def freshHalfPlane (x : Vertex) (d : Direction) : Set Vertex :=
  {y | forwardHeight d x < forwardHeight d y}

theorem Bridge.sites_disjoint_fresh (bridge : Bridge) (x : Vertex) (d : Direction) :
    Disjoint (↑(bridge.sites x d) : Set Vertex) (freshHalfPlane x d) := by
  apply Set.disjoint_left.mpr
  intro y hy hy'
  change forwardHeight d x < forwardHeight d y at hy'
  cases bridge with
  | straight =>
    have heq : y = x := Finset.mem_singleton.mp hy
    subst y
    exact lt_irrefl _ hy'
  | lateral =>
    rcases Finset.mem_insert.mp hy with hy | hy
    · subst y
      exact lt_irrefl _ hy'
    · have heq : y = x + d.quarterTurn.step := Finset.mem_singleton.mp hy
      subst y
      exact lt_irrefl _ (forwardHeight_add_quarter d x ▸ hy')

theorem Bridge.entrance_head_fresh (bridge : Bridge) (x : Vertex) (d : Direction) :
    (bridge.entrance x d).head ∈ freshHalfPlane x d := by
  cases bridge
  · change forwardHeight d x < forwardHeight d (x + d.step)
    rw [forwardHeight_add_step]
    omega
  · change forwardHeight d x < forwardHeight d ((x + d.quarterTurn.step) + d.step)
    rw [forwardHeight_add_step, forwardHeight_add_quarter]
    omega

theorem freshHalfPlane_add_quarter_iff (x y : Vertex) (d : Direction) :
    y + d.quarterTurn.step ∈ freshHalfPlane x d ↔ y ∈ freshHalfPlane x d := by
  simp [freshHalfPlane, forwardHeight_add_quarter]

theorem Bridge.indep_fresh (bridge : Bridge) (x : Vertex) (d : Direction)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (fun ω : Config ↦ (↑(bridge.sites x d) : Set Vertex).domRestrict ω) ⟂ᵢ[iidLaw q hq]
      (fun ω : Config ↦ (freshHalfPlane x d).domRestrict ω) :=
  (iidLaw_independent q hq).indepFun_set _ _ (bridge.sites_disjoint_fresh x d)
    (fun a ↦ measurable_pi_apply a)

def FirstArrival (ω : Config) (root : Dart) (inside : Finset Vertex) (n : ℕ) : Prop :=
  ((successor ω)^[n] root).head ∉ inside ∧
    ∀ k < n, ((successor ω)^[k] root).head ∈ inside

/-- The record stops at the dart arriving at the first outside vertex. It
has not read the pairing at that vertex. -/
def arrivalReadSites (ω : Config) (root : Dart) (n : ℕ) : Finset Vertex :=
  (Finset.range n).image fun k ↦ ((successor ω)^[k] root).head

theorem FirstArrival.readSites_subset {ω : Config} {root : Dart} {inside : Finset Vertex}
    {n : ℕ} (h : FirstArrival ω root inside n) : arrivalReadSites ω root n ⊆ inside := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  exact h.2 k (Finset.mem_range.mp hk)

theorem arrival_prefix_replay {ω ω' : Config} (root : Dart) (n : ℕ)
    (ha : ∀ x ∈ arrivalReadSites ω root n, ω x = ω' x) (k : ℕ) (hk : k ≤ n) :
    (successor ω)^[k] root = (successor ω')^[k] root := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih (by omega)]
    let e := (successor ω)^[k] root
    have he : e.head ∈ arrivalReadSites ω root n :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    change (⟨e.head, (ω e.head).mate e.direction.opposite⟩ : Dart) =
      ⟨e.head, (ω' e.head).mate e.direction.opposite⟩
    rw [ha _ he]

theorem FirstArrival.replay {ω ω' : Config} {root : Dart} {inside : Finset Vertex}
    {n : ℕ} (h : FirstArrival ω root inside n)
    (ha : ∀ x ∈ arrivalReadSites ω root n, ω x = ω' x) :
    FirstArrival ω' root inside n ∧
      (successor ω')^[n] root = (successor ω)^[n] root ∧
      arrivalReadSites ω' root n = arrivalReadSites ω root n := by
  have hr (k : ℕ) (hk : k ≤ n) := (arrival_prefix_replay root n ha k hk).symm
  refine ⟨⟨?_, ?_⟩, hr n le_rfl, ?_⟩
  · rw [hr n le_rfl]
    exact h.1
  · intro k hk
    rw [hr k hk.le]
    exact h.2 k hk
  · apply Finset.image_congr
    intro k hk
    exact congrArg Dart.head (hr k (Finset.mem_range.mp hk).le)

theorem FirstArrival.replay_from_cylinder {ω ω' : Config} {root : Dart}
    {inside extra : Finset Vertex} {n : ℕ} (h : FirstArrival ω root inside n)
    (hc : ω' ∈ patternCylinder (arrivalReadSites ω root n ∪ extra) ω) :
    FirstArrival ω' root inside n ∧ (successor ω')^[n] root = (successor ω)^[n] root := by
  have h := h.replay fun x hx ↦ (hc x (Finset.mem_union_left extra hx)).symm
  exact ⟨h.1, h.2.1⟩

theorem patternCylinder_inter_disjoint {S T : Finset Vertex} (hdis : Disjoint S T)
    (a b : Config) :
    patternCylinder S a ∩ patternCylinder T b =
      patternCylinder (S ∪ T) (fun x ↦ if x ∈ S then a x else b x) := by
  ext ω
  have hn {x : Vertex} (hx : x ∈ T) : x ∉ S :=
    fun hs ↦ Finset.disjoint_left.mp hdis hs hx
  constructor
  · rintro ⟨hS, hT⟩ x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · simpa only [ite_eq_left hx] using hS x hx
    · simpa only [ite_eq_right (hn hx)] using hT x hx
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hh := h x (Finset.mem_union_left T hx)
      change ω x = (if x ∈ S then a x else b x) at hh
      have hxs : x ∈ S := hx
      rw [ite_eq_left hxs] at hh
      exact hh
    · have hh := h x (Finset.mem_union_right S hx)
      change ω x = (if x ∈ S then a x else b x) at hh
      rw [ite_eq_right (hn hx)] at hh
      exact hh

theorem iidLaw_disjoint_patternCylinder_mul (q : ℝ) (hq : 0 < q ∧ q < 1)
    {S T : Finset Vertex} (hdis : Disjoint S T) (a b : Config) :
    iidLaw q hq (patternCylinder S a ∩ patternCylinder T b) =
      iidLaw q hq (patternCylinder S a) * iidLaw q hq (patternCylinder T b) := by
  rw [patternCylinder_inter_disjoint hdis, iidLaw_patternCylinder, iidLaw_patternCylinder,
    iidLaw_patternCylinder, Finset.prod_union hdis]
  congr 1
  · apply Finset.prod_congr rfl
    intro x hx
    rw [ite_eq_left hx]
  · apply Finset.prod_congr rfl
    intro x hx
    exact congrArg (pairingWeight q) (ite_eq_right (t := a x) (e := b x)
      (fun hs ↦ Finset.disjoint_left.mp hdis hs hx))

theorem iidLaw_patternCylinder_mul_exterior (q : ℝ) (hq : 0 < q ∧ q < 1)
    (S : Finset Vertex) (a : Config) (fresh : Set Vertex)
    (hdis : Disjoint (↑S : Set Vertex) fresh)
    (A : Set (↥fresh → Pairing)) (hA : MeasurableSet A) :
    iidLaw q hq (patternCylinder S a ∩ (fun ω : Config ↦ fresh.domRestrict ω) ⁻¹' A) =
      iidLaw q hq (patternCylinder S a) *
        iidLaw q hq ((fun ω : Config ↦ fresh.domRestrict ω) ⁻¹' A) := by
  let liftSite (x : ↥S) : ↥freshᶜ := ⟨x, fun h ↦ Set.disjoint_left.mp hdis x.property h⟩
  let U : Set (↥freshᶜ → Pairing) := ⋂ x : ↥S, (fun f ↦ f (liftSite x)) ⁻¹' {a x}
  have hU : MeasurableSet U := MeasurableSet.iInter fun x ↦
    (measurableSet_singleton _).preimage (measurable_pi_apply _)
  have heq : (fun ω : Config ↦ freshᶜ.domRestrict ω) ⁻¹' U = patternCylinder S a := by
    ext ω
    simp only [U, Set.mem_preimage, Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · exact fun h x hx ↦ h ⟨x, hx⟩
    · exact fun h x ↦ h x x.property
  rw [← heq]
  exact ((iidLaw_indep_inside_outside q hq fresh).symm).measure_inter_preimage_eq_mul _ _ hU hA

theorem Bridge.iidLaw_record_pattern_fresh (bridge : Bridge)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (x : Vertex) (d : Direction)
    (record : Finset Vertex) (a : Config)
    (hrecord : Disjoint record (bridge.sites x d))
    (hfar : Disjoint (↑record : Set Vertex) (freshHalfPlane x d))
    (A : Set (↥(freshHalfPlane x d) → Pairing)) (hA : MeasurableSet A) :
    iidLaw q hq ((patternCylinder record a ∩ patternCylinder (bridge.sites x d) (bridge.pattern x d)) ∩
      (fun ω : Config ↦ (freshHalfPlane x d).domRestrict ω) ⁻¹' A) =
      (iidLaw q hq (patternCylinder record a) *
        iidLaw q hq (patternCylinder (bridge.sites x d) (bridge.pattern x d))) *
      iidLaw q hq ((fun ω : Config ↦ (freshHalfPlane x d).domRestrict ω) ⁻¹' A) := by
  have hdis : Disjoint (↑(record ∪ bridge.sites x d) : Set Vertex) (freshHalfPlane x d) := by
    rw [Finset.coe_union, Set.disjoint_union_left]
    exact ⟨hfar, bridge.sites_disjoint_fresh x d⟩
  rw [patternCylinder_inter_disjoint hrecord,
    iidLaw_patternCylinder_mul_exterior q hq _ _ _ hdis A hA,
    ← patternCylinder_inter_disjoint hrecord,
    iidLaw_disjoint_patternCylinder_mul q hq hrecord]

theorem Bridge.translate_entrance (x : Vertex) (d : Direction) :
    (Bridge.straight.entrance x d).translate d.quarterTurn.step = Bridge.lateral.entrance x d :=
  rfl

/-- Translating the fresh environment couples the two moving-frame tests
with exactly opposite signs. A boundary-strip mask can be included in
the common sample values. -/
theorem Bridge.alternating_fresh_sums (ω : Config) (x : Vertex) (d : Direction)
    (absoluteTime length : ℕ) (value : ℕ → Config × Direction → ℝ) :
    (∑ j ∈ Finset.range length, (-1 : ℝ) ^ (absoluteTime + 1 + j) *
      value j (particleShift^[j] (particleFrame ω (Bridge.lateral.entrance x d)))) =
    -(∑ j ∈ Finset.range length, (-1 : ℝ) ^ (absoluteTime + j) *
      value j (particleShift^[j]
        (particleFrame (translateConfig d.quarterTurn.step ω) (Bridge.straight.entrance x d)))) := by
  rw [particleFrame_translateConfig, Bridge.translate_entrance]
  exact parity_shift_sum absoluteTime length fun j ↦
    value j (particleShift^[j] (particleFrame ω (Bridge.lateral.entrance x d)))

theorem Bridge.patterns_disjoint (x : Vertex) (d : Direction) :
    Disjoint (patternCylinder (Bridge.straight.sites x d) (Bridge.straight.pattern x d))
      (patternCylinder (Bridge.lateral.sites x d) (Bridge.lateral.pattern x d)) := by
  apply Set.disjoint_left.mpr
  intro ω hs hl
  have h₁ : ω x = Pairing.straight := hs x (by simp [sites])
  have h₂ : ω x = Surgery.pairingFor d.opposite d.quarterTurn := by
    have hh : ω x = Bridge.lateral.pattern x d x := hl x (by simp [sites])
    simpa [pattern] using hh
  have h := h₁.symm.trans h₂
  cases d <;> exact (by decide : Pairing.straight ≠ Surgery.pairingFor _ _) h

theorem Bridge.iidLaw_record_both_fresh (q : ℝ) (hq : 0 < q ∧ q < 1)
    (x : Vertex) (d : Direction) (record : Finset Vertex) (a : Config)
    (hrecord : ∀ b : Bridge, Disjoint record (b.sites x d))
    (hfar : Disjoint (↑record : Set Vertex) (freshHalfPlane x d))
    (A : Bridge → Set (↥(freshHalfPlane x d) → Pairing)) (hA : ∀ b, MeasurableSet (A b)) :
    let R := patternCylinder record a
    let test b := (fun ω : Config ↦ (freshHalfPlane x d).domRestrict ω) ⁻¹' A b
    let U b := (R ∩ patternCylinder (b.sites x d) (b.pattern x d)) ∩ test b
    iidLaw q hq (U .straight ∪ U .lateral) =
      iidLaw q hq R * (ENNReal.ofReal (1 - q) * iidLaw q hq (test .straight) +
        (ENNReal.ofReal (q / 2)) ^ 2 * iidLaw q hq (test .lateral)) := by
  intro R test U
  have hmeas (b : Bridge) : MeasurableSet (U b) := by
    exact ((measurableSet_patternCylinder _ _).inter (measurableSet_patternCylinder _ _)).inter
      ((hA b).preimage (Measurable.of_eval fun z ↦ measurable_pi_apply (z : Vertex)))
  have hdis : Disjoint (U .straight) (U .lateral) :=
    (Bridge.patterns_disjoint x d).mono (fun _ hu ↦ hu.1.2) (fun _ hu ↦ hu.1.2)
  have hm (b : Bridge) : iidLaw q hq (U b) =
      (iidLaw q hq R * iidLaw q hq (patternCylinder (b.sites x d) (b.pattern x d))) *
        iidLaw q hq (test b) :=
    b.iidLaw_record_pattern_fresh q hq x d record a (hrecord b) hfar (A b) (hA b)
  rw [measure_union hdis (hmeas .lateral), hm, hm, Bridge.iidLaw_pattern, Bridge.iidLaw_pattern,
    mul_add, mul_assoc, mul_assoc]

end Lorentz.UniqueRay
