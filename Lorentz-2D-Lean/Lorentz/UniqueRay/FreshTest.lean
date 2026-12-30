module

public import Lorentz.UniqueRay.HalfPlane
public import Lorentz.UniqueRay.SignEvent

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped Classical ENNReal

/-- The local observation agrees whenever its finite observations and the
outgoing direction agree. -/
def ObservesOnly (sites : Finset Vertex) (f : ParticleState → ℝ) : Prop :=
  ∀ s t : ParticleState, s.2 = t.2 →
    (∀ v ∈ sites, s.1 v = t.1 v) → f s = f t

theorem observesOnly_local_sign {B : Set ParticleState} (hB : LocalEvent B) (c : ℝ) :
    ∃ sites : Finset Vertex, ObservesOnly sites (fun s ↦ c * (if s ∈ B then 1 else -1)) := by
  obtain ⟨sites, hs⟩ := hB
  exact ⟨sites, fun s t hd hf ↦ by simp only [hs s t hd hf]⟩

def freshDeparture (ω : Config) (x : Vertex) (d : Direction) (j : ℕ) : Dart :=
  (successor ω)^[j + 1] (⟨x, d⟩ : Dart)

def observationFits (sites : Finset Vertex) (fresh : Set Vertex) (a : Dart) : Prop :=
  ∀ v ∈ sites, a.tail + v ∈ fresh

noncomputable def maskedValue (sites : Finset Vertex) (fresh : Set Vertex)
    (f : ParticleState → ℝ) (ω : Config) (a : Dart) : ℝ :=
  if observationFits sites fresh a then f (particleFrame ω a) else 0

noncomputable def freshAlternatingSum
    (sites : Finset Vertex) (f : ParticleState → ℝ) (ω : Config)
    (x : Vertex) (d : Direction) (parity length : ℕ) : ℝ :=
  ∑ j ∈ Finset.range length, (-1 : ℝ) ^ (parity + j) *
    maskedValue sites (freshHalfPlane x d) f ω (freshDeparture ω x d j)

theorem measurable_freshAlternatingSum (sites : Finset Vertex) {f : ParticleState → ℝ}
    (hm : Measurable f) (x : Vertex) (d : Direction) (parity length : ℕ) :
    Measurable fun ω ↦ freshAlternatingSum sites f ω x d parity length := by
  have hmasked : Measurable fun p : Config × Dart ↦ maskedValue sites (freshHalfPlane x d) f p.1 p.2 := by
    apply measurable_from_prod_countable_left
    intro a
    by_cases hfit : observationFits sites (freshHalfPlane x d) a
    · have hframe : Measurable fun ω : Config ↦ particleFrame ω a :=
        (Measurable.of_eval fun z ↦ measurable_pi_apply (z + a.tail)).prodMk measurable_const
      simpa [maskedValue, hfit, Function.comp_def] using hm.comp hframe
    · simp [maskedValue, hfit]
  unfold freshAlternatingSum
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.mul (hmasked.comp (measurable_id.prodMk (measurable_forwardOrbit _ _)))

theorem confined_replay_of_agree_fresh {ω ω' : Config} {x : Vertex} {d : Direction} {n r : ℕ}
    (h : ω ∈ halfPlaneConfined x d n r)
    (ha : ∀ y ∈ freshHalfPlane x d, ω y = ω' y) :
    ω' ∈ halfPlaneConfined x d n r ∧ ∀ j < n,
      freshDeparture ω x d j = freshDeparture ω' x d j := by
  let root : Dart := ⟨x, d⟩
  have hr (j : ℕ) (hj : j ≤ n) : (successor ω)^[j] root = (successor ω')^[j] root := by
    apply arrival_prefix_replay root n _ j hj
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    exact ha _ (h k (Finset.mem_range.mp hk)).1
  exact ⟨fun j hj ↦ by
    change ((successor ω')^[j] root).head ∈ freshHalfPlane x d ∧
      latticeSupDistance ((successor ω')^[j] root).head (x + d.step) ≤ 5 * r
    rw [← hr j hj.le]
    exact h j hj,
    fun j hj ↦ hr (j + 1) (Nat.succ_le_of_lt hj)⟩

theorem freshAlternatingSum_replay (sites : Finset Vertex) {f : ParticleState → ℝ}
    (hf : ObservesOnly sites f) {ω ω' : Config} {x : Vertex} {d : Direction} {n r : ℕ}
    (parity : ℕ) (h : ω ∈ halfPlaneConfined x d n r)
    (ha : ∀ y ∈ freshHalfPlane x d, ω y = ω' y) :
    freshAlternatingSum sites f ω x d parity n = freshAlternatingSum sites f ω' x d parity n := by
  unfold freshAlternatingSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [← (confined_replay_of_agree_fresh h ha).2 j (Finset.mem_range.mp hj)]
  congr 1
  unfold maskedValue
  by_cases hfit : observationFits sites (freshHalfPlane x d) (freshDeparture ω x d j)
  · rw [ite_eq_left hfit, ite_eq_left hfit]
    refine hf (particleFrame ω (freshDeparture ω x d j))
      (particleFrame ω' (freshDeparture ω x d j)) rfl ?_
    intro v hv
    exact ha _ (by simpa [add_comm] using hfit v hv)
  · simp [hfit]

/-- The two bridge choices see translates of the same fresh trace. The
observation mask is identical under the transverse translation, including
for windows that extend some distance along the entrance line. -/
theorem freshAlternatingSum_quarterTranslate (sites : Finset Vertex) (f : ParticleState → ℝ)
    (ω : Config) (x : Vertex) (d : Direction) (parity length : ℕ) :
    freshAlternatingSum sites f ω (x + d.quarterTurn.step) d (parity + 1) length =
      -freshAlternatingSum sites f (translateConfig d.quarterTurn.step ω) x d parity length := by
  let w := d.quarterTurn.step
  have hdart (j : ℕ) : (freshDeparture (translateConfig w ω) x d j).translate w =
      freshDeparture ω (x + w) d j :=
    (translate_successor w ω).iterate_right (j + 1) (⟨x, d⟩ : Dart)
  have hfit (a : Dart) : observationFits sites (freshHalfPlane (x + w) d) (a.translate w) ↔
      observationFits sites (freshHalfPlane x d) a := by
    unfold observationFits
    simp only [Dart.translate, add_right_comm a.tail w, freshHalfPlane_add_iff]
  have hvalue (j : ℕ) : maskedValue sites (freshHalfPlane (x + w) d) f ω
      (freshDeparture ω (x + w) d j) =
      maskedValue sites (freshHalfPlane x d) f (translateConfig w ω)
        (freshDeparture (translateConfig w ω) x d j) := by
    unfold maskedValue
    rw [← hdart, hfit, particleFrame_translateConfig]
  change freshAlternatingSum sites f ω (x + w) d (parity + 1) length =
    -freshAlternatingSum sites f (translateConfig w ω) x d parity length
  simp only [freshAlternatingSum, hvalue]
  exact parity_shift_sum parity length _

def freshNonpositiveTest (sites : Finset Vertex) (f : ParticleState → ℝ)
    (x : Vertex) (d : Direction) (parity n r : ℕ) : Set Config :=
  halfPlaneConfined x d n r ∩ {ω | freshAlternatingSum sites f ω x d parity n ≤ 0}

theorem measurableSet_freshNonpositiveTest (sites : Finset Vertex) {f : ParticleState → ℝ}
    (hm : Measurable f) (x : Vertex) (d : Direction) (parity n r : ℕ) :
    MeasurableSet (freshNonpositiveTest sites f x d parity n r) :=
  (measurableSet_halfPlaneConfined x d n r).inter
    (measurableSet_le (measurable_freshAlternatingSum sites hm x d parity n) measurable_const)

noncomputable def extendFresh (fresh : Set Vertex) (interior : ↥fresh → Pairing) : Config :=
  fun y ↦ if hy : y ∈ fresh then interior ⟨y, hy⟩ else .straight

theorem measurable_extendFresh (fresh : Set Vertex) : Measurable (extendFresh fresh) := by
  refine .of_eval fun x ↦ ?_
  by_cases hx : x ∈ fresh
  · simpa only [extendFresh, dite_eq_left hx] using
      (measurable_pi_apply (X := fun _ ↦ Pairing) (⟨x, hx⟩ : ↥fresh))
  · simpa only [extendFresh, dite_eq_right hx] using (measurable_const (a := Pairing.straight))

theorem freshNonpositiveTest_restrict (sites : Finset Vertex) {f : ParticleState → ℝ}
    (hf : ObservesOnly sites f) (x : Vertex) (d : Direction) (parity n r : ℕ)
    (fresh : Set Vertex) (he : freshHalfPlane x d = fresh) :
    (fun ω : Config ↦ fresh.domRestrict ω) ⁻¹'
      (extendFresh fresh ⁻¹' freshNonpositiveTest sites f x d parity n r) =
        freshNonpositiveTest sites f x d parity n r := by
  subst fresh
  ext ω
  let ω' := extendFresh (freshHalfPlane x d) ((freshHalfPlane x d).domRestrict ω)
  have hω (y) (hy : y ∈ freshHalfPlane x d) : ω y = ω' y := by simp [ω', extendFresh, hy, Set.domRestrict]
  change ω' ∈ freshNonpositiveTest sites f x d parity n r ↔
    ω ∈ freshNonpositiveTest sites f x d parity n r
  constructor
  · rintro ⟨hconf, hscore⟩
    have hsym y hy := (hω y hy).symm
    refine ⟨(confined_replay_of_agree_fresh hconf hsym).1, ?_⟩
    change freshAlternatingSum sites f ω x d parity n ≤ 0
    rw [← freshAlternatingSum_replay sites hf parity hconf hsym]
    exact hscore
  · rintro ⟨hconf, hscore⟩
    refine ⟨(confined_replay_of_agree_fresh hconf hω).1, ?_⟩
    change freshAlternatingSum sites f ω' x d parity n ≤ 0
    rw [← freshAlternatingSum_replay sites hf parity hconf hω]
    exact hscore

theorem halfPlaneConfined_translate_preimage (x v : Vertex) (d : Direction) (n r : ℕ) :
    translateConfig v ⁻¹' halfPlaneConfined x d n r = halfPlaneConfined (x + v) d n r := by
  ext ω
  have he : (x + v) + d.step = (x + d.step) + v := add_right_comm _ _ _
  simp only [halfPlaneConfined, Set.mem_preimage, Set.mem_ofPred_eq, translated_head_iterate,
    he, freshHalfPlane_add_iff, latticeSupDistance_add]

theorem freshNonpositiveTest_quarterTranslate (sites : Finset Vertex) (f : ParticleState → ℝ)
    (x : Vertex) (d : Direction) (parity n r : ℕ) :
    translateConfig d.quarterTurn.step ⁻¹'
      (halfPlaneConfined x d n r ∩ {ω | 0 ≤ freshAlternatingSum sites f ω x d parity n}) =
        freshNonpositiveTest sites f (x + d.quarterTurn.step) d (parity + 1) n r := by
  rw [Set.preimage_inter, halfPlaneConfined_translate_preimage, freshNonpositiveTest]
  congr 1
  ext ω
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, freshAlternatingSum_quarterTranslate]
  exact neg_nonpos.symm

theorem iidLaw_fresh_pair_lower {q : ℝ} {hq : 0 < q ∧ q < 1}
    (sites : Finset Vertex) {f : ParticleState → ℝ} (hm : Measurable f)
    (x : Vertex) (d : Direction) (parity n r : ℕ) :
    iidLaw q hq (halfPlaneConfined x d n r) ≤
      iidLaw q hq (freshNonpositiveTest sites f x d parity n r) +
        iidLaw q hq (freshNonpositiveTest sites f (x + d.quarterTurn.step) d (parity + 1) n r) := by
  let w := d.quarterTurn.step
  let A := halfPlaneConfined x d n r ∩ {ω | 0 ≤ freshAlternatingSum sites f ω x d parity n}
  have hA : MeasurableSet A := (measurableSet_halfPlaneConfined _ _ _ _).inter
    (measurableSet_le measurable_const (measurable_freshAlternatingSum sites hm _ _ _ _))
  have hall : halfPlaneConfined x d n r = freshNonpositiveTest sites f x d parity n r ∪ A := by
    ext ω
    simp only [freshNonpositiveTest, A, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hc
      exact (le_total (freshAlternatingSum sites f ω x d parity n) 0).elim
        (fun hn ↦ Or.inl ⟨hc, hn⟩) (fun hp ↦ Or.inr ⟨hc, hp⟩)
    · exact fun h ↦ h.elim And.left And.left
  have hμ : iidLaw q hq (freshNonpositiveTest sites f (x + w) d (parity + 1) n r) =
      iidLaw q hq A := by
    have hmw : Measurable (translateConfig w) := .of_eval fun y ↦ measurable_pi_apply (y + w)
    rw [← freshNonpositiveTest_quarterTranslate, ← Measure.map_apply hmw hA, iidLaw_translate]
  rw [hμ, hall]
  exact measure_union_le _ _

def Bridge.testParity (b : Bridge) (parity : ℕ) : ℕ :=
  match b with
  | .straight => parity
  | .lateral => parity + 1

theorem Bridge.freshPlane_entrance (b : Bridge) (x : Vertex) (d : Direction) :
    freshHalfPlane (b.entrance x d).tail d = freshHalfPlane x d := by
  cases b
  · rfl
  · ext y
    change forwardHeight d (x + d.quarterTurn.step) < forwardHeight d y ↔
      forwardHeight d x < forwardHeight d y
    rw [forwardHeight_add_quarter]

def Bridge.successTest (b : Bridge) (sites : Finset Vertex) (f : ParticleState → ℝ)
    (x : Vertex) (d : Direction) (parity n r : ℕ) : Set Config :=
  patternCylinder (b.sites x d) (b.pattern x d) ∩
    freshNonpositiveTest sites f (b.entrance x d).tail d (b.testParity parity) n r

/-- The exact clock-parity coupling and independence give the two bounds
on each stopped record separately. The event is the union of the two
prescribed bridge patterns with nonpositive tested sum. -/
theorem iidLaw_record_successTest_bounds (q : ℝ) (hq : 0 < q ∧ q < 1)
    (sites : Finset Vertex) {f : ParticleState → ℝ} (hm : Measurable f)
    (hf : ObservesOnly sites f) (x : Vertex) (d : Direction) (parity n r : ℕ)
    (record : Finset Vertex) (a : Config)
    (hrecord : ∀ b : Bridge, Disjoint record (b.sites x d))
    (hfar : Disjoint (↑record : Set Vertex) (freshHalfPlane x d)) :
    let R := patternCylinder record a
    let B := Bridge.straight.successTest sites f x d parity n r ∪
      Bridge.lateral.successTest sites f x d parity n r
    let m := min (ENNReal.ofReal (1 - q)) (ENNReal.ofReal (q / 2) ^ 2)
    let M := ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) ^ 2
    iidLaw q hq R * (m * iidLaw q hq (halfPlaneConfined x d n r)) ≤
      iidLaw q hq (R ∩ B) ∧
      iidLaw q hq (R ∩ B) ≤ iidLaw q hq R * (M * iidLaw q hq (halfPlaneConfined x d n r)) := by
  intro R B m M
  let T (b : Bridge) := freshNonpositiveTest sites f (b.entrance x d).tail d (b.testParity parity) n r
  let A (b : Bridge) : Set (↥(freshHalfPlane x d) → Pairing) :=
    extendFresh (freshHalfPlane x d) ⁻¹' T b
  have hA (b : Bridge) : MeasurableSet (A b) :=
    (measurableSet_freshNonpositiveTest sites hm _ _ _ _ _).preimage (measurable_extendFresh _)
  have hT (b : Bridge) : (fun ω : Config ↦ (freshHalfPlane x d).domRestrict ω) ⁻¹' A b = T b := by
    exact freshNonpositiveTest_restrict sites hf (b.entrance x d).tail d (b.testParity parity) n r
      (freshHalfPlane x d) (b.freshPlane_entrance x d)
  have heq : iidLaw q hq (R ∩ B) = iidLaw q hq R *
      (ENNReal.ofReal (1 - q) * iidLaw q hq (T .straight) +
        (ENNReal.ofReal (q / 2)) ^ 2 * iidLaw q hq (T .lateral)) := by
    have h := Bridge.iidLaw_record_both_fresh q hq x d record a hrecord hfar A hA
    simp only [hT] at h
    simpa only [B, Bridge.successTest, ← Set.inter_assoc, Set.inter_union_distrib_left, R, T] using h
  have hlower : iidLaw q hq (halfPlaneConfined x d n r) ≤
      iidLaw q hq (T .straight) + iidLaw q hq (T .lateral) :=
    iidLaw_fresh_pair_lower sites hm x d parity n r
  have hupper₁ : iidLaw q hq (T .straight) ≤ iidLaw q hq (halfPlaneConfined x d n r) :=
    measure_mono Set.inter_subset_left
  have hupper₂ : iidLaw q hq (T .lateral) ≤ iidLaw q hq (halfPlaneConfined x d n r) := by
    have hh := measure_mono (μ := iidLaw q hq)
      (show T .lateral ⊆ halfPlaneConfined (x + d.quarterTurn.step) d n r from
        Set.inter_subset_left)
    rwa [iidLaw_halfPlaneConfined_east_origin q hq (x + d.quarterTurn.step),
      ← iidLaw_halfPlaneConfined_east_origin q hq x d n r] at hh
  rw [heq]
  constructor
  · apply mul_le_mul_of_nonneg_left _ zero_le
    calc
      _ ≤ m * (iidLaw q hq (T .straight) + iidLaw q hq (T .lateral)) :=
        mul_le_mul_of_nonneg_left hlower zero_le
      _ = _ + _ := mul_add _ _ _
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le)
  · apply mul_le_mul_of_nonneg_left _ zero_le
    change _ ≤ (ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) ^ 2) * _
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hupper₁ zero_le)
      (mul_le_mul_of_nonneg_left hupper₂ zero_le)

end Lorentz.UniqueRay
