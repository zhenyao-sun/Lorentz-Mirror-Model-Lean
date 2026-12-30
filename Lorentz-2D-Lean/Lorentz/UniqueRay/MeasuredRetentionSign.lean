module

public import Lorentz.UniqueRay.CircuitSign
public import Lorentz.UniqueRay.AnnulusTransfer
public import Lorentz.UniqueRay.Exclusion

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped Classical ENNReal

/-- Two retained passages cross when they share a vertex and use the
four alternating ports. The two darts of each passage are its current
dart and its predecessor in that half's oriented traversal. -/
def retainedPassageCross (a beforeA b beforeB : Dart) : ZMod 2 :=
  if a.tail = b.tail ∧ a.direction = beforeA.direction ∧
      b.direction = beforeB.direction ∧ a.direction ≠ b.direction ∧
      a.direction ≠ b.direction.opposite then 1 else 0

def retainedCrossTerm (ω : Config) (e : Dart) (past future : ℕ → ℤ)
    (ij : ℕ × ℕ) : ZMod 2 :=
  retainedPassageCross
    (orbit ω e (past ij.1)) (orbit ω e (past (ij.1 + 1)))
    (orbit ω e.reverse (future ij.2)) (orbit ω e.reverse (future (ij.2 + 1)))

theorem measurable_orbit_at (e : Dart) {time : Config → ℤ} (ht : Measurable time) :
    Measurable fun ω ↦ orbit ω e (time ω) :=
  (measurable_from_prod_countable_left (f := fun v : Config × ℤ ↦ orbit v.1 e v.2)
    (measurable_orbit e)).comp (measurable_id.prodMk ht)

theorem measurable_retainedCrossTerm (e : Dart) (past future : ℕ → Config → ℤ)
    (hp : ∀ j, Measurable (past j)) (hf : ∀ j, Measurable (future j)) (ij : ℕ × ℕ) :
    Measurable fun ω ↦ retainedCrossTerm ω e (fun j ↦ past j ω) (fun j ↦ future j ω) ij :=
  (measurable_of_countable (fun p : Dart × Dart × Dart × Dart ↦
    retainedPassageCross p.1 p.2.1 p.2.2.1 p.2.2.2)).comp
      ((measurable_orbit_at _ (hp ij.1)).prodMk
        ((measurable_orbit_at _ (hp (ij.1 + 1))).prodMk
          ((measurable_orbit_at _ (hf ij.2)).prodMk
            (measurable_orbit_at _ (hf (ij.2 + 1))))))

theorem finite_support_retainedCrossTerm {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (past future : ℕ → ℤ) (hp : ∀ j, PastStep ω e (past j) (past (j + 1)))
    (hf : ∀ j, PastStep ω e.reverse (future j) (future (j + 1)))
    (hf₀ : future 0 = 0)
    (U : Finset Vertex) (hU : ∀ j, (orbit ω e (past j)).tail ∈ futureVertices ω e 1 →
      (orbit ω e (past j)).tail ∈ U) :
    (Function.support (retainedCrossTerm ω e past future)).Finite := by
  let x (j : ℕ) := (orbit ω e (past j)).tail
  let y (j : ℕ) := (orbit ω e.reverse (future j)).tail
  have hFuture (j : ℕ) : y j ∈ futureVertices ω e 1 := by
    have hj := retention_indices_decrease hf j
    rw [hf₀] at hj
    refine ⟨-(future j) + 1, by omega, ?_⟩
    dsimp [y]
    rw [orbit_of_reverse, Dart.reverse, orbit_add_one, successor_tail]
  have hfiniteX : {j | x j ∈ U}.Finite := by
    change (past ⁻¹' {t : ℤ | (orbit ω e t).tail ∈ U}).Finite
    exact (finite_orbit_visits he U).preimage
      (strictAnti_nat_of_succ_lt (fun j ↦ (hp j).lt)).injective.injOn
  have hrev : ¬ Periodic ω e.reverse := (periodic_reverse ω e).not.mpr he
  have hfiniteY : {j | y j ∈ U}.Finite := by
    change (future ⁻¹' {t : ℤ | (orbit ω e.reverse t).tail ∈ U}).Finite
    exact (finite_orbit_visits hrev U).preimage
      (strictAnti_nat_of_succ_lt (fun j ↦ (hf j).lt)).injective.injOn
  refine (hfiniteX.prod hfiniteY).subset ?_
  rintro ⟨i, j⟩ hij
  have heq : x i = y j := by
    by_contra hn
    change (orbit ω e (past i)).tail ≠ (orbit ω e.reverse (future j)).tail at hn
    exact hij (by simp [retainedCrossTerm, retainedPassageCross, hn])
  have hxF : x i ∈ futureVertices ω e 1 := by rw [heq]; exact hFuture j
  have hxU : x i ∈ U := hU i hxF
  exact ⟨hxU, show y j ∈ U from heq ▸ hxU⟩

/-- Both retentions contribute omitted trails. The physical finite
circuits are indexed by their single chosen representative. -/
noncomputable def lastRayContourTerm (code : Dart ↪ ℕ) (ω : Config) (e : Dart)
    (past future : ℕ → ℤ) (f : Vertex) : Dart ⊕ (ℕ ⊕ ℕ) → ZMod 2
  | .inl d => physicalCircuitIndex code ω d f
  | .inr (.inl j) => pastOmittedIndex e past ω f j
  | .inr (.inr j) => pastOmittedIndex e.reverse future ω f j

theorem measurable_lastRayContourTerm (code : Dart ↪ ℕ) (e : Dart)
    (past future : ℕ → Config → ℤ) (hp : ∀ j, Measurable (past j))
    (hf : ∀ j, Measurable (future j)) (f : Vertex) (i : Dart ⊕ (ℕ ⊕ ℕ)) :
    Measurable fun ω ↦ lastRayContourTerm code ω e (fun j ↦ past j ω) (fun j ↦ future j ω) f i := by
  rcases i with d | (j | j)
  · exact measurable_physicalCircuitIndex code d f
  · exact measurable_pastOmittedIndex e past hp f j
  · exact measurable_pastOmittedIndex e.reverse future hf f j

noncomputable def retainedContourSign (code : Dart ↪ ℕ) (ω : Config) (e : Dart)
    (past future : ℕ → ℤ) : ℝ :=
  checkerboard (leftFace e) *
    paritySign ((∑ᶠ ij, retainedCrossTerm ω e past future ij) +
      ∑ᶠ i, lastRayContourTerm code ω e past future (leftFace e) i)

theorem measurable_retainedContourSign (code : Dart ↪ ℕ) (e : Dart)
    (past future : ℕ → Config → ℤ) (hp : ∀ j, Measurable (past j))
    (hf : ∀ j, Measurable (future j)) :
    Measurable fun ω ↦ retainedContourSign code ω e (fun j ↦ past j ω) (fun j ↦ future j ω) :=
  measurable_measuredContourSign _ _ _ measurable_const
    (measurable_finsum_parity _ (measurable_retainedCrossTerm e past future hp hf))
    (measurable_lastRayContourTerm code e past future hp hf (leftFace e))

theorem retainedContourSign_values (code : Dart ↪ ℕ) (ω : Config) (e : Dart)
    (past future : ℕ → ℤ) :
    retainedContourSign code ω e past future = 1 ∨ retainedContourSign code ω e past future = -1 := by
  unfold retainedContourSign checkerboard paritySign
  split_ifs <;> norm_num

/-- The finite support and path conditions for the actual retained sign
at one rooted directed bond. They are stable under recentering once the
geometric index is identified with the closed-contour index. -/
structure GoodRetainedPair (code : Dart ↪ ℕ) (ω : Config) (e : Dart)
    (past future : ℕ → ℤ) : Prop where
  past_root : past 0 = 0
  future_root : future 0 = 0
  past_steps : ∀ j, PastStep ω e (past j) (past (j + 1))
  future_steps : ∀ j, PastStep ω e.reverse (future j) (future (j + 1))
  past_contacts : ∃ U : Finset Vertex, ∀ j,
    (orbit ω e (past j)).tail ∈ futureVertices ω e 1 → (orbit ω e (past j)).tail ∈ U
  future_contacts : ∃ U : Finset Vertex, ∀ j,
    (orbit ω e.reverse (future j)).tail ∈ futureVertices ω e.reverse 1 →
      (orbit ω e.reverse (future j)).tail ∈ U
  physical_support : ∀ f, (Function.support fun d ↦ physicalCircuitIndex code ω d f).Finite
  past_support : ∀ f, (Function.support (pastOmittedIndex e past ω f)).Finite
  future_support : ∀ f, (Function.support (pastOmittedIndex e.reverse future ω f)).Finite

theorem GoodRetainedPair.finite_cross_support {code : Dart ↪ ℕ} {ω : Config} {e : Dart}
    {past future : ℕ → ℤ} (h : GoodRetainedPair code ω e past future)
    (he : ¬ Periodic ω e) :
    (Function.support (retainedCrossTerm ω e past future)).Finite := by
  obtain ⟨U, hU⟩ := h.past_contacts
  exact finite_support_retainedCrossTerm he past future h.past_steps h.future_steps h.future_root U hU

theorem LastRayHypotheses.exists_measured_goodRetainedPair {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (code : Dart ↪ ℕ)
    (hEnclose : ∀ (e : Dart) (f : Vertex),
      ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e → ω ∉ ⋂ r : ℕ, RemoteOddCircuit f r) :
    ∃ select : Dart → ℕ → Config → ℤ, (∀ e j, Measurable (select e j)) ∧
      ∀ᵐ ω ∂iidLaw q hq, ∀ e : Dart, ¬ Periodic ω e →
        GoodRetainedPair code ω e (fun j ↦ select e j ω) (fun j ↦ select e.reverse j ω) := by
  classical
  choose select hm hz hs using h.exists_measurable_ae_past_retention
  refine ⟨select, hm, ?_⟩
  have hP : ∀ᵐ ω ∂iidLaw q hq, ∀ e : Dart, ¬ Periodic ω e →
      (∀ n, PastStep ω e (select e n ω) (select e (n + 1) ω)) ∧
      ∃ U : Finset Vertex, ∀ n,
        (orbit ω e (select e n ω)).tail ∈ futureVertices ω e 1 →
          (orbit ω e (select e n ω)).tail ∈ U := ae_all_iff.mpr hs
  have hE : ∀ᵐ ω ∂iidLaw q hq, ∀ (e : Dart) (f : Vertex),
      ¬ Periodic ω e → ω ∉ ⋂ r : ℕ, RemoteOddCircuit f r :=
    ae_all_iff.mpr fun e ↦ ae_all_iff.mpr (hEnclose e)
  have hR (e : Dart) (f : Vertex) :
      ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e → ω ∉ ⋂ r : ℕ, RemoteOddInterval e f r := by
    filter_upwards [h.ae_remote_orbitWalk_index_zero e f] with ω hω he hall
    obtain ⟨r, hr⟩ := hω he
    obtain ⟨_, i, n, hclose, hdis, hodd⟩ := Set.mem_iInter.mp hall r
    exact hodd (hr i n hclose hdis)
  have hR' : ∀ᵐ ω ∂iidLaw q hq, ∀ (e : Dart) (f : Vertex),
      ¬ Periodic ω e → ω ∉ ⋂ r : ℕ, RemoteOddInterval e f r :=
    ae_all_iff.mpr fun e ↦ ae_all_iff.mpr (hR e)
  filter_upwards [hP, hE, hR'] with ω hp hE hR e he
  have hrev : ¬ Periodic ω e.reverse := (periodic_reverse ω e).not.mpr he
  refine ⟨hz e ω, hz e.reverse ω, (hp e he).1, (hp e.reverse hrev).1,
    (hp e he).2, (hp e.reverse hrev).2, ?_, ?_, ?_⟩
  · exact fun f ↦ finite_support_physicalCircuitIndex code ω f (hE e f he)
  · exact fun f ↦ finite_support_pastOmittedIndex he _ (hp e he).1 f (hR e f he)
  · exact fun f ↦ finite_support_pastOmittedIndex hrev _ (hp e.reverse hrev).1 f (hR e.reverse f hrev)


/-- The two geometric comparisons for the retained sign. Fixed-coordinate
advancement preserves the sign. Recentring by one step negates it. Each
comparison permits arbitrary good retention choices at both cuts. -/
structure RetainedSignGeometry (code : Dart ↪ ℕ) : Prop where
  advance : ∀ (ω : Config) (e : Dart) (p m p' m' : ℕ → ℤ),
    HasUniqueDoubleRay ω → ¬ Periodic ω e →
    GoodRetainedPair code ω e p m →
    GoodRetainedPair code ω (successor ω e) p' m' →
    retainedContourSign code ω (successor ω e) p' m' = retainedContourSign code ω e p m
  recenter : ∀ (ω : Config) (e : Dart) (p m p' m' : ℕ → ℤ),
    e.tail = 0 → HasUniqueDoubleRay ω → ¬ Periodic ω e →
    GoodRetainedPair code ω (successor ω e) p m →
    GoodRetainedPair code (translateConfig e.head ω) ⟨0, (successor ω e).direction⟩ p' m' →
    retainedContourSign code (translateConfig e.head ω) ⟨0, (successor ω e).direction⟩ p' m' =
      -retainedContourSign code ω (successor ω e) p m

private theorem particleLaw_fst (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (particleLaw q hq).map Prod.fst = iidLaw q hq := by
  rw [particleLaw, ← Measure.mapₗ_apply_of_measurable measurable_fst, map_smul, map_sum]
  have hmap (d : Direction) :
      Measure.mapₗ Prod.fst ((iidLaw q hq).map (fun ω ↦ (ω, d))) = iidLaw q hq := by
    have hm : Measurable (fun ω : Config ↦ (ω, d)) := measurable_id.prodMk measurable_const
    rw [Measure.mapₗ_apply_of_measurable measurable_fst, Measure.map_map measurable_fst hm]
    exact Measure.map_id
  simp only [hmap, Finset.sum_const, Finset.card_univ,
    show Fintype.card Direction = 4 from rfl, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  rw [smul_smul]
  change ((4 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)) • iidLaw q hq = _
  rw [ENNReal.inv_mul_cancel] <;> norm_num

/-- Once enclosure finiteness and the deterministic geometric comparisons
hold, the measured sign on the actual particle space contradicts the
checked two-radius estimates. -/
theorem LastRayHypotheses.false_of_enclosures_and_retainedSignGeometry
    {q : ℝ} {hq : 0 < q ∧ q < 1} (h : LastRayHypotheses q hq) (code : Dart ↪ ℕ)
    (hEnclose : ∀ (e : Dart) (f : Vertex),
      ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e → ω ∉ ⋂ r : ℕ, RemoteOddCircuit f r)
    (hGeom : RetainedSignGeometry code) : False := by
  obtain ⟨select, hm, hgood⟩ := h.exists_measured_goodRetainedPair code hEnclose
  let root (d : Direction) : Dart := ⟨0, d⟩
  let sign (s : ParticleState) := retainedContourSign code s.1 (root s.2)
    (fun j ↦ select (root s.2) j s.1) (fun j ↦ select (root s.2).reverse j s.1)
  have hmeas : Measurable sign :=
    measurable_from_prod_countable_left fun d ↦
      measurable_retainedContourSign code (root d) _ _ (hm (root d)) (hm (root d).reverse)
  apply no_ae_measurable_alternating_sign h hmeas
    (fun s ↦ retainedContourSign_values code s.1 (root s.2) _ _)
  let A (s : ParticleState) : Prop := ∀ e : Dart, ¬ Periodic s.1 e →
    GoodRetainedPair code s.1 e (fun j ↦ select e j s.1) (fun j ↦ select e.reverse j s.1)
  have hA : ∀ᵐ s ∂particleLaw q hq, A s :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [particleLaw_fst]; exact hgood)
  have hA' : ∀ᵐ s ∂(particleLaw q hq).restrict rootSurvival, A s :=
    ae_mono Measure.restrict_le_self hA
  have hNext : ∀ᵐ s ∂(particleLaw q hq).restrict rootSurvival, A (particleShift s) :=
    (particleShift_measurePreserving_on_survival q hq).quasiMeasurePreserving.ae hA'
  have hUnique : ∀ᵐ s ∂(particleLaw q hq).restrict rootSurvival, HasUniqueDoubleRay s.1 :=
    ae_mono Measure.restrict_le_self
      (ae_of_ae_map measurable_fst.aemeasurable (by rw [particleLaw_fst]; exact h.unique))
  filter_upwards [hA', hNext, hUnique,
    ae_restrict_mem (μ := particleLaw q hq) measurableSet_rootSurvival]
    with s hs hs' hUnique hsurv
  let e := root s.2
  let next := successor s.1 e
  have he : ¬ Periodic s.1 e := hsurv
  have hn : ¬ Periodic s.1 next := by
    change ¬ Periodic s.1 (orbit s.1 e 1)
    exact (periodic_orbit_iff _ _ _).not.mpr he
  have hsurv' : particleShift s ∈ rootSurvival := by
    have hmem : s ∈ particleShift ⁻¹' rootSurvival := by
      rw [particleShift_preimage_rootSurvival]
      exact hsurv
    exact hmem
  have hn' : ¬ Periodic (particleShift s).1 (root (particleShift s).2) := hsurv'
  have ha := hGeom.advance s.1 e _ _ _ _ hUnique he (hs e he) (hs next hn)
  have ht := hGeom.recenter s.1 e _ _ _ _ rfl hUnique he (hs next hn)
    (hs' (root (particleShift s).2) hn')
  change sign (particleShift s) = _ at ht
  rw [ht, ha]


/-- The exact two remaining inputs for last-ray exclusion are a
uniform annular finite-section inverse and the fixed-coordinate
and recentering comparisons for retained contour signs. -/
theorem LastRayHypotheses.false_of_annulusInsertionMaps_and_retainedSignGeometry
    {q : ℝ} {hq : 0 < q ∧ q < 1} (h : LastRayHypotheses q hq) (code : Dart ↪ ℕ)
    (hInsert : ∀ (e : Dart) (f : Vertex) (rate : ℝ) (hRate : 0 < rate)
      (hSmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal),
        ∃ rMin cap : ℕ, ∀ r ≥ rMin, ∀ R : ℕ,
          ∀ᵐ out ∂(flaggedLaw q rate (square 0 R) hq hRate.le hSmall).map
            (outsideFlags (square 0 R)), AnnulusInsertionMap e f r R cap out)
    (hGeom : RetainedSignGeometry code) : False :=
  h.false_of_enclosures_and_retainedSignGeometry code
    (fun e f ↦ h.ae_no_unbounded_enclosingCircuits_of_contact_maps e f (hInsert e f)) hGeom


end Lorentz.UniqueRay
