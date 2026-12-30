module

public import Lorentz.UniqueRay.BridgeProbability

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped ENNReal

theorem halfPlaneReaches_replay_of_agree {ω ω' : Config} {x : Vertex} {d : Direction} {m : ℕ}
    (h : ω ∈ halfPlaneReaches x d m)
    (ha : ∀ y, y ∈ freshHalfPlane x d → Geometry.supRadius (x + d.step) y ≤ m → ω y = ω' y) :
    ω' ∈ halfPlaneReaches x d m := by
  obtain ⟨n, hstay, hhit⟩ := halfPlaneReaches_exists_first_hit h
  let e : Dart := ⟨x, d⟩
  have hread : ∀ y ∈ arrivalReadSites ω e n, ω y = ω' y := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hb := hstay j (Finset.mem_range.mp hj).le
    exact ha _ hb.1 hb.2
  have hreplay (j) (hj : j ≤ n) := (arrival_prefix_replay e n hread j hj).symm
  refine ⟨n, fun j hj ↦ ?_, ?_⟩
  · change ((successor ω')^[j] e).head ∈ freshHalfPlane x d
    rw [hreplay j hj]
    exact (hstay j hj).1
  · change m ≤ latticeSupDistance ((successor ω')^[n] e).head (x + d.step)
    rw [hreplay n le_rfl, ← Int.ofNat_le, cast_latticeSupDistance]
    exact hhit.ge

theorem halfPlaneReaches_restrict (x : Vertex) (d : Direction) (m : ℕ)
    (fresh : Set Vertex) (he : freshHalfPlane x d = fresh) :
    (fun ω : Config ↦ fresh.domRestrict ω) ⁻¹'
      (extendFresh fresh ⁻¹' halfPlaneReaches x d m) = halfPlaneReaches x d m := by
  subst fresh
  ext ω
  let ω' := extendFresh (freshHalfPlane x d) ((freshHalfPlane x d).domRestrict ω)
  have hω (y : Vertex) (hy : y ∈ freshHalfPlane x d) : ω y = ω' y := by simp [ω', extendFresh, hy, Set.domRestrict]
  change ω' ∈ halfPlaneReaches x d m ↔ ω ∈ halfPlaneReaches x d m
  exact ⟨fun h ↦ halfPlaneReaches_replay_of_agree h fun y hy _ ↦ (hω y hy).symm,
    fun h ↦ halfPlaneReaches_replay_of_agree h fun y hy _ ↦ hω y hy⟩

def Bridge.reachTest (b : Bridge) (x : Vertex) (d : Direction) (m : ℕ) : Set Config :=
  patternCylinder (b.sites x d) (b.pattern x d) ∩ halfPlaneReaches (b.entrance x d).tail d m

theorem measurableSet_bridge_reachTest (b : Bridge) (x : Vertex) (d : Direction) (m : ℕ) :
    MeasurableSet (b.reachTest x d m) :=
  (measurableSet_patternCylinder _ _).inter (measurableSet_halfPlaneReaches _ _ _)

def weakerBridgeRecordTest (m : ℕ) (key : ArrivalKey) : Set Config :=
  Bridge.straight.reachTest key.2.1.head key.2.1.direction m ∪
    Bridge.lateral.reachTest key.2.1.head key.2.1.direction m

theorem measurableSet_weakerBridgeRecordTest (m : ℕ) (key : ArrivalKey) :
    MeasurableSet (weakerBridgeRecordTest m key) :=
  (measurableSet_bridge_reachTest _ _ _ _).union (measurableSet_bridge_reachTest _ _ _ _)

def stoppedWeakerBridge (root : Dart) (radius : ℕ) (extra : Finset Vertex) (m : ℕ) : Set Config :=
  stoppedTest root (square 0 radius) extra (weakerBridgeRecordTest m)

theorem iidLaw_record_reachTest_eq (q : ℝ) (hq : 0 < q ∧ q < 1)
    (x : Vertex) (d : Direction) (m : ℕ)
    (record : Finset Vertex) (a : Config)
    (hrecord : ∀ b : Bridge, Disjoint record (b.sites x d))
    (hfar : Disjoint (↑record : Set Vertex) (freshHalfPlane x d)) :
    iidLaw q hq (patternCylinder record a ∩
      (Bridge.straight.reachTest x d m ∪ Bridge.lateral.reachTest x d m)) =
      iidLaw q hq (patternCylinder record a) *
        ((ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) ^ 2) *
          iidLaw q hq (halfPlaneReaches x d m)) := by
  let A (b : Bridge) := extendFresh (freshHalfPlane x d) ⁻¹'
    halfPlaneReaches (b.entrance x d).tail d m
  have hA (b : Bridge) : MeasurableSet (A b) :=
    (measurableSet_halfPlaneReaches _ _ _).preimage (measurable_extendFresh _)
  have hT (b : Bridge) : (fun ω : Config ↦ (freshHalfPlane x d).domRestrict ω) ⁻¹' A b =
      halfPlaneReaches (b.entrance x d).tail d m :=
    halfPlaneReaches_restrict _ _ _ _ (b.freshPlane_entrance x d)
  have h := Bridge.iidLaw_record_both_fresh q hq x d record a hrecord hfar A hA
  simp only [hT] at h
  have htranslate : iidLaw q hq (halfPlaneReaches (x + d.quarterTurn.step) d m) =
      iidLaw q hq (halfPlaneReaches x d m) :=
    iidLaw_halfPlaneReaches_translate q hq x d.quarterTurn.step d m
  simpa only [Bridge.reachTest, ← Set.inter_assoc, Set.inter_union_distrib_left,
    Bridge.entrance, htranslate, add_mul] using h

theorem stoppedBridgeTest_subset_weaker (root : Dart) (radius : ℕ)
    (extra sites : Finset Vertex) (f : ParticleState → ℝ) (n r m : ℕ)
    (hlarge : 4 * (2 * m + 1) ^ 2 < n) :
    stoppedBridgeTest root radius extra sites f n r ⊆ stoppedWeakerBridge root radius extra m := by
  apply Set.iUnion_mono
  intro key
  apply Set.inter_subset_inter_right
  intro ω h
  rcases h with h | h
  · exact Or.inl ⟨h.1, halfPlaneStays_subset_reaches_of_length _ _ hlarge fun j hj ↦ (h.2.1 j hj).1⟩
  · exact Or.inr ⟨h.1, halfPlaneStays_subset_reaches_of_length _ _ hlarge fun j hj ↦ (h.2.1 j hj).1⟩

private theorem supRadius_zero_le_add {x y : Vertex} {r m : ℕ}
    (hx : Geometry.supRadius 0 x ≤ r) (hy : Geometry.supRadius x y ≤ m) :
    Geometry.supRadius 0 y ≤ (r + m : ℕ) := by
  simp only [Geometry.supRadius, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff,
    abs_le, Nat.cast_add] at *
  omega

theorem stoppedWeakerBridge_replay {ω ω' : Config} {root : Dart}
    {radius large m : ℕ} {extra : Finset Vertex}
    (hroot : root.tail ∈ square 0 radius) (hextra : extra ⊆ square 0 large)
    (hspace : radius + 3 + m ≤ large) (h : ω ∈ stoppedWeakerBridge root radius extra m)
    (hagree : ∀ y ∈ square 0 large, ω y = ω' y) :
    ω' ∈ stoppedWeakerBridge root radius extra m := by
  obtain ⟨key, hfiber, hreach⟩ := Set.mem_iUnion.mp h
  obtain ⟨harrival, hkey⟩ := hfiber
  have hfc : arrivalFiber root (square 0 radius) extra key =
      patternCylinder (arrivalReadSites ω root key.1 ∪ extra) ω := by
    calc
      _ = arrivalFiber root (square 0 radius) extra (arrivalKey ω root extra key.1) :=
        congrArg (arrivalFiber root (square 0 radius) extra) hkey.symm
      _ = _ := arrivalFiber_eq_cylinder harrival
  have hrecord : ω' ∈ arrivalFiber root (square 0 radius) extra key := by
    rw [hfc]
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (hagree y (square_mono 0 (by omega) (harrival.readSites_subset hy))).symm
    · exact (hagree y (hextra hy)).symm
  refine Set.mem_iUnion.mpr ⟨key, hrecord, ?_⟩
  let e := key.2.1
  have hd : e = (successor ω)^[key.1] root := by
    have hd := congrArg (fun k : ArrivalKey ↦ k.2.1) hkey
    exact hd.symm
  have hin : Geometry.supRadius 0 e.tail ≤ radius :=
    (Geometry.supRadius_le_iff_mem_square _ _ _).mpr (hd ▸ harrival.incoming_tail_inside hroot)
  have hhead : Geometry.supRadius 0 e.head ≤ (radius + 1 : ℕ) :=
    (Geometry.supRadius_step 0 e).trans (by push_cast; omega)
  have htail (b : Bridge) :
      Geometry.supRadius 0 (b.entrance e.head e.direction).tail ≤ (radius + 2 : ℕ) := by
    cases b with
    | straight => exact hhead.trans (by push_cast; omega)
    | lateral =>
      exact (Geometry.supRadius_step 0 (⟨e.head, e.direction.quarterTurn⟩ : Dart)).trans
        (by push_cast at *; omega)
  have hfresh (b : Bridge) : Geometry.supRadius 0 (b.entrance e.head e.direction).head ≤
      (radius + 3 : ℕ) :=
    (Geometry.supRadius_step 0 (b.entrance e.head e.direction)).trans (by
      have hh := htail b
      push_cast at *
      omega)
  have hsites (b : Bridge) : b.sites e.head e.direction ⊆ square 0 large := by
    intro y hy
    apply (Geometry.supRadius_le_iff_mem_square _ _ _).mp
    cases b with
    | straight =>
      have hy' := Finset.mem_singleton.mp hy
      rw [hy']
      exact hhead.trans (by push_cast; omega)
    | lateral =>
      rcases Finset.mem_insert.mp hy with hy | hy
      · rw [hy]
        exact hhead.trans (by push_cast; omega)
      · have hy' := Finset.mem_singleton.mp hy
        rw [hy']
        exact (htail .lateral).trans (by push_cast; omega)
  have replay (b : Bridge) (hb : ω ∈ b.reachTest e.head e.direction m) :
      ω' ∈ b.reachTest e.head e.direction m := by
    refine ⟨fun y hy ↦ (hagree y (hsites b hy)).symm.trans (hb.1 y hy), ?_⟩
    apply halfPlaneReaches_replay_of_agree hb.2
    intro y _ hy
    have hhead : (b.entrance e.head e.direction).head =
        (b.entrance e.head e.direction).tail + e.direction.step := by cases b <;> rfl
    have hh : Geometry.supRadius (b.entrance e.head e.direction).head y ≤ m := hhead ▸ hy
    have hl := supRadius_zero_le_add (hfresh b) hh
    exact hagree y ((Geometry.supRadius_le_iff_mem_square _ _ _).mp (hl.trans (by push_cast; omega)))
  exact hreach.elim (fun h ↦ Or.inl (replay .straight h)) (fun h ↦ Or.inr (replay .lateral h))

theorem iidLaw_stoppedWeakerBridge_upper (q : ℝ) (hq : 0 < q ∧ q < 1)
    {root : Dart} {radius : ℕ} (hroot : root.tail ∈ square 0 radius)
    {extra : Finset Vertex} (hextra : extra ⊆ square 0 radius)
    {A : Set Config} (hA : MeasurableSet A)
    (hloc : ∀ ω ω', (∀ y ∈ extra, ω y = ω' y) → (ω ∈ A ↔ ω' ∈ A)) (m : ℕ) :
    iidLaw q hq (A ∩ stoppedWeakerBridge root radius extra m) ≤ iidLaw q hq A *
      ((ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) ^ 2) * iidLaw q hq (halfPlaneReaches 0 .east m)) := by
  let μ := iidLaw q hq
  let hi := (ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) ^ 2) * μ (halfPlaneReaches 0 .east m)
  have hrecord (key : ArrivalKey) :
      let fiber := A ∩ arrivalFiber root (square 0 radius) extra key
      μ (fiber ∩ weakerBridgeRecordTest m key) ≤ μ fiber * hi := by
    intro fiber
    by_cases hne : fiber.Nonempty
    · obtain ⟨ω, hω, hhit, hkey⟩ := hne
      have heq : arrivalFiber root (square 0 radius) extra key =
          patternCylinder (arrivalReadSites ω root key.1 ∪ extra) ω := by
        calc
          _ = arrivalFiber root (square 0 radius) extra (arrivalKey ω root extra key.1) :=
            congrArg (arrivalFiber root (square 0 radius) extra) hkey.symm
          _ = _ := arrivalFiber_eq_cylinder hhit
      have hsub : arrivalFiber root (square 0 radius) extra key ⊆ A := by
        intro ω' hin
        rw [heq] at hin
        exact (hloc ω ω' (fun x hx ↦ (hin x (Finset.mem_union_right _ hx)).symm)).mp hω
      have hsame : fiber = patternCylinder (arrivalReadSites ω root key.1 ∪ extra) ω := by
        change A ∩ arrivalFiber root (square 0 radius) extra key = _
        rw [Set.inter_eq_right.mpr hsub, heq]
      have hcut := hhit.bridge_fresh_of_square hroot extra hextra
      have hd : key.2.1 = (successor ω)^[key.1] root := by
        have hd := congrArg (fun k : ArrivalKey ↦ k.2.1) hkey
        exact hd.symm
      rw [hsame]
      have hh := iidLaw_record_reachTest_eq q hq key.2.1.head key.2.1.direction m
        (arrivalReadSites ω root key.1 ∪ extra) ω
        (by rw [hd]; exact hcut.1) (by rw [hd]; exact hcut.2)
      exact (by simpa only [μ, hi, weakerBridgeRecordTest, iidLaw_halfPlaneReaches_east_origin q hq]
        using hh : _ = _).le
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  have hbound := (measure_stoppedTest_bounds μ root (square 0 radius) extra hA
    (measurableSet_weakerBridgeRecordTest m) (lo := 0) (hi := hi) (fun _ ↦ by simp) hrecord).2
  exact hbound.trans (mul_le_mul_of_nonneg_right (measure_mono Set.inter_subset_left) zero_le)

def particleWeakerBridge (radius : ℕ) (extra : Finset Vertex) (m : ℕ) : Set ParticleState :=
  {s | s.1 ∈ stoppedWeakerBridge (⟨0, s.2⟩ : Dart) radius extra m}

theorem measurableSet_particleWeakerBridge (radius : ℕ) (extra : Finset Vertex) (m : ℕ) :
    MeasurableSet (particleWeakerBridge radius extra m) := by
  have he : particleWeakerBridge radius extra m =
      ⋃ d : Direction, Prod.snd ⁻¹' {d} ∩
        Prod.fst ⁻¹' stoppedWeakerBridge (⟨0, d⟩ : Dart) radius extra m := by
    ext s
    simp [particleWeakerBridge]
  rw [he]
  exact MeasurableSet.iUnion fun d ↦ ((measurableSet_singleton d).preimage measurable_snd).inter
    ((measurableSet_stoppedTest _ _ _ (measurableSet_weakerBridgeRecordTest m)).preimage measurable_fst)

theorem particleWeakerBridge_observed {radius large m : ℕ} {extra : Finset Vertex}
    (hextra : extra ⊆ square 0 large) (hspace : radius + 3 + m ≤ large)
    (s t : ParticleState) (hd : s.2 = t.2)
    (h : ∀ y ∈ square 0 large, s.1 y = t.1 y) :
    s ∈ particleWeakerBridge radius extra m ↔ t ∈ particleWeakerBridge radius extra m := by
  have hy : ∀ y ∈ square 0 large, t.1 y = s.1 y := fun y hy ↦ (h y hy).symm
  simp only [particleWeakerBridge, Set.mem_ofPred_eq, hd]
  exact ⟨fun hs ↦ stoppedWeakerBridge_replay (by simp [mem_square]) hextra hspace hs h,
    fun ht ↦ stoppedWeakerBridge_replay (by simp [mem_square]) hextra hspace ht hy⟩

theorem particleLaw_stoppedWeakerBridge_upper (q : ℝ) (hq : 0 < q ∧ q < 1) {radius : ℕ}
    {extra : Finset Vertex} (hextra : extra ⊆ square 0 radius)
    {A : Set ParticleState} (hA : MeasurableSet A)
    (hloc : ∀ s t : ParticleState, s.2 = t.2 → (∀ y ∈ extra, s.1 y = t.1 y) →
      (s ∈ A ↔ t ∈ A)) (m : ℕ) :
    particleLaw q hq (A ∩ particleWeakerBridge radius extra m) ≤ particleLaw q hq A *
      ((ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) ^ 2) * iidLaw q hq (halfPlaneReaches 0 .east m)) := by
  rw [particleLaw_sections q hq (hA.inter (measurableSet_particleWeakerBridge _ _ _)),
    particleLaw_sections q hq hA, mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply Finset.sum_le_sum
  intro d _
  exact iidLaw_stoppedWeakerBridge_upper q hq (root := ⟨0, d⟩)
    (by simp [mem_square]) hextra (hA.preimage (measurable_id.prodMk measurable_const))
    (fun ω ω' h ↦ hloc (ω, d) (ω', d) rfl h) m

theorem particleStoppedBridge_subset_weaker (radius : ℕ) (extra sites : Finset Vertex)
    (f : ParticleState → ℝ) (n r m : ℕ) (hlarge : 4 * (2 * m + 1) ^ 2 < n) :
    particleStoppedBridge radius extra sites f n r ⊆ particleWeakerBridge radius extra m :=
  fun s hs ↦ stoppedBridgeTest_subset_weaker (⟨0, s.2⟩ : Dart) radius extra sites f n r m hlarge hs

/-- The weaker distance test at the smaller radius is known by the larger
record. The two factors come from the fresh measure beyond the larger
record and the weaker test at the smaller radius, respectively. -/
theorem particleLaw_two_stoppedBridge_upper (q : ℝ) (hq : 0 < q ∧ q < 1)
    {small large m n₁ n₂ r₁ r₂ : ℕ}
    (hspace : small + 3 + m ≤ large) (hlength : 4 * (2 * m + 1) ^ 2 < n₁)
    {extra : Finset Vertex} (hextra : extra ⊆ square 0 small)
    (sites : Finset Vertex) {f : ParticleState → ℝ} (hm : Measurable f)
    (hf : ObservesOnly sites f) {A : Set ParticleState} (hA : MeasurableSet A)
    (hloc : ∀ s t : ParticleState, s.2 = t.2 → (∀ y ∈ extra, s.1 y = t.1 y) →
      (s ∈ A ↔ t ∈ A)) :
    let μ := particleLaw q hq
    let B₁ := particleStoppedBridge small extra sites f n₁ r₁
    let B₂ := particleStoppedBridge large extra sites f n₂ r₂
    let b := ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) ^ 2
    μ (A ∩ (B₁ ∩ B₂)) ≤ μ A * ((b * iidLaw q hq (halfPlaneReaches 0 .east m)) *
      (b * iidLaw q hq (halfPlaneConfined 0 .east n₂ r₂))) := by
  intro μ B₁ B₂ b
  let D := particleWeakerBridge small extra m
  let A' := A ∩ D
  have hsub : B₁ ⊆ D := particleStoppedBridge_subset_weaker small extra sites f n₁ r₁ m hlength
  have hA' : MeasurableSet A' := hA.inter (measurableSet_particleWeakerBridge _ _ _)
  have hextra' : extra ⊆ square 0 large := hextra.trans (square_mono 0 (by omega))
  have hA'loc (s t : ParticleState) (hd : s.2 = t.2)
      (h : ∀ y ∈ square 0 large, s.1 y = t.1 y) : s ∈ A' ↔ t ∈ A' :=
    (hloc s t hd (fun y hy ↦ h y (hextra' hy))).and
      (particleWeakerBridge_observed hextra' hspace s t hd h)
  have hB₂ : μ (A' ∩ B₂) ≤ μ A' * (b * iidLaw q hq (halfPlaneConfined 0 .east n₂ r₂)) := by
    change μ (A' ∩ particleStoppedBridge large extra sites f n₂ r₂) ≤ _
    rw [particleStoppedBridge_extra_irrel large extra (square 0 large) sites f n₂ r₂]
    exact (particleLaw_stoppedBridge_bounds q hq (Finset.Subset.refl _) sites hm hf hA' hA'loc n₂ r₂).2
  have hD : μ A' ≤ μ A * (b * iidLaw q hq (halfPlaneReaches 0 .east m)) :=
    particleLaw_stoppedWeakerBridge_upper q hq hextra hA hloc m
  have hsum : μ (A ∩ (B₁ ∩ B₂)) ≤ μ (A' ∩ B₂) := measure_mono fun _ h ↦
    ⟨⟨h.1, hsub h.2.1⟩, h.2.2⟩
  rw [← mul_assoc]
  exact (hsum.trans hB₂).trans (mul_le_mul_of_nonneg_right hD zero_le)

end Lorentz.UniqueRay
