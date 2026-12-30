module

public import Lorentz.UniqueRay.EnclosureMass

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory Function
open scoped Classical

/-- One counted orientation and start for each finite physical circuit.
The injective code orders the directed darts once for all configurations. -/
def CircuitRepresentative (code : Dart ↪ ℕ) (ω : Config) (d : Dart) : Prop :=
  Periodic ω d ∧ ∀ other : Dart, SameRay ω d other → code d ≤ code other

theorem measurableSet_circuitRepresentative (code : Dart ↪ ℕ) (d : Dart) :
    MeasurableSet {ω : Config | CircuitRepresentative code ω d} := by
  have he : {ω : Config | CircuitRepresentative code ω d} =
      {ω | Periodic ω d} ∩ ⋂ other : Dart,
        ({ω | SameRay ω d other}ᶜ ∪ {ω | code d ≤ code other}) := by
    ext ω
    simp [CircuitRepresentative, ← imp_iff_not_or]
  rw [he]
  refine (measurableSet_periodic _).inter (MeasurableSet.iInter fun other ↦ ?_)
  exact (measurableSet_sameRay _ _).compl.union
    (by by_cases h : code d ≤ code other <;> simp [h])

theorem CircuitRepresentative.eq_of_sameRay {code : Dart ↪ ℕ} {ω : Config} {d e : Dart}
    (hd : CircuitRepresentative code ω d) (he : CircuitRepresentative code ω e)
    (h : SameRay ω d e) : d = e :=
  code.injective (le_antisymm (hd.2 e h) (he.2 d h.symm))

theorem measurable_minimalPeriod (d : Dart) :
    Measurable fun ω : Config ↦ minimalPeriod (successor ω) d := by
  apply measurable_to_countable'
  intro n
  change MeasurableSet {ω : Config | minimalPeriod (successor ω) d = n}
  cases n with
  | zero =>
    have he : {ω : Config | minimalPeriod (successor ω) d = 0} =
        {ω | Periodic ω d}ᶜ := by
      ext ω
      exact minimalPeriod_eq_zero_iff_notMem_periodicPts
    rw [he]
    exact (measurableSet_periodic _).compl
  | succ n =>
    have he : {ω : Config | minimalPeriod (successor ω) d = n + 1} =
        {ω | (successor ω)^[n + 1] d = d} ∩
          ⋂ j : ℕ, {ω | (0 < j ∧ j < n + 1) → (successor ω)^[j] d ≠ d} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        refine ⟨h ▸ isPeriodicPt_minimalPeriod (successor ω) d, fun j hj hp ↦ ?_⟩
        exact hj.2.not_ge (h ▸ (IsPeriodicPt.minimalPeriod_le hj.1 hp))
      · rintro ⟨hclose, hleast⟩
        have hpp : IsPeriodicPt (successor ω) (n + 1) d := hclose
        have hp := hpp.minimalPeriod_pos (Nat.succ_pos n)
        have hle := hpp.minimalPeriod_le (Nat.succ_pos n)
        exact hle.antisymm (le_of_not_gt fun hlt ↦ hleast _ ⟨hp, hlt⟩
          (isPeriodicPt_minimalPeriod (successor ω) d))
    rw [he]
    refine (measurableSet_eq_fun (measurable_forwardOrbit d (n + 1)) measurable_const).inter
      (MeasurableSet.iInter fun j ↦ ?_)
    by_cases h : 0 < j ∧ j < n + 1
    · have hj : {ω : Config | (0 < j ∧ j < n + 1) → (successor ω)^[j] d ≠ d} =
          {ω : Config | (successor ω)^[j] d = d}ᶜ := by
        ext ω
        exact ⟨fun hc ↦ hc h, fun hc _ ↦ hc⟩
      rw [hj]
      exact (measurableSet_eq_fun (measurable_forwardOrbit d j) measurable_const).compl
    · have hj : {ω : Config | (0 < j ∧ j < n + 1) → (successor ω)^[j] d ≠ d} =
          Set.univ := by
        ext ω
        exact iff_true_intro (fun hc ↦ (h hc).elim)
      rw [hj]
      exact MeasurableSet.univ

/-- The parity contribution of one physical finite circuit, indexed by
its representative dart. Nonrepresentatives contribute zero. -/
noncomputable def physicalCircuitIndex (code : Dart ↪ ℕ) (ω : Config) (d : Dart)
    (f : Vertex) : ZMod 2 :=
  if CircuitRepresentative code ω d then
    eastRayIndex (orbitWalk ω d 0 (minimalPeriod (successor ω) d)) f
  else 0

theorem measurable_eastRayIndex_orbitWalk (e : Dart) (start : ℤ) (n : ℕ) (f : Vertex) :
    Measurable fun ω : Config ↦ eastRayIndex (orbitWalk ω e start n) f := by
  let : MeasurableSpace (List Dart) := ⊤
  let : MeasurableSingletonClass (List Dart) := ⟨fun _ ↦ trivial⟩
  have hw : Measurable fun ω : Config ↦ orbitWalk ω e start n := by
    unfold orbitWalk
    induction List.range n with
    | nil => exact measurable_const
    | cons j rest ih =>
      exact (measurable_of_countable (fun p : Dart × List Dart ↦ p.1 :: p.2)).comp
        ((measurable_orbit e (start + j)).prodMk ih)
  exact (measurable_of_countable (fun ds : List Dart ↦ eastRayIndex ds f)).comp hw

theorem measurable_physicalCircuitIndex (code : Dart ↪ ℕ) (d : Dart) (f : Vertex) :
    Measurable fun ω : Config ↦ physicalCircuitIndex code ω d f := by
  refine Measurable.ite (measurableSet_circuitRepresentative code d) ?_ measurable_const
  have hu : Measurable fun p : Config × ℕ ↦ eastRayIndex (orbitWalk p.1 d 0 p.2) f :=
    measurable_from_prod_countable_left fun n ↦ measurable_eastRayIndex_orbitWalk d 0 n f
  exact hu.comp (measurable_id.prodMk (measurable_minimalPeriod d))

/-- When the remote enclosure event fails at some radius, only finitely
many actual physical circuits can have odd index at the face. -/
theorem finite_support_physicalCircuitIndex (code : Dart ↪ ℕ) (ω : Config) (f : Vertex)
    (h : ω ∉ ⋂ r : ℕ, RemoteOddCircuit f r) :
    (Function.support fun d ↦ physicalCircuitIndex code ω d f).Finite := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ω ∉ RemoteOddCircuit f r := by
    by_contra! hnot
    exact h (Set.mem_iInter.mpr hnot)
  let S := {d | physicalCircuitIndex code ω d f ≠ 0}
  have hcontact (d : S) : ∃ e : Dart, e.tail ∈ square 0 r ∧ SameRay ω d e := by
    let n := minimalPeriod (successor ω) (d : Dart)
    have hrep : CircuitRepresentative code ω d := by
      by_contra hnot
      exact d.property (by simp [physicalCircuitIndex, hnot])
    have hOdd : eastRayIndex (orbitWalk ω d 0 n) f ≠ 0 := by
      have hd := d.property
      change physicalCircuitIndex code ω d f ≠ 0 at hd
      simpa only [physicalCircuitIndex, hrep, ite_true, n] using hd
    have hclose : orbit ω d (n : ℤ) = d := by
      rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]
      exact isPeriodicPt_minimalPeriod _ _
    have hhit : ¬ Disjoint (walkVertices (orbitWalk ω d 0 n)) (square 0 r) :=
      fun hd ↦ hr ⟨d, n, hclose, hd, hOdd⟩
    obtain ⟨x, hx, hs⟩ := Finset.not_disjoint_iff.mp hhit
    obtain ⟨j, _, _, htail⟩ :=
      (mem_orbitWalk_vertices_iff (ω := ω) (e := d) (start := 0) (n := n)
        (minimalPeriod_pos_iff_mem_periodicPts.mpr hrep.1)).mp hx
    exact ⟨orbit ω d j, htail ▸ hs, j, Or.inl rfl⟩
  choose e he using hcontact
  have hinj : Injective e := by
    intro d₁ d₂ heq
    apply Subtype.ext
    have hrep (d : S) : CircuitRepresentative code ω d := by
      by_contra hnot
      exact d.property (by simp [physicalCircuitIndex, hnot])
    exact (hrep d₁).eq_of_sameRay (hrep d₂)
      ((he d₁).2.trans (heq.symm ▸ (he d₂).2.symm))
  have hsub : Set.range e ⊆ {e : Dart | e.tail ∈ square 0 r} := by
    rintro _ ⟨d, rfl⟩
    exact (he d).1
  let : Finite (Set.range e) := ((finite_darts_of_tails (square 0 r)).subset hsub).to_subtype
  let : Finite S := Finite.of_injective (fun d : S ↦ (⟨e d, d, rfl⟩ : Set.range e))
    (fun _ _ hEq ↦ hinj (congrArg Subtype.val hEq))
  exact Set.toFinite S

/-- A disjoint family of closed omitted intervals on an actual surviving
orbit has finite odd-index support, once remote odd intervals are absent.
The half-open time intervals allow two consecutive gaps to share endpoints. -/
theorem finite_support_omittedIntervalIndex {ι : Type*} {ω : Config} {e : Dart}
    (he : ¬ Periodic ω e) (f : Vertex) (start : ι → ℤ) (length : ι → ℕ)
    (hclose : ∀ i, (orbit ω e (start i)).tail =
      (orbit ω e (start i + (length i : ℤ))).tail)
    (hdis : Pairwise fun i j ↦ Disjoint
      (Set.Ico (start i) (start i + (length i : ℤ)))
      (Set.Ico (start j) (start j + (length j : ℤ))))
    (hremote : ω ∉ ⋂ r : ℕ, RemoteOddInterval e f r) :
    (Function.support fun i ↦ eastRayIndex (orbitWalk ω e (start i) (length i)) f).Finite := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ω ∉ RemoteOddInterval e f r := by
    by_contra! hnot
    exact hremote (Set.mem_iInter.mpr hnot)
  let S := {i | eastRayIndex (orbitWalk ω e (start i) (length i)) f ≠ 0}
  have hvis (i : S) : ∃ j ∈ Set.Ico (start i) (start i + (length i : ℤ)),
      (orbit ω e j).tail ∈ square 0 r := by
    have hi := i.property
    change eastRayIndex (orbitWalk ω e (start i) (length i)) f ≠ 0 at hi
    have hpos : 0 < length i := by
      by_contra! hn
      have hz : length i = 0 := by omega
      exact hi (by simp [hz, eastRayIndex, orbitWalk])
    have hhit : ¬ Disjoint (walkVertices (orbitWalk ω e (start i) (length i))) (square 0 r) :=
      fun hd ↦ hr ⟨he, start i, length i, hclose i, hd, hi⟩
    obtain ⟨x, hx, hs⟩ := Finset.not_disjoint_iff.mp hhit
    obtain ⟨j, hj₀, hj₁, hjx⟩ := (mem_orbitWalk_vertices_iff hpos).mp hx
    by_cases hEnd : j = start i + (length i : ℤ)
    · have htail : (orbit ω e (start i)).tail = x := (hclose i).trans (hEnd ▸ hjx)
      exact ⟨start i, ⟨le_rfl, by omega⟩, htail ▸ hs⟩
    · exact ⟨j, ⟨hj₀, lt_of_le_of_ne hj₁ hEnd⟩, hjx ▸ hs⟩
  choose time htime hsq using hvis
  have hinj : Injective time := by
    intro i j heq
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hdis hne) (htime i) (heq.symm ▸ htime j)
  have hs := finite_orbit_visits he (square 0 r)
  let : Finite {j : ℤ | (orbit ω e j).tail ∈ square 0 r} := hs.to_subtype
  let : Finite S := Finite.of_injective
    (fun i : S ↦ (⟨time i, hsq i⟩ : {j : ℤ | (orbit ω e j).tail ∈ square 0 r}))
    (fun _ _ hEq ↦ hinj (congrArg Subtype.val hEq))
  exact Set.toFinite S


/-- Parity of the omitted interval between successive retained past
darts. Consecutive original times give the empty interval. -/
def pastOmittedIndex (e : Dart) (path : ℕ → ℤ) (ω : Config) (f : Vertex) (j : ℕ) : ZMod 2 :=
  let first := path (j + 1) + 1
  eastRayIndex (orbitWalk ω e first (path j - first).toNat) f

theorem measurable_pastOmittedIndex (e : Dart) (path : ℕ → Config → ℤ)
    (hp : ∀ n, Measurable (path n)) (f : Vertex) (j : ℕ) :
    Measurable fun ω ↦ pastOmittedIndex e (fun n ↦ path n ω) ω f j := by
  have hu : Measurable fun p : Config × (ℤ × ℕ) ↦
      eastRayIndex (orbitWalk p.1 e p.2.1 p.2.2) f :=
    measurable_from_prod_countable_left fun p ↦
      measurable_eastRayIndex_orbitWalk e p.1 p.2 f
  have hs : Measurable fun ω ↦ path (j + 1) ω + 1 := (hp _).add_const _
  have hl : Measurable fun ω ↦ (path j ω - (path (j + 1) ω + 1)).toNat :=
    (measurable_of_countable Int.toNat).comp ((hp j).sub hs)
  exact hu.comp (measurable_id.prodMk (hs.prodMk hl))

theorem finite_support_pastOmittedIndex {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (path : ℕ → ℤ) (hp : ∀ j, PastStep ω e (path j) (path (j + 1))) (f : Vertex)
    (hremote : ω ∉ ⋂ r : ℕ, RemoteOddInterval e f r) :
    (Function.support (pastOmittedIndex e path ω f)).Finite := by
  let start (j : ℕ) := path (j + 1) + 1
  let length (j : ℕ) := (path j - start j).toNat
  have hend (j : ℕ) : start j + (length j : ℤ) = path j := by
    have hlt := (hp j).lt
    dsimp [start, length]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  apply finite_support_omittedIntervalIndex he f start length _ _ hremote
  · intro j
    rw [hend]
    rcases hp j with hj | ⟨k, _, hk, hj⟩
    · have heq : start j = path j := by dsimp [start]; omega
      rw [heq]
    · have heq : start j = k := by dsimp [start]; omega
      rw [heq]
      exact hk
  · have hdec : StrictAnti path := strictAnti_nat_of_succ_lt fun j ↦ (hp j).lt
    intro i j hij
    rw [hend, hend]
    apply Set.disjoint_left.mpr
    intro k hk₁ hk₂
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle := hdec.antitone (show i + 1 ≤ j by omega)
      change start i ≤ k ∧ k < path i at hk₁
      change start j ≤ k ∧ k < path j at hk₂
      dsimp [start] at hk₁
      omega
    · have hle := hdec.antitone (show j + 1 ≤ i by omega)
      change start i ≤ k ∧ k < path i at hk₁
      change start j ≤ k ∧ k < path j at hk₂
      dsimp [start] at hk₂
      omega


/-- A countable parity family has a measurable finite sum. On the
measurable event of infinite support, the finite sum defaults to zero. -/
theorem measurable_finsum_parity {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (bit : ι → α → ZMod 2) (hbit : ∀ i, Measurable (bit i)) :
    Measurable fun a ↦ ∑ᶠ i, bit i a := by
  classical
  let E (s : Finset ι) : Set α := {a | ∀ i ∉ s, bit i a = 0}
  have hE (s : Finset ι) : MeasurableSet (E s) := by
    have he : E s = ⋂ i : ι, ⋂ (_ : i ∉ s), {a | bit i a = 0} := by
      ext a
      simp [E]
    rw [he]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_eq_fun (hbit i) measurable_const
  let F : Set α := ⋃ s : Finset ι, E s
  have hF : MeasurableSet F := MeasurableSet.iUnion hE
  have hfinite (a : α) : a ∈ F ↔ (Function.support fun i ↦ bit i a).Finite := by
    constructor
    · intro ha
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ha
      exact s.finite_toSet.subset fun i hi ↦ by
        by_contra hnot
        exact hi (hs i hnot)
    · intro hf
      exact Set.mem_iUnion.mpr ⟨hf.toFinset, fun i hi ↦ by
        by_contra hn
        exact hi (hf.mem_toFinset.mpr hn)⟩
  apply measurable_to_countable'
  intro k
  change MeasurableSet {a | (∑ᶠ i, bit i a) = k}
  have he : {a | (∑ᶠ i, bit i a) = k} =
      (⋃ s : Finset ι, E s ∩ {a | (∑ i ∈ s, bit i a) = k}) ∪ (Fᶜ ∩ {a : α | 0 = k}) := by
    ext a
    have hsum (s : Finset ι) (hs : a ∈ E s) :
        (∑ᶠ i, bit i a) = ∑ i ∈ s, bit i a :=
      finsum_eq_sum_of_support_subset _ (fun i hi ↦ by
        by_contra hn
        exact hi (hs i hn))
    constructor
    · intro ha
      by_cases hf : a ∈ F
      · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hf
        exact Or.inl (Set.mem_iUnion.mpr ⟨s, hs, (hsum s hs).symm.trans ha⟩)
      · have hz : (∑ᶠ i, bit i a) = 0 :=
          finsum_of_infinite_support ((hfinite a).not.mp hf)
        exact Or.inr ⟨hf, hz.symm.trans ha⟩
    · rintro (ha | ⟨ha, hk⟩)
      · obtain ⟨s, hs, hk⟩ := Set.mem_iUnion.mp ha
        exact (hsum s hs).trans hk
      · exact (finsum_of_infinite_support ((hfinite a).not.mp ha)).trans hk
  rw [he]
  have hk : MeasurableSet {a : α | 0 = k} := by
    by_cases h : 0 = k <;> simp [h]
  refine (MeasurableSet.iUnion fun s ↦ (hE s).inter ?_).union (hF.compl.inter hk)
  exact measurableSet_eq_fun (Finset.measurable_sum s fun i _ ↦ hbit i) measurable_const

/-- The particle sign for any countable family of measured contour indices
and a measured crossing correction. The left-face checkerboard factor,
crossing parity, and sum of contour indices are combined here. -/
noncomputable def measuredContourSign {α ι : Type*} (face : α → Vertex)
    (cross : α → ZMod 2) (index : ι → α → ZMod 2) (a : α) : ℝ :=
  checkerboard (face a) * paritySign (cross a + ∑ᶠ i, index i a)

theorem measurable_measuredContourSign {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (face : α → Vertex) (cross : α → ZMod 2) (index : ι → α → ZMod 2)
    (hf : Measurable face) (hc : Measurable cross) (hi : ∀ i, Measurable (index i)) :
    Measurable (measuredContourSign face cross index) :=
  ((measurable_of_countable checkerboard).comp hf).mul
    ((measurable_of_countable paritySign).comp (hc.add (measurable_finsum_parity index hi)))

end Lorentz.UniqueRay
