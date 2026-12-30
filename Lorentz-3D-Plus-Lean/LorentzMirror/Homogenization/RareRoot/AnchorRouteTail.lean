import LorentzMirror.Homogenization.RareRoot.AnchorPhysicalRoutes
import LorentzMirror.Homogenization.RareRoot.AnchorWitness
import LorentzMirror.Homogenization.RareRoot.MarkedPalmLaw
import LorentzMirror.Homogenization.MarkedCellMeasurable

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d B b : ℕ} [NeZero B]

abbrev AnchorGeometrySample (b d : ℕ) := (Fin d × ℕ → Fin b) × (Site d → Bool × Matching d)

abbrev anchorGeometryDigits (z : AnchorGeometrySample b d) (i : Fin d) (j : ℕ) := z.1 (i,j)

private theorem measurable_anchorPhase (j : ℕ) :
    Measurable (fun z : AnchorGeometrySample b d => fun i : Fin d => ((anchorGeometryDigits z i j).val : ℤ)) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun h : Fin b => (h.val : ℤ))).comp
      ((measurable_pi_apply (i,j)).comp measurable_fst)

private theorem measurable_anchorAncestor (q : Site d) (j : ℕ) :
    Measurable (fun z : AnchorGeometrySample b d => alignedAncestor (anchorGeometryDigits z) q j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    exact (measurable_of_countable (fun t : Site d × Site d => tileParent b (t.1 + t.2))).comp
      (ih.prodMk (measurable_anchorPhase j))

private theorem measurableSet_anchorGood (L M K h : ℝ) (j : ℕ) (q : Site d) :
    MeasurableSet {z : AnchorGeometrySample b d |
      goodAt (L := fun _ => Site d) (alignedTileChildren (anchorGeometryDigits z))
        (zeroCutMarkedGridBase (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)) j q} := by
  induction j generalizing q with
  | zero =>
    exact measurableSet_markedCellGood L M K h (markedCellTriple B (gridCellCorner B q))
      (gridCellCorner B q) (fun (z : AnchorGeometrySample b d) y => (z.2 y).1)
      (fun z a => Nonreturning (fun y => (z.2 y).2) a)
      (fun x => measurable_fst.comp ((measurable_pi_apply x).comp measurable_snd))
      (fun a => ((measurable_pi_iff.mpr fun y => measurable_snd.comp
        ((measurable_pi_apply y).comp measurable_snd)) :
        Measurable (fun z : AnchorGeometrySample b d => fun y => (z.2 y).2))
        (measurableSet_nonreturning a))
  | succ j ih =>
    let Ω := AnchorGeometrySample b d
    let good (z : Ω) (a : Site d) := goodAt (L := fun _ => Site d)
      (alignedTileChildren (anchorGeometryDigits z))
      (zeroCutMarkedGridBase (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)) j a
    let children (z : Ω) := alignedTileChildren (anchorGeometryDigits z) j q
    have hbad (a : Site d) : MeasurableSet {z : Ω | a ∈ children z ∧ ¬ good z a} := by
      apply MeasurableSet.inter _ (ih a).compl
      exact (measurable_anchorPhase j) (show MeasurableSet
        {p : Site d | a ∈ (physicalChildren b q).image fun y => y-p} from (Set.to_countable _).measurableSet)
    have he : {z : Ω | ((children z).filter fun a => ¬good z a).card ≤ 1} =
        (⋃ a : Site d, ⋃ c : Site d,
          {z | a ∈ children z ∧ ¬good z a} ∩
            ({z | c ∈ children z ∧ ¬good z c} ∩ {z | a ≠ c}))ᶜ := by
      ext z
      simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion,mem_inter_iff,← not_lt,
        Finset.one_lt_card_iff,Finset.mem_filter]
    change MeasurableSet {z : Ω | ((children z).filter fun a => ¬good z a).card ≤ 1}
    rw [he]
    refine (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun c =>
      (hbad a).inter ((hbad c).inter ?_)).compl
    by_cases h : a = c <;> simp [h]

private theorem measurableSet_anchorGoodAtAncestor (L M K h : ℝ) (q : Site d) (k : ℕ) :
    MeasurableSet {z : AnchorGeometrySample b d |
      goodAt (L := fun _ => Site d) (alignedTileChildren (anchorGeometryDigits z))
        (zeroCutMarkedGridBase (B := B) L M K h (fun x => (z.2 x).1) (fun x => (z.2 x).2)) k
          (alignedAncestor (anchorGeometryDigits z) q k)} := by
  let Ω := AnchorGeometrySample b d
  let good (z : Ω) (k : ℕ) (a : Site d) := goodAt (L := fun _ => Site d)
    (alignedTileChildren (anchorGeometryDigits z))
    (zeroCutMarkedGridBase (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)) k a
  change MeasurableSet {z : Ω | good z k (alignedAncestor (anchorGeometryDigits z) q k)}
  have he : {z : Ω | good z k (alignedAncestor (anchorGeometryDigits z) q k)} =
      ⋃ a : Site d, {z | alignedAncestor (anchorGeometryDigits z) q k = a} ∩ {z | good z k a} := by
    ext z
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun hz => ⟨_,rfl,hz⟩,fun ⟨a,ha,hz⟩ => ha.symm ▸ hz⟩
  rw [he]
  exact MeasurableSet.iUnion fun a =>
    ((measurable_anchorAncestor q k) (measurableSet_singleton a)).inter
      (measurableSet_anchorGood (B := B) L M K h k a)

/-- The actual original hierarchy fails the retained-chain test at
some level at or above the requested anchor height. -/
def originalAnchorHeightBad (L M K h : ℝ) (q : Site d) (j : ℕ) :
    Set (AnchorGeometrySample b d) :=
  {z | ¬ ∀ k ≥ j, goodAt (L := fun _ => Site d) (alignedTileChildren (anchorGeometryDigits z))
    (zeroCutMarkedGridBase (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)) k
      (alignedAncestor (anchorGeometryDigits z) q k)}

theorem measurableSet_originalAnchorHeightBad (L M K h : ℝ) (q : Site d) (j : ℕ) :
    MeasurableSet (originalAnchorHeightBad (B := B) (b := b) L M K h q j) := by
  let Ω := AnchorGeometrySample b d
  let good (z : Ω) (k : ℕ) (a : Site d) := goodAt (L := fun _ => Site d)
    (alignedTileChildren (anchorGeometryDigits z))
    (zeroCutMarkedGridBase (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)) k a
  apply MeasurableSet.compl
  change MeasurableSet {z : Ω | ∀ k ≥ j, good z k (alignedAncestor (anchorGeometryDigits z) q k)}
  rw [show {z : Ω | ∀ k ≥ j, good z k (alignedAncestor (anchorGeometryDigits z) q k)} =
      ⋂ k : ℕ, ⋂ (_hk : j ≤ k), {z | good z k (alignedAncestor (anchorGeometryDigits z) q k)} by
    ext z
    simp]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_anchorGoodAtAncestor (B := B) L M K h q k

/-- The original complete-line test at a fixed site is a jointly
measurable matching observation. -/
theorem measurableSet_zeroCutCompleteLineAt (corner x : Site d) :
    MeasurableSet {z : AnchorGeometrySample b d |
      completeLineAtSite (B := B) corner x (Nonreturning (fun y => (z.2 y).2))} := by
  let Ω := AnchorGeometrySample b d
  let ω (z : Ω) : Environment d := fun y => (z.2 y).2
  have hω : Measurable ω := measurable_pi_iff.mpr fun y =>
    measurable_snd.comp ((measurable_pi_apply y).comp measurable_snd)
  change MeasurableSet {z : Ω | completeLineAtSite (B := B) corner x (Nonreturning (ω z))}
  rw [show {z : Ω | completeLineAtSite (B := B) corner x (Nonreturning (ω z))} =
      ⋃ L : CutVolume.CellLine d B, ⋃ i : Fin B, {z | L.site corner i = x} ∩
        ⋂ j : Fin B, ⋂ s : Bool, {z | Nonreturning (ω z) (L.site corner j,L.axis,s)} by
    ext z
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_iInter]
    exact Iff.rfl]
  refine MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun i =>
    MeasurableSet.inter ?_ (MeasurableSet.iInter fun j => MeasurableSet.iInter
      fun side => hω (measurableSet_nonreturning (L.site corner j,L.axis,side)))
  by_cases h : L.site corner i = x <;> simp [h]

/-- Membership of an actual candidate in the finite original anchor
set is jointly measurable in the marks, matching and digit phase. -/
theorem measurableSet_zeroCutAnchorCandidate (hb : 0 < b) (L M K h : ℝ)
    (q x : Site d) (m : ℕ) :
    MeasurableSet {z : AnchorGeometrySample b d |
      x ∈ zeroCutAnchorCandidates (B := B) L M K h (fun y => (z.2 y).1)
        (fun y => (z.2 y).2) (anchorGeometryDigits z) m (alignedAncestor (anchorGeometryDigits z) q m)} := by
  let Ω := AnchorGeometrySample b d
  let base (z : Ω) := zeroCutMarkedGridBase (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
  let good (z : Ω) := goodAt (L := fun _ => Site d) (alignedTileChildren (anchorGeometryDigits z)) (base z)
  let A (r : Site d) (z : Ω) := alignedAncestor (anchorGeometryDigits z) r m
  let G (r : Site d) (z : Ω) := ∀ j ≤ m, good z j (alignedAncestor (anchorGeometryDigits z) r j)
  let line (r : Site d) (z : Ω) :=
    completeLineAtSite (B := B) (gridCellCorner B r) x (Nonreturning (fun y => (z.2 y).2))
  let cell (r : Site d) := CutVolume.cellSites (gridCellCorner B r) B
  rw [show {z : Ω | x ∈ zeroCutAnchorCandidates (B := B) L M K h (fun y => (z.2 y).1)
      (fun y => (z.2 y).2) (anchorGeometryDigits z) m (A q z)} =
      ⋃ r : Site d, {z | A r z = A q z} ∩ ({z | x ∈ cell r} ∩
        ({z | (z.2 x).1 = true} ∩ ({z | line r z} ∩ {z | G r z}))) by
    ext z
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,zeroCutAnchorCandidates,Finset.mem_biUnion,
      Finset.mem_filter,mem_alignedBaseDescendants hb]
    exact Iff.rfl]
  refine MeasurableSet.iUnion fun r => MeasurableSet.inter
    (measurableSet_eq_fun (measurable_anchorAncestor r m) (measurable_anchorAncestor q m))
    (MeasurableSet.inter ?_ (MeasurableSet.inter
      ((measurable_fst.comp ((measurable_pi_apply x).comp measurable_snd)) (measurableSet_singleton true))
      ((measurableSet_zeroCutCompleteLineAt (B := B) (b := b) (gridCellCorner B r) x).inter ?_)))
  · by_cases hx : x ∈ cell r <;> simp [hx]
  · rw [show {z : Ω | G r z} = ⋂ j : ℕ, ⋂ (_ : j ≤ m),
      {z | good z j (alignedAncestor (anchorGeometryDigits z) r j)} by ext z; simp [G]]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_anchorGoodAtAncestor (B := B) L M K h r j

/-- The true lexicographic original anchor has measurable fibers
jointly in the mark, matching and digit sample. -/
theorem measurableSet_zeroCutAnchor_some (hb : 0 < b) (L M K h : ℝ) (q x : Site d) (m : ℕ) :
    MeasurableSet {z : AnchorGeometrySample b d |
      zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
        (anchorGeometryDigits z) q = some (m,x)} := by
  let Ω := AnchorGeometrySample b d
  let E (k : ℕ) := originalAnchorHeightBad (B := B) (b := b) L M K h q k
  let A (y : Site d) : Set Ω := {z |
    y ∈ zeroCutAnchorCandidates (B := B) L M K h (fun a => (z.2 a).1) (fun a => (z.2 a).2)
      (anchorGeometryDigits z) m (alignedAncestor (anchorGeometryDigits z) q m)}
  let D (y : Site d) := toLex (y - gridCellCorner B q)
  have hE (k : ℕ) : MeasurableSet (E k) := measurableSet_originalAnchorHeightBad L M K h q k
  have hA (y : Site d) : MeasurableSet (A y) := measurableSet_zeroCutAnchorCandidate hb L M K h q y m
  rw [show {z : Ω | zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
      (anchorGeometryDigits z) q = some (m,x)} =
    (E m)ᶜ ∩ ((⋂ k : ℕ, ⋂ (_hk : k < m), E k) ∩
      (A x ∩ ⋂ y : Site d, (A y)ᶜ ∪ {z | D x ≤ D y})) by
    ext z
    have he := zeroCutAnchor_some_iff_minimal (B := B) L M K h (fun y => (z.2 y).1)
      (fun y => (z.2 y).2) (anchorGeometryDigits z) q m x
    dsimp only at he
    rw [mem_ofPred_eq,he]
    simp only [E,A,D,mem_inter_iff,mem_compl_iff,mem_iInter,mem_union,mem_ofPred_eq,
      originalAnchorHeightBad,not_not]
    constructor
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      refine ⟨not_not.mpr h₁,h₂,h₃,fun y => ?_⟩
      by_cases hy : z ∈ A y
      · exact Or.inr (h₄ y hy)
      · exact Or.inl hy
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      refine ⟨not_not.mp h₁,h₂,h₃,fun y hy => ?_⟩
      exact (h₄ y).resolve_left (fun hh => hh hy)]
  refine (hE m).compl.inter ((MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hE k).inter
    ((hA x).inter (MeasurableSet.iInter fun y => (hA y).compl.union ?_)))
  by_cases hy : D x ≤ D y <;> simp [hy]

/-- Membership in the actual original infinite retained core is a
jointly measurable geometric observation in the Palm sample. -/
theorem measurableSet_originalAnchorCore (L M K h : ℝ) (x : Site d) :
    MeasurableSet {z : AnchorGeometrySample b d |
      x ∈ zeroCutMarkedGridCore (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
        (anchorGeometryDigits z)} := by
  have hm : Measurable (fun z : AnchorGeometrySample b d => (z.2 x).1) :=
    measurable_fst.comp ((measurable_pi_apply x).comp measurable_snd)
  let Ω := AnchorGeometrySample b d
  let A : Set Ω := {z | (z.2 x).1 = true}
  let P := originalAnchorHeightBad (B := B) (b := b) L M K h (gridCellIndex B x) 0
  let E : Set Ω := {z | completeLineAtSite (B := B) (gridCellCorner B (gridCellIndex B x)) x
        (Nonreturning (fun y => (z.2 y).2))}
  have he : {z : Ω | x ∈ zeroCutMarkedGridCore (B := B) L M K h (fun y => (z.2 y).1)
      (fun y => (z.2 y).2) (anchorGeometryDigits z)} = A ∩ (Pᶜ ∩ E) := by
    ext z
    simp only [zeroCutMarkedGridCore,A,P,E,originalAnchorHeightBad,mem_ofPred_eq,
      mem_inter_iff,mem_compl_iff,not_not,Nat.zero_le,true_implies]
    constructor
    · exact fun ⟨h₀,h₁,h₂⟩ => ⟨h₀,not_not.mpr h₁,h₂⟩
    · exact fun ⟨h₀,h₁,h₂⟩ => ⟨h₀,not_not.mp h₁,h₂⟩
  rw [he]
  exact (hm (measurableSet_singleton true)).inter
    ((measurableSet_originalAnchorHeightBad L M K h (gridCellIndex B x) 0).compl.inter
      (measurableSet_zeroCutCompleteLineAt (B := B) _ _))

/-- The original cut-free retained-chain tail, with the actual
random grid phases integrated out. -/
theorem originalAnchorHeightBad_le (hb : 1 < b) (L K M : ℕ) (h p : ℝ)
    (q : Site d) (j : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (originalAnchorHeightBad (B := B) L M K h q j) ≤ 4*r^(2^j) := by
  let γ := gridDigitLaw b d
  haveI : NeZero b := ⟨by omega⟩
  haveI : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  haveI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let F := originalAnchorHeightBad (B := B) (b := b) L M K h q j
  change (γ.prod (markedEnvironmentLaw d p)) F ≤ _
  rw [Measure.prod_apply (measurableSet_originalAnchorHeightBad L M K h q j)]
  calc
    _ ≤ ∫⁻ _ , (4*r^(2^j)) ∂γ := by
      apply lintegral_mono_ae
      filter_upwards [digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)] with digits hd
      exact zeroCutAlignedAncestor_tail_le (Nat.zero_lt_of_lt hb) L K M h p
        (fun i k => digits (i,k)) q j hd r hr w
    _ = 4*r^(2^j) := by simp

/-- The two endpoint anchor heights have a common original retained
scale by level j, outside a doubly exponential tail under the true
escaping double-source law. -/
theorem escapingDoubleSource_anchorPairHeightBad_le [NeZero b]
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (q q' : Site d) (j : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    cond (rootedSignedLaw b d p rate)
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource a rank)
      {s | (s.1.1,s.1.2.1) ∈ originalAnchorHeightBad (B := B) L M K h q j ∪
        originalAnchorHeightBad (B := B) L M K h q' j} ≤
      (environmentLaw d p {ω | Nonreturning ω a})⁻¹ * (8*r^(2^j)) := by
  have hq := measurableSet_originalAnchorHeightBad (B := B) (b := b) L M K h q j
  have hq' := measurableSet_originalAnchorHeightBad (B := B) (b := b) L M K h q' j
  refine (rootedEscapingDoubleSource_marked_le p rate hpos a rank hp _ (hq.union hq')).trans
    (mul_le_mul' le_rfl ?_)
  calc
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ (4*r^(2^j)) + (4*r^(2^j)) := add_le_add
      (originalAnchorHeightBad_le hb L K M h p q j r hr w)
      (originalAnchorHeightBad_le hb L K M h p q' j r hr w)
    _ = 8*r^(2^j) := by rw [← add_mul]; norm_num

/-- A physical comparison window charges an exceptional pair only
once per listed positive grid link. This uses no independence of
anchor observations. -/
theorem escapingDoubleSource_anchorWindowHeightBad_le [NeZero b]
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (links : Finset (Site d × Fin d)) (j : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    cond (rootedSignedLaw b d p rate)
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource a rank)
      (⋃ e ∈ links, {s | (s.1.1,s.1.2.1) ∈
        originalAnchorHeightBad (B := B) L M K h e.1 j ∪
          originalAnchorHeightBad (B := B) L M K h (e.1 + Port.displacement (e.2,true)) j}) ≤
      (links.card : ℝ≥0∞) *
        ((environmentLaw d p {ω | Nonreturning ω a})⁻¹ * (8*r^(2^j))) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun e _ => escapingDoubleSource_anchorPairHeightBad_le hb L K M h p
    rate hpos a rank hp e.1 (e.1 + Port.displacement (e.2,true)) j r hr w

/-- Outside the actual pair-height event, the original selected
anchors are connected in any uncut volume containing the deterministic
radius-`2*b^j` base-cell window. -/
theorem originalAnchorHeightGood_nearby_route {n : ℕ} (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (q : Site (n+3)) (i : Fin (n+3)) (j : ℕ) (z : AnchorGeometrySample b (n+3))
    (V : CutVolume (n+3)) (hcut : ∀ a : PhysicalBond (n+3), V.cut a = false)
    (corners : Finset (Site (n+3)))
    (hcell : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (hrooms : ∀ y, cellWithin (2*b^j) y q → gridCellCorner B y ∈ corners)
    (hstraight : ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight (n+3)) :
    let q' := q + Port.displacement (i,true)
    let anchor := zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1)
      (fun y => (z.2 y).2) (anchorGeometryDigits z)
    z ∉ originalAnchorHeightBad (B := B) L M K h q j ∪
      originalAnchorHeightBad (B := B) L M K h q' j →
    ∃ m₁ ≤ j, ∃ m₂ ≤ j, ∃ a₁ a₂, anchor q = some (m₁,a₁) ∧
      anchor q' = some (m₂,a₂) ∧
      Relation.ReflTransGen
        (coreJumpSites V (fun y => (z.2 y).2) (V.retainedCore (fun y => (z.2 y).2)
          (fun y => (z.2 y).1) corners hcell)) a₁ a₂ := by
  intro q' anchor hgood
  let mark (y : Site (n+3)) := (z.2 y).1
  let ω (y : Site (n+3)) := (z.2 y).2
  let digits := anchorGeometryDigits z
  let base := zeroCutMarkedGridBase (B := B) L M K h mark ω
  let good := goodAt (L := fun _ => Site (n+3)) (alignedTileChildren digits) base
  have chains (u : Site (n+3)) (hu : z ∉ originalAnchorHeightBad (B := B) L M K h u j) :
      ∃ m ≤ j, ∃ a, anchor u = some (m,a) := by
    have hu' : ∀ k ≥ j, good k (alignedAncestor digits u k) := by
      exact not_not.mp hu
    have he : ∃ m, ∀ k ≥ m, good k (alignedAncestor digits u k) := ⟨j,hu'⟩
    have hb' : 0 < b := by omega
    have hn : 2 ≤ b^(n+3) := by
      rw [pow_add]
      have h₀ : 0 < b^n := Nat.pow_pos hb'
      have h₁ : 2 ≤ b^3 := by
        have he := Nat.pow_le_pow_left (show 3 ≤ b from hb) 3
        norm_num at he
        omega
      exact h₁.trans (by simpa using Nat.mul_le_mul_right (b^3) h₀)
    have hne : (0 : Fin (n+3)) ≠ 1 := by simp
    obtain ⟨m,a,ha,hm,_⟩ := zeroCutAnchor_exists (B := B) L M K h mark ω digits hb' hn
      0 1 hne hsize hpos u he
    exact ⟨m,hm ▸ Nat.find_min' he hu',a,ha⟩
  obtain ⟨m₁,hm₁,a₁,ha₁⟩ := chains q fun hh => hgood (Or.inl hh)
  obtain ⟨m₂,hm₂,a₂,ha₂⟩ := chains q' fun hh => hgood (Or.inr hh)
  obtain ⟨hq,hc₁⟩ := zeroCutAnchor_some_retained (B := B) L M K h mark ω digits q m₁ a₁ ha₁
  obtain ⟨hq',hc₂⟩ := zeroCutAnchor_some_retained (B := B) L M K h mark ω digits q' m₂ a₂ ha₂
  refine ⟨m₁,hm₁,m₂,hm₂,a₁,a₂,ha₁,ha₂,?_⟩
  apply zeroCutAnchor_nearby_coreJumpReachable hb L M K h hcap hsize hpos mark ω hstraight
    digits q i m₁ m₂ a₁ a₂ V hcut corners hcell hq hq' hc₁ hc₂
  intro y hy
  obtain ⟨hregion,_⟩ := zeroCutAnchor_nearby_cell_path hb L K M h mark ω digits q i m₁ m₂ a₁ a₂
    hq hq' hc₁ hc₂
  have hnear := (hregion y hy).2
  apply hrooms
  intro d
  refine (hnear d).trans ?_
  exact_mod_cast (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by omega : 0 < b) (max_le hm₁ hm₂)))

end LorentzMirror.Homogenization
