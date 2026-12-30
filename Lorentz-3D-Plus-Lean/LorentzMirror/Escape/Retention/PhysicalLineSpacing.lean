import LorentzMirror.Escape.Retention.IncompletePhysicalLine
import LorentzMirror.Escape.Retention.MarkedLaw
import Mathlib.Data.Finset.Powerset

namespace LorentzMirror.Retention

open scoped ENNReal BigOperators Classical
open MeasureTheory ProbabilityTheory

private def flaggedSite {d : ℕ} (x : Site d) : Set (Site d → Bool × Matching d) :=
  {f | (f x).1 = true}

private theorem flaggedSite_mass {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : Site d) :
    markedEnvironmentLaw d p (flaggedSite x) = ENNReal.ofReal p := by
  let s : Set (Bool × Matching d) := Prod.fst ⁻¹' {true}
  change Measure.infinitePi (fun _ : Site d => markedSiteLaw d p) (Function.eval x ⁻¹' s) = _
  have h := Measure.infinitePi_map_eval (fun _ : Site d => markedSiteLaw d p) x
  have hs : MeasurableSet s := measurable_fst (measurableSet_singleton _)
  rw [← Measure.map_apply (measurable_pi_apply x) hs,h]
  have hm : Measurable (fun m : Matching d => (true,m)) :=
    measurable_const.prodMk measurable_id
  have hpre : (fun m : Matching d => (true,m)) ⁻¹' s = Set.univ := by ext; simp [s]
  have hmap : (Measure.map (fun m : Matching d => (true,m)) (uniformMatching d)) s = 1 := by
    rw [Measure.map_apply hm hs,hpre,measure_univ]
  simpa [s,markedSiteLaw,density_of_mem hp] using congrArg (ENNReal.ofReal p * ·) hmap

private theorem flaggedSites_mass {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {x y : Site d} (hxy : x ≠ y) :
    markedEnvironmentLaw d p (flaggedSite x ∩ flaggedSite y) = (ENNReal.ofReal p)^2 := by
  let s : Set (Bool × Matching d) := Prod.fst ⁻¹' {true}
  have hs : MeasurableSet s := measurable_fst (measurableSet_singleton _)
  have hi : iIndepFun (fun (x : Site d) (ω : Site d → Bool × Matching d) => ω x)
      (markedEnvironmentLaw d p) :=
    iIndepFun_infinitePi (X := fun _ m => m) (fun _ => measurable_id)
  change markedEnvironmentLaw d p ((fun f => f x) ⁻¹' s ∩ (fun f => f y) ⁻¹' s) = _
  rw [(hi.indepFun hxy).measure_inter_preimage_eq_mul s s hs hs]
  exact (congrArg₂ (· * ·) (flaggedSite_mass hp x) (flaggedSite_mass hp y)).trans (pow_two _).symm

/-- The two end windows and all short gaps in a positive physical row. -/
def physicalLineSpacingFailure {d : ℕ} (origin : Site d) (axis : Fin d) (B r : ℕ) :
    Set (Site d → Bool × Matching d) :=
  let pos (i : ℕ) := (lineBond origin (axis,true) i).1
  {f | (∃ i < r, (f (pos i)).1 = true) ∨
    (∃ i < r, (f (pos (B-1-i))).1 = true) ∨
    (∃ i < B, ∃ j < r, i+j+1 < B ∧
      (f (pos i)).1 = true ∧ (f (pos (i+j+1))).1 = true)}

/-- Along a physical row, the probability of a mark within either
end window, or of two marks no more than `r` apart, is at most
`2rp + Brp²`. The two windows can overlap. -/
theorem physicalLine_spacing_failure_le {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (origin : Site d) (axis : Fin d) (B r : ℕ) :
    markedEnvironmentLaw d p (physicalLineSpacingFailure origin axis B r)
      ≤ 2*(r : ℝ≥0∞)*ENNReal.ofReal p + (B : ℝ≥0∞)*r*(ENNReal.ofReal p)^2 := by
  classical
  let pos (i : ℕ) := (lineBond origin (axis,true) i).1
  let μ := markedEnvironmentLaw d p
  let q := ENNReal.ofReal p
  let A := ⋃ i ∈ Finset.range r, flaggedSite (pos i)
  let Z := ⋃ i ∈ Finset.range r, flaggedSite (pos (B-1-i))
  let D (i j : ℕ) := flaggedSite (pos i) ∩ flaggedSite (pos (i+j+1))
  let C := ⋃ i ∈ Finset.range B, ⋃ j ∈ Finset.range r, D i j
  have hpos : Function.Injective pos := by
    intro i j h
    have haxis := congrFun h axis
    simpa [pos,lineBond,Port.displacement] using haxis
  have hA : μ A ≤ r*q := (measure_biUnion_finset_le _ _).trans_eq
    (by simp [μ,flaggedSite_mass hp,q,nsmul_eq_mul])
  have hZ : μ Z ≤ r*q := (measure_biUnion_finset_le _ _).trans_eq
    (by simp [μ,flaggedSite_mass hp,q,nsmul_eq_mul])
  have hD (i j : ℕ) : μ (D i j) = q^2 :=
    flaggedSites_mass hp (fun h => by have := hpos h; omega)
  have hC : μ C ≤ (B : ℝ≥0∞)*r*q^2 := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range r, μ (D i j) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
      _ = _ := by simp [hD,nsmul_eq_mul,mul_assoc]
  have hsub : {f | (∃ i < r, (f (pos i)).1 = true) ∨
      (∃ i < r, (f (pos (B-1-i))).1 = true) ∨
      (∃ i < B, ∃ j < r, i+j+1 < B ∧
        (f (pos i)).1 = true ∧ (f (pos (i+j+1))).1 = true)} ⊆ (A ∪ Z) ∪ C := by
    intro f hf
    obtain ⟨i,hi,h⟩ | ⟨i,hi,h⟩ | ⟨i,hi,j,hj,_,h₁,h₂⟩ := hf
    · exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,h⟩))
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,h⟩))
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,
        Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,h₁,h₂⟩⟩)
  calc
    _ ≤ μ ((A ∪ Z) ∪ C) := measure_mono hsub
    _ ≤ μ A + μ Z + μ C := (measure_union_le _ _).trans (add_le_add (measure_union_le A Z) le_rfl)
    _ ≤ r*q + r*q + (B : ℝ≥0∞)*r*q^2 := add_le_add (add_le_add hA hZ) hC
    _ = _ := by rw [two_mul,add_mul]

/-- Under the physical mark support, an unflagged incomplete row
contributes at least `r` inactive directed arrivals. This deals with
both end intervals, which may contain a boundary port. -/
theorem physicalLine_inactive_of_no_spacing_failure {d : ℕ}
    (f : Site d → Bool × Matching d) (kept : Set (PhysicalBond d)) (hk : kept.Finite)
    (origin : Site d) (axis : Fin d) {B r q : ℕ} (hr : r ≤ B) (hq : q < B)
    (hblank : ∀ x, (f x).1 = false → (f x).2 = Matching.straight d)
    (hspacing : f ∉ physicalLineSpacingFailure origin axis B r)
    (hinactive : ¬Active (fun x => (f x).2) kept (lineBond origin (axis,true) q)) :
    r ≤ ((Finset.range B).filter fun t =>
      ¬Active (fun x => (f x).2) kept (lineBond origin (axis,true) t)).card := by
  classical
  let pos (i : ℕ) := (lineBond origin (axis,true) i).1
  let marks := insert 0 (insert B ((Finset.range B).filter fun i => (f (pos i)).1 = true))
  have hmem {i : ℕ} (hi : i ∈ marks) :
      i = 0 ∨ i = B ∨ (i < B ∧ (f (pos i)).1 = true) := by
    simpa [marks] using hi
  apply incompleteLine_card_ge (fun x => (f x).2) kept hk origin (axis,true) hq marks
    (by simp [marks]) (by simp [marks]) _ _ hinactive
  · intro a ha b hb hab
    by_contra! hshort
    apply hspacing
    change (∃ i < r, (f (pos i)).1 = true) ∨
      (∃ i < r, (f (pos (B-1-i))).1 = true) ∨
      (∃ i < B, ∃ j < r, i+j+1 < B ∧
        (f (pos i)).1 = true ∧ (f (pos (i+j+1))).1 = true)
    obtain h₀ | hB | ⟨haB,ha'⟩ := hmem ha
    · obtain e₀ | eB | ⟨_,hb'⟩ := hmem hb
      · omega
      · omega
      · exact Or.inl ⟨b,by omega,hb'⟩
    · have : b ≤ B := by obtain h | h | ⟨h,_⟩ := hmem hb <;> omega
      omega
    · obtain e₀ | eB | ⟨hbB,hb'⟩ := hmem hb
      · omega
      · refine Or.inr (Or.inl ⟨B-1-a,by omega,?_⟩)
        have he : B-1-(B-1-a) = a := by omega
        rw [he]
        exact ha'
      · refine Or.inr (Or.inr ⟨a,haB,b-a-1,by omega,by omega,ha',?_⟩)
        have he : a+(b-a-1)+1 = b := by omega
        rwa [he]
  · intro t ht hn
    apply hblank
    change (f (pos t)).1 = false
    cases he : (f (pos t)).1 with
    | false => rfl
    | true => exact (hn (by simp [marks,ht,he])).elim

private def spacingPattern {d : ℕ} (B r : ℕ) : Set (ℕ → Bool × Matching d) :=
  {f | (∃ i < r, (f i).1 = true) ∨
    (∃ i < r, (f (B-1-i)).1 = true) ∨
    (∃ i < B, ∃ j < r, i+j+1 < B ∧
      (f i).1 = true ∧ (f (i+j+1)).1 = true)}

private theorem measurableSet_spacingPattern (d B r : ℕ) :
    MeasurableSet (spacingPattern (d := d) B r) := by
  have hm (i : ℕ) : MeasurableSet {f : ℕ → Bool × Matching d | (f i).1 = true} :=
    (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton true)
  have hA : MeasurableSet (⋃ i : Fin r, {f : ℕ → Bool × Matching d | (f i).1 = true}) :=
    MeasurableSet.iUnion fun i => hm i
  have hZ : MeasurableSet (⋃ i : Fin r, {f : ℕ → Bool × Matching d | (f (B-1-i)).1 = true}) :=
    MeasurableSet.iUnion fun i => hm (B-1-i)
  have hP : MeasurableSet (⋃ i : Fin B, ⋃ j : Fin r,
      ⋃ _ : (i : ℕ)+j+1 < B, {f : ℕ → Bool × Matching d | (f i).1 = true} ∩
        {f : ℕ → Bool × Matching d | (f (i+j+1)).1 = true}) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => (hm i).inter (hm (i+j+1))
  convert hA.union (hZ.union hP) using 1
  ext f
  simp only [spacingPattern,Set.mem_ofPred_eq,Set.mem_union,Set.mem_iUnion,Set.mem_inter_iff]
  simp only [Fin.exists_iff,exists_prop]

/-- Spacing failures on distinct parallel physical rows are independent
because the entire marked rows are restrictions to disjoint sites. -/
theorem physicalLine_spacing_indep {d : ℕ} (p : ℝ) (axis : Fin d) (start : ℤ) (B r : ℕ) :
    iIndepSet (fun x : {x : Site d // x axis = start} =>
      physicalLineSpacingFailure x.val axis B r) (markedEnvironmentLaw d p) := by
  classical
  let Row := {x : Site d // x axis = start}
  let μ := markedEnvironmentLaw d p
  haveI : IsProbabilityMeasure μ := by
    unfold μ markedEnvironmentLaw
    infer_instance
  let V := Bool × Matching d
  let ν := markedSiteLaw d p
  let pos (z : Row × ℕ) := (lineBond z.1.val (axis,true) z.2).1
  let X (z : Row × ℕ) (f : Site d → V) := f (pos z)
  have hinj : Function.Injective pos := by
    intro a b h
    apply lineBond_family_injective axis start
    exact Prod.ext h rfl
  have hi : iIndepFun X μ :=
    (iIndepFun_infinitePi (P := fun _ : Site d => ν) (X := fun _ m => m)
      (fun _ => measurable_id)).precomp hinj
  have hX (z : Row × ℕ) : Measurable (X z) := measurable_pi_apply (pos z)
  have hd (z : Row × ℕ) : μ.map (X z) = ν :=
    Measure.infinitePi_map_eval (fun _ : Site d => ν) (pos z)
  have hj : μ.map (fun f z => X z f) = Measure.infinitePi (fun _ : Row × ℕ => ν) := by
    rw [hi.map_fun_eq_infinitePi_map hX]
    simp only [hd]
  let Y (x : Row) (f : Site d → V) (i : ℕ) := X (x,i) f
  have hY (x : Row) : Measurable (Y x) := measurable_pi_iff.mpr fun i => hX (x,i)
  have hc : μ.map (fun f x => Y x f) =
      Measure.infinitePi (fun _ : Row => Measure.infinitePi (fun _ : ℕ => ν)) := by
    calc
      _ = (μ.map (fun f z => X z f)).map (MeasurableEquiv.curry Row ℕ V) := by
        rw [Measure.map_map (MeasurableEquiv.curry Row ℕ V).measurable
          (measurable_pi_iff.mpr hX)]
        rfl
      _ = _ := by rw [hj]; exact Measure.infinitePi_map_curry (fun (_ : Row) (_ : ℕ) => ν)
  have hrow (x : Row) : μ.map (Y x) = Measure.infinitePi (fun _ : ℕ => ν) := by
    rw [← Measure.infinitePi_map_eval (fun _ : Row => Measure.infinitePi (fun _ : ℕ => ν)) x,
      ← hc, Measure.map_map (measurable_pi_apply x) (measurable_pi_iff.mpr hY)]
    rfl
  have hY' : iIndepFun Y μ := (iIndepFun_iff_map_fun_eq_infinitePi_map hY).mpr
    (by rw [hc]; simp only [hrow])
  apply (iIndepSet_iff_meas_biInter (fun i => hY i (measurableSet_spacingPattern d B r))).mpr
  intro s
  exact hY'.measure_inter_preimage_eq_mul s (fun _ _ => measurableSet_spacingPattern d B r)

/-- Binomial union bound for the number of spacing-flagged parallel
rows. Each prescribed set of `a` rows costs the `a`th power of
the actual physical one-row bound. -/
theorem physicalLine_spacing_count_tail {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (axis : Fin d) (start : ℤ) (B r a : ℕ)
    (rows : Finset {x : Site d // x axis = start}) :
    let q := ENNReal.ofReal p
    markedEnvironmentLaw d p {f | a ≤
      (rows.filter fun x => f ∈ physicalLineSpacingFailure x.val axis B r).card}
      ≤ ((rows.card.choose a : ℕ) : ℝ≥0∞) * (2*r*q + (B : ℝ≥0∞)*r*q^2)^a := by
  classical
  intro q
  let μ := markedEnvironmentLaw d p
  let event (x : {x : Site d // x axis = start}) := physicalLineSpacingFailure x.val axis B r
  let allowed := rows.powersetCard a
  let mass := 2*(r : ℝ≥0∞)*q + (B : ℝ≥0∞)*r*q^2
  have hi := physicalLine_spacing_indep p axis start B r
  have hsub : {f | a ≤ (rows.filter fun x => f ∈ event x).card} ⊆
      ⋃ t ∈ allowed, ⋂ x ∈ t, event x := by
    intro f hf
    obtain ⟨t,ht,hcard⟩ := Finset.exists_subset_card_eq hf
    refine Set.mem_iUnion₂.mpr ⟨t,Finset.mem_powersetCard.mpr ⟨ht.trans (Finset.filter_subset _ _),hcard⟩,?_⟩
    exact Set.mem_iInter₂.mpr fun x hx => (Finset.mem_filter.mp (ht hx)).2
  have hmass (t : Finset {x : Site d // x axis = start}) (ht : t ∈ allowed) :
      μ (⋂ x ∈ t, event x) ≤ mass^a := by
    rw [hi.meas_biInter t,← (Finset.mem_powersetCard.mp ht).2]
    have hprod := Finset.prod_le_prod (s := t) (f := fun x => μ (event x))
      (g := fun _ => mass) (fun x _ => physicalLine_spacing_failure_le hp x.val axis B r)
    simpa using hprod
  calc
    _ ≤ μ (⋃ t ∈ allowed, ⋂ x ∈ t, event x) := measure_mono hsub
    _ ≤ ∑ t ∈ allowed, μ (⋂ x ∈ t, event x) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ allowed, mass^a := Finset.sum_le_sum hmass
    _ = _ := by simp [allowed,mass,Finset.card_powersetCard,nsmul_eq_mul]

/-- If at least `2*a` rows of a physical plane are incomplete, then
either `a` rows are flagged for spacing or at least `a*r` distinct
incoming states in that plane and positive direction are inactive. -/
theorem physicalPlane_incomplete_density {d : ℕ} (f : Site d → Bool × Matching d)
    (kept : Set (PhysicalBond d)) (hk : kept.Finite) (axis : Fin d) (start : ℤ)
    (rows : Finset {x : Site d // x axis = start}) (B r a : ℕ) (hr : r ≤ B)
    (hblank : ∀ x, (f x).1 = false → (f x).2 = Matching.straight d) :
    let misses (x : {x : Site d // x axis = start}) := (Finset.range B).filter
      (fun t => ¬Active (fun x => (f x).2) kept (lineBond x.val (axis,true) t))
    let incomplete := rows.filter fun x => (misses x).Nonempty
    let flagged := rows.filter fun x => f ∈ physicalLineSpacingFailure x.val axis B r
    2*a ≤ incomplete.card →
    a ≤ flagged.card ∨
      a*r ≤ (rows.biUnion fun x => (misses x).image (fun t => lineBond x.val (axis,true) t)).card := by
  classical
  intro misses incomplete flagged hI
  by_cases hF : a ≤ flagged.card
  · exact Or.inl hF
  right
  let clean := incomplete \ flagged
  have hclean : a ≤ clean.card := by
    change a ≤ (incomplete \ flagged).card
    have h := Finset.le_card_sdiff flagged incomplete
    omega
  have hrow (x : {x : Site d // x axis = start}) (hx : x ∈ clean) : r ≤ (misses x).card := by
    obtain ⟨hI',hF'⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨_,q,hq⟩ := Finset.mem_filter.mp hI'
    obtain ⟨hB,hn⟩ := Finset.mem_filter.mp hq
    apply physicalLine_inactive_of_no_spacing_failure f kept hk x.val axis hr
      (Finset.mem_range.mp hB) hblank _ hn
    exact fun h => hF' (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hI').1,h⟩)
  have hsum := incompleteLines_card_ge (fun x => (f x).2) kept axis start clean B r hrow
  have hsub : clean ⊆ rows := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  exact ((Nat.mul_le_mul_right r hclean).trans hsum).trans
    (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hsub))

/-- The augmented law gives the straight matching at every unmarked
site, simultaneously. -/
theorem markedEnvironment_blank_ae (d : ℕ) (p : ℝ) :
    ∀ᵐ f ∂markedEnvironmentLaw d p, ∀ x, (f x).1 = false → (f x).2 = Matching.straight d := by
  refine ae_all_iff.mpr fun x => ?_
  rw [ae_iff]
  let bad : Set (Bool × Matching d) := {m | m.1 = false ∧ m.2 ≠ Matching.straight d}
  have hbad : MeasurableSet bad :=
    (measurable_fst (measurableSet_singleton false)).inter
      (measurable_snd (measurableSet_singleton (Matching.straight d)).compl)
  have he : {f : Site d → Bool × Matching d |
      ¬((f x).1 = false → (f x).2 = Matching.straight d)} = Function.eval x ⁻¹' bad := by
    ext f
    simp [bad]
  rw [he,markedEnvironmentLaw]
  rw [← Measure.map_apply (measurable_pi_apply x) hbad, Measure.infinitePi_map_eval]
  have hm : Measurable (fun m : Matching d => (true,m)) :=
    measurable_const.prodMk measurable_id
  have hpre : (fun m : Matching d => (true,m)) ⁻¹' bad = ∅ := by ext; simp [bad]
  have hmzero : (Measure.map (fun m : Matching d => (true,m)) (uniformMatching d)) bad = 0 := by
    rw [Measure.map_apply hm hbad,hpre,measure_empty]
  simp [markedSiteLaw, hmzero, bad]

/-- Quantitative spacing contribution to the incomplete-line test.
If fewer than `a*r` incoming states are inactive on the specified
plane and direction, then `2*a` incomplete lines cost the explicit
binomial spacing bound. -/
theorem physicalPlane_incomplete_without_defect_le {d : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (kept : Set (PhysicalBond d)) (hk : kept.Finite)
    (axis : Fin d) (start : ℤ) (rows : Finset {x : Site d // x axis = start})
    (B r a : ℕ) (hr : r ≤ B) :
    let q := ENNReal.ofReal p
    let misses (f : Site d → Bool × Matching d) (x : {x : Site d // x axis = start}) :=
      (Finset.range B).filter (fun t => ¬Active (fun x => (f x).2) kept
        (lineBond x.val (axis,true) t))
    markedEnvironmentLaw d p {f | 2*a ≤ (rows.filter fun x => (misses f x).Nonempty).card
      ∧ (rows.biUnion fun x => (misses f x).image (fun t => lineBond x.val (axis,true) t)).card < a*r}
      ≤ ((rows.card.choose a : ℕ) : ℝ≥0∞) * (2*r*q + (B : ℝ≥0∞)*r*q^2)^a := by
  classical
  intro q misses
  refine (measure_mono_ae ?_).trans (physicalLine_spacing_count_tail hp axis start B r a rows)
  filter_upwards [markedEnvironment_blank_ae d p] with f hf h
  obtain ⟨hI,hD⟩ := h
  exact (physicalPlane_incomplete_density f kept hk axis start rows B r a hr hf hI).resolve_right hD.not_ge

end LorentzMirror.Retention
