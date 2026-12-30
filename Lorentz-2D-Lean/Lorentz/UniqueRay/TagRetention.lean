module

public import Lorentz.UniqueRay.Flags
public import Lorentz.UniqueRay.SparseStack

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped ENNReal ProbabilityTheory

/-- The random flag set inside a prescribed finite window. -/
def flagsIn (sites : Finset Vertex) (ω : FlaggedConfig) : Finset Vertex :=
  sites.filter fun x ↦ (ω x).2 = true

/-- For a fixed pattern and fixed shared contacts on the retained past
stack, survival of the mark forces every such flag off. This bounds the
measure inside that physical cylinder by the product penalty. -/
theorem flaggedLaw_surviving_mark_le (q rate : ℝ) (sites read : Finset Vertex)
    (hread : read ⊆ sites) (pattern : Config)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal)
    (past future : List Visit) (mark : Visit) (hmark : mark ∉ future)
    {E : Set FlaggedConfig}
    (hphysical : ∀ ω ∈ E, ∀ x ∈ read, (ω x).1 = pattern x)
    (hfuture : ∀ x ∈ read, ∃ b ∈ future, b.2 = x)
    (hpast : ∀ ω ∈ E, ∃ older,
      Surgery.eraseFrom (flagKey (flagsIn sites ω)) [] past = mark :: older ∧
      ∀ x ∈ read, ∃ a ∈ older, a.2 = x)
    (hsurvives : ∀ ω ∈ E, mark ∈ sparseErase (flagsIn sites ω) (past ++ future)) :
    (flaggedLaw q rate sites hq hrate hsmall).real E ≤
      (1 - rate / 3) ^ read.card * (iidLaw q hq).real (patternCylinder read pattern) := by
  let : IsProbabilityMeasure (flaggedLaw q rate sites hq hrate hsmall) := by
    unfold flaggedLaw
    infer_instance
  have hsub : E ⊆ Set.pi (↑read : Set Vertex) (fun x ↦ {(pattern x, false)}) := by
    intro ω hω x hx
    obtain ⟨older, hstack, hcontacts⟩ := hpast ω hω
    obtain ⟨a, ha, hax⟩ := hcontacts x hx
    obtain ⟨b, hb, hbx⟩ := hfuture x hx
    have hab := hax.trans hbx.symm
    have hoff := unflagged_of_surviving_cut (flagsIn sites ω) past future mark
      hmark (hsurvives ω hω) older hstack a ha b hb hab
    have hfalse : (ω x).2 = false := by
      rw [hax, flagsIn, Finset.mem_filter] at hoff
      cases e : (ω x).2
      · rfl
      · exact (hoff ⟨hread hx, e⟩).elim
    exact Prod.ext (hphysical ω hω x hx) hfalse
  have hμ : 0 < (iidLaw q hq).real (patternCylinder read pattern) := by
    rw [Measure.real_def, iidLaw_patternCylinder, ENNReal.toReal_prod]
    apply Finset.prod_pos
    intro x _
    exact ENNReal.toReal_pos (pairingWeight_pos q hq (pattern x)).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (pairingWeight_le_one q hq (pattern x)))
  exact (measureReal_mono hsub).trans ((div_le_iff₀ hμ).mp
    (flaggedLaw_all_off_given_pattern_le q rate sites read hread pattern hq hrate hsmall))


/-- The product penalty persists after imposing an arbitrary measurable
event on the complementary coordinates of the joint field. This includes
tests using every physical pairing outside the tested contacts. -/
theorem flaggedLaw_all_off_with_exterior_le (q rate : ℝ) (sites read : Finset Vertex)
    (hread : read ⊆ sites) (pattern : Config)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal)
    {E : Set ((↥(↑read : Set Vertex)ᶜ) → Pairing × Bool)} (hE : MeasurableSet E) :
    let ext := ((↑read : Set Vertex)ᶜ.domRestrict : FlaggedConfig → _)
    let μ := flaggedLaw q rate sites hq hrate hsmall
    μ.real (Set.pi (↑read : Set Vertex) (fun x ↦ {(pattern x, false)}) ∩ ext ⁻¹' E) ≤
      (1 - rate / 3) ^ read.card *
      μ.real ((fun ω : FlaggedConfig ↦ fun x ↦ (ω x).1) ⁻¹' patternCylinder read pattern ∩
        ext ⁻¹' E) := by
  intro ext μ
  let : IsProbabilityMeasure μ := by
    dsimp only [μ]
    unfold flaggedLaw
    infer_instance
  let F : Set (↥(↑read : Set Vertex) → Pairing × Bool) :=
    {f | ∀ x, (f x).1 = pattern x}
  let readFn := ((↑read : Set Vertex).domRestrict : FlaggedConfig → _)
  let prescribed : ↥(↑read : Set Vertex) → Pairing × Bool := fun x ↦ (pattern x, false)
  have hF : MeasurableSet F := by
    have he : F = ⋂ x : ↥(↑read : Set Vertex), {f | (f x).1 = pattern x} := by
      ext f
      simp [F]
    rw [he]
    exact MeasurableSet.iInter fun x ↦
      measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply x)) measurable_const
  have hP : (fun ω : FlaggedConfig ↦ fun x ↦ (ω x).1) ⁻¹' patternCylinder read pattern =
      readFn ⁻¹' F := by
    ext ω
    change (∀ x ∈ read, (ω x).1 = pattern x) ↔ ∀ x : ↥(↑read : Set Vertex), (ω x).1 = pattern x
    exact ⟨fun h x ↦ h x x.property, fun h x hx ↦ h ⟨x, hx⟩⟩
  have hO : Set.pi (↑read : Set Vertex) (fun x ↦ {(pattern x, false)}) =
      readFn ⁻¹' {prescribed} := by
    ext ω
    change (∀ x ∈ read, ω x ∈ ({(pattern x, false)} : Set (Pairing × Bool))) ↔
      readFn ω = prescribed
    constructor
    · intro h
      funext x
      exact h x x.property
    · intro h x hx
      exact congrFun h ⟨x, hx⟩
  have hindep := flaggedLaw_indep_inside_outside q rate sites hq hrate hsmall (↑read : Set Vertex)
  have hμ : μ.real (readFn ⁻¹' F) = (iidLaw q hq).real (patternCylinder read pattern) := by
    have hm : Measurable (fun ω : FlaggedConfig ↦ fun x : Vertex ↦ (ω x).1) :=
      Measurable.of_eval fun x ↦ measurable_fst.comp (measurable_pi_apply x)
    rw [← hP, Measure.real_def, Measure.real_def, ← Measure.map_apply hm
      (measurableSet_patternCylinder read pattern)]
    have hmarg : μ.map (fun ω : FlaggedConfig ↦ fun x ↦ (ω x).1) = iidLaw q hq :=
      flaggedLaw_physical_marginal q rate sites hq hrate hsmall
    rw [hmarg]
  have hpos : 0 < (iidLaw q hq).real (patternCylinder read pattern) := by
    rw [Measure.real_def, iidLaw_patternCylinder, ENNReal.toReal_prod]
    apply Finset.prod_pos
    intro x _
    exact ENNReal.toReal_pos (pairingWeight_pos q hq (pattern x)).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (pairingWeight_le_one q hq (pattern x)))
  have hprob := (div_le_iff₀ hpos).mp
    (flaggedLaw_all_off_given_pattern_le q rate sites read hread pattern hq hrate hsmall)
  rw [hO] at hprob
  rw [hO, hP, Measure.real_def, Measure.real_def,
    hindep.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton prescribed) hE,
    hindep.measure_inter_preimage_eq_mul _ _ hF hE, ENNReal.toReal_mul, ENNReal.toReal_mul]
  change μ.real (readFn ⁻¹' {prescribed}) * μ.real (ext ⁻¹' E) ≤
    (1 - rate / 3) ^ read.card * (μ.real (readFn ⁻¹' F) * μ.real (ext ⁻¹' E))
  rw [hμ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hprob ENNReal.toReal_nonneg


/-- A record fixes the physical pairing at its tested contacts and can
inspect the complete joint field at every other coordinate. -/
structure ContactReadRecord where
  read : Finset Vertex
  pattern : Config
  exterior : Set ((↥(↑read : Set Vertex)ᶜ) → Pairing × Bool)
  measurable_exterior : MeasurableSet exterior

def ContactReadRecord.event (record : ContactReadRecord) : Set FlaggedConfig :=
  (fun ω : FlaggedConfig ↦ fun x ↦ (ω x).1) ⁻¹' patternCylinder record.read record.pattern ∩
    ((↑record.read : Set Vertex)ᶜ.domRestrict) ⁻¹' record.exterior

def ContactReadRecord.allOff (record : ContactReadRecord) : Set FlaggedConfig :=
  Set.pi (↑record.read : Set Vertex) (fun x ↦ {(record.pattern x, false)}) ∩
    ((↑record.read : Set Vertex)ᶜ.domRestrict) ⁻¹' record.exterior

theorem ContactReadRecord.measurable_event (record : ContactReadRecord) :
    MeasurableSet record.event :=
  (measurableSet_patternCylinder _ _).preimage
      (Measurable.of_eval fun x ↦ measurable_fst.comp (measurable_pi_apply x)) |>.inter
    (record.measurable_exterior.preimage
      (Measurable.of_eval fun x ↦ measurable_pi_apply (x : Vertex)))

/-- The all-off estimate has no factor for the number of ways to choose
the contacts if the contact records are disjoint and independently
specify their untested exterior. -/
theorem flaggedLaw_adapted_all_off_le {ι : Type*} [Countable ι]
    (q rate : ℝ) (sites : Finset Vertex) (hq : 0 < q ∧ q < 1)
    (hrate : 0 ≤ rate) (hrateUpper : rate / 3 ≤ 1)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal)
    (record : ι → ContactReadRecord) (k : ℕ)
    (hread : ∀ i, (record i).read ⊆ sites) (hsize : ∀ i, k ≤ (record i).read.card)
    (hdis : Pairwise (fun i j ↦ Disjoint (record i).event (record j).event)) :
    flaggedLaw q rate sites hq hrate hsmall (⋃ i, (record i).allOff) ≤
      ENNReal.ofReal ((1 - rate / 3) ^ k) := by
  let μ := flaggedLaw q rate sites hq hrate hsmall
  let : IsProbabilityMeasure μ := by
    dsimp only [μ]
    unfold flaggedLaw
    infer_instance
  have hnonneg : 0 ≤ 1 - rate / 3 := sub_nonneg.mpr hrateUpper
  have hbase : 1 - rate / 3 ≤ 1 := by linarith
  have hmass (i : ι) : μ ((record i).allOff) ≤
      ENNReal.ofReal ((1 - rate / 3) ^ k) * μ ((record i).event) := by
    have hlocal := flaggedLaw_all_off_with_exterior_le q rate sites (record i).read
      (hread i) (record i).pattern hq hrate hsmall (record i).measurable_exterior
    change μ.real ((record i).allOff) ≤ _ at hlocal
    have hpow := pow_le_pow_of_le_one hnonneg hbase (hsize i)
    have hloc : μ.real ((record i).allOff) ≤ (1 - rate / 3) ^ k * μ.real ((record i).event) :=
      hlocal.trans (mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg)
    have h := ENNReal.ofReal_le_ofReal hloc
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_mul (by positivity), Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h
  calc
    μ (⋃ i, (record i).allOff) ≤ ∑' i, μ ((record i).allOff) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal ((1 - rate / 3) ^ k) * μ ((record i).event) :=
      ENNReal.tsum_le_tsum hmass
    _ = ENNReal.ofReal ((1 - rate / 3) ^ k) * μ (⋃ i, (record i).event) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hdis (fun i ↦ (record i).measurable_event)]
    _ ≤ ENNReal.ofReal ((1 - rate / 3) ^ k) * 1 := by
      gcongr
      exact prob_le_one
    _ = _ := mul_one _

end Lorentz.UniqueRay
