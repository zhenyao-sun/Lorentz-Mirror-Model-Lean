import LorentzMirror.Affine.DanglingSelector

open MeasureTheory ProbabilityTheory Set

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {V : CutVolume d}

/-- Freeze the flags in the inspection volume and the matching outside
the erased region. No matching at an erased site appears in the report. -/
def shapeFibre (V : CutVolume d) (erased : Finset (Site d)) (flag : Site d → Bool)
    (ω : Environment d) : Set (Site d → Bool × Matching d) :=
  {η | (∀ x ∈ V.sites, (η x).1 = flag x) ∧
    ∀ x ∈ V.sites, x ∉ erased → (η x).2 = ω x}

theorem shapeFibre_measurable (V : CutVolume d) (erased : Finset (Site d))
    (flag : Site d → Bool) (ω : Environment d) :
    MeasurableSet (shapeFibre V erased flag ω) := by
  classical
  let report : Set (V.sites → Bool × Matching d) := {z |
    (∀ x : V.sites, (z x).1 = flag x.val) ∧
    ∀ x : V.sites, x.val ∉ erased → (z x).2 = ω x.val}
  have he : shapeFibre V erased flag ω = V.sites.restrict ⁻¹' report := by
    ext η
    simp [shapeFibre, report]
  rw [he]
  exact V.sites.measurable_restrict report.to_countable.measurableSet

/-- On the exact flag/exterior-matching fiber, only those distinct marks
used by the chosen circuit need their pairs forced. Mark flags at erased
sites not on the circuit remain pinned but their matchings are free. -/
theorem ExteriorCircuit.inactive_on_shapeFibre {ω : Environment d}
    {erased : Finset (Site d)} {n : ℕ} (C : ExteriorCircuit V ω erased n)
    (flag : Site d → Bool) (hmark : ∀ x ∈ erased, flag x = true)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hpos : Retention.markedEnvironmentLaw d p (shapeFibre V erased flag ω) ≠ 0)
    (i : Fin n) :
    (1 / (2 * (d : ℝ) - 1)) ^ n ≤
      ((cond (Retention.markedEnvironmentLaw d p) (shapeFibre V erased flag ω))
        {η | ¬V.Active (fun x => (η x).2) (.inl (C.sites i, C.leave i))}).toReal := by
  classical
  let outside := V.sites \ C.forcedSites
  let report : Set (outside → Bool × Matching d) := {z |
    (∀ x : outside, (z x).1 = flag x.val) ∧
    ∀ x : outside, x.val ∉ erased → (z x).2 = ω x.val}
  let event : Set (Site d → Bool × Matching d) := outside.restrict ⁻¹' report
  let marks : Set (Site d → Bool × Matching d) := {z | ∀ x : C.forcedSites, (z x).1 = true}
  have hforced (x : Site d) (hx : x ∈ C.forcedSites) : x ∈ V.sites := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (C.sites i).property
  have he : shapeFibre V erased flag ω = event ∩ marks := by
    ext η
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun x => h1 _ (Finset.mem_sdiff.mp x.property).1,
        fun x hx => h2 _ (Finset.mem_sdiff.mp x.property).1 hx⟩, ?_⟩
      intro x
      exact (h1 _ (hforced _ x.property)).trans (hmark _ (C.forcedSites_erased x.property))
    · rintro ⟨⟨h1, h2⟩, hm⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        by_cases h : x ∈ C.forcedSites
        · exact (hm ⟨x, h⟩).trans (hmark _ (C.forcedSites_erased h)).symm
        · exact h1 ⟨x, Finset.mem_sdiff.mpr ⟨hx, h⟩⟩
      · intro x hx hn
        exact h2 ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun hx => hn (C.forcedSites_erased hx)⟩⟩ hn
  have hout (z : Site d → Bool × Matching d) (hz : outside.restrict z ∈ report) :
      ∀ x ∈ V.sites, x ∉ erased → (z x).2 = ω x := by
    intro x hx hn
    exact hz.2 ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun hx => hn (C.forcedSites_erased hx)⟩⟩ hn
  have hm : MeasurableSet report := report.to_countable.measurableSet
  have hme : MeasurableSet event := outside.measurable_restrict hm
  have hmm : MeasurableSet marks := by
    have heq : marks = ⋂ x : C.forcedSites, {z : Site d → Bool × Matching d | (z x).1 = true} := by
      ext η
      simp [marks]
    rw [heq]
    exact MeasurableSet.iInter fun x =>
      (measurable_fst.comp (measurable_pi_apply x.val)) (measurableSet_singleton true)
  have hpose : Retention.markedEnvironmentLaw d p event ≠ 0 := by
    intro hn
    apply hpos
    rw [he]
    exact measure_mono_null inter_subset_left hn
  have hdisj : Disjoint C.forcedSites outside := Finset.disjoint_sdiff
  letI : IsFiniteMeasure (Retention.markedEnvironmentLaw d p) := by
    unfold Retention.markedEnvironmentLaw
    infer_instance
  rw [he, ← cond_cond_eq_cond_inter hme hmm]
  exact C.inactive_probability outside hdisj report hm hp hp1 hpose hout i

abbrev ShapeProfile (V : CutVolume d) (erased : Finset (Site d)) :=
  (V.sites → Bool) × ((V.sites \ erased : Finset (Site d)) → Matching d)

def shapeProfile (V : CutVolume d) (erased : Finset (Site d))
    (η : Site d → Bool × Matching d) : ShapeProfile V erased :=
  (fun x => (η x.val).1, fun x => (η x.val).2)

theorem shapeProfile_measurable (V : CutVolume d) (erased : Finset (Site d)) :
    Measurable (shapeProfile V erased) :=
  (measurable_pi_iff.mpr fun x => measurable_fst.comp (measurable_pi_apply x.val)).prodMk
    (measurable_pi_iff.mpr fun x => measurable_snd.comp (measurable_pi_apply x.val))

def profileFlags {erased : Finset (Site d)} (a : ShapeProfile V erased) : Site d → Bool :=
  fun x => if hx : x ∈ V.sites then a.1 ⟨x, hx⟩ else false

def profileMatching {erased : Finset (Site d)} (a : ShapeProfile V erased) : Environment d :=
  fun x => if hx : x ∈ V.sites \ erased then a.2 ⟨x, hx⟩ else Matching.straight d

theorem shapeProfile_fibre {erased : Finset (Site d)} (a : ShapeProfile V erased) :
    shapeProfile V erased ⁻¹' {a} = shapeFibre V erased (profileFlags a) (profileMatching a) := by
  ext η
  constructor
  · intro ha
    have h : shapeProfile V erased η = a := ha
    refine ⟨fun x hx => ?_, fun x hx he => ?_⟩
    · have hh := congrFun (Prod.mk.inj h).1 ⟨x, hx⟩
      simpa [shapeProfile, profileFlags, hx] using hh
    · have hb : x ∈ V.sites \ erased := Finset.mem_sdiff.mpr ⟨hx, he⟩
      have hh := congrFun (Prod.mk.inj h).2 ⟨x, hb⟩
      simpa [shapeProfile, profileMatching, hb] using hh
  · rintro ⟨hf, hm⟩
    change shapeProfile V erased η = a
    apply Prod.ext
    · funext x
      simpa [shapeProfile, profileFlags, x.property] using hf x.val x.property
    · funext x
      have hi := Finset.mem_sdiff.mp x.property
      simpa [shapeProfile, profileMatching, x.property] using hm x.val hi.1 hi.2

def windowDefect (V : CutVolume d) (window : Finset (Site d)) : Set (Site d → Bool × Matching d) :=
  {η | ∃ x : V.PortAt, x.1.val ∈ window ∧ (η x.1.val).1 = true ∧
    ¬V.Active (fun y => (η y).2) (.inl x)}

theorem windowDefect_measurable (V : CutVolume d) (window : Finset (Site d)) :
    MeasurableSet (windowDefect V window) := by
  classical
  let extend (a : V.sites → Bool × Matching d) (x : Site d) :=
    if hx : x ∈ V.sites then a ⟨x, hx⟩ else (false, Matching.straight d)
  let reports : Set (V.sites → Bool × Matching d) := extend ⁻¹' windowDefect V window
  have he : windowDefect V window = V.sites.restrict ⁻¹' reports := by
    ext η
    have hsite (x : Site d) (hx : x ∈ V.sites) : extend (V.sites.restrict η) x = η x := by
      simp [extend, hx]
    have hscatter : V.scatter (fun y => (extend (V.sites.restrict η) y).2) =
        V.scatter (fun y => (η y).2) := by
      funext x
      cases x with
      | inr t => rfl
      | inl x => simp [CutVolume.scatter, hsite _ x.1.property]
    have hjoined : V.Joined (fun y => (extend (V.sites.restrict η) y).2) =
        V.Joined (fun y => (η y).2) := by unfold CutVolume.Joined; rw [hscatter]
    have hactive (x : V.PortAt) :
        V.Active (fun y => (extend (V.sites.restrict η) y).2) (.inl x) ↔
          V.Active (fun y => (η y).2) (.inl x) := by simp only [CutVolume.Active, hjoined]
    change (∃ x : V.PortAt, x.1.val ∈ window ∧ (η x.1.val).1 = true ∧
      ¬ V.Active (fun y => (η y).2) (.inl x)) ↔
        (∃ x : V.PortAt, x.1.val ∈ window ∧ (extend (V.sites.restrict η) x.1.val).1 = true ∧
          ¬ V.Active (fun y => (extend (V.sites.restrict η) y).2) (.inl x))
    exact exists_congr fun x => by rw [hsite _ x.1.property, hactive]
  rw [he]
  exact V.sites.measurable_restrict reports.to_countable.measurableSet

noncomputable def forceableShapes (V : CutVolume d) (erased window : Finset (Site d))
    (K : ℕ) : Finset (ShapeProfile V erased) := by
  classical
  exact Finset.univ.filter fun a =>
    (∀ x ∈ erased, profileFlags a x = true) ∧
      ∃ n ≤ K, ∃ C : ExteriorCircuit V (profileMatching a) erased n, ∃ i : Fin n,
        (C.sites i).val ∈ window

/-- Sum over the actual finite flag/exterior-matching fibers with a short
circuit. Every successful forcing outcome is a marked inactive incidence
in the window. There is no factor for the number of reports. -/
theorem forceableShapes_charge (V : CutVolume d) (erased window : Finset (Site d))
    (K : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let μ := Retention.markedEnvironmentLaw d p
  letI : IsFiniteMeasure μ := by unfold μ Retention.markedEnvironmentLaw; infer_instance
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ K) *
      μ (⋃ a ∈ forceableShapes V erased window K, shapeProfile V erased ⁻¹' {a}) ≤
        μ (windowDefect V window) := by
  classical
  dsimp only
  let μ := Retention.markedEnvironmentLaw d p
  letI : IsFiniteMeasure μ := by unfold μ Retention.markedEnvironmentLaw; infer_instance
  apply exterior_charge (shapeProfile V erased) (shapeProfile_measurable V erased)
    (forceableShapes V erased window K) (windowDefect V window) (windowDefect_measurable V window)
  intro a ha hpos
  rw [shapeProfile_fibre] at hpos ⊢
  obtain ⟨hflag, n, hn, C, i, hi⟩ := (Finset.mem_filter.mp ha).2
  let fibre := shapeFibre V erased (profileFlags a) (profileMatching a)
  let ν := cond μ fibre
  let inactive : Set (Site d → Bool × Matching d) :=
    {η | ¬V.Active (fun x => (η x).2) (.inl (C.sites i, C.leave i))}
  have hcost := C.inactive_on_shapeFibre (profileFlags a) hflag hp hp1 hpos i
  have hmono : ν inactive ≤ ν (windowDefect V window) := by
    apply measure_mono_ae
    filter_upwards [ae_cond_mem (μ := μ) (shapeFibre_measurable V erased _ _)] with η hη hη'
    have hmf := hflag _ (C.forcedSites_erased (C.forcedSite i).property)
    exact ⟨(C.sites i, C.leave i), hi, (hη.1 _ (C.sites i).property).trans hmf, hη'⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnonneg : 0 ≤ (1 / (2 * (d : ℝ) - 1)) := div_nonneg (by norm_num) (by linarith)
  have hone : (1 / (2 * (d : ℝ) - 1)) ≤ 1 := by
    apply div_le_one (by linarith) |>.mpr
    linarith
  change ENNReal.ofReal _ ≤ ν (windowDefect V window)
  calc
    _ ≤ ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ n) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hnonneg hone hn)
    _ ≤ ENNReal.ofReal (ν inactive).toReal := ENNReal.ofReal_le_ofReal hcost
    _ ≤ _ := ENNReal.ofReal_toReal_le.trans hmono

end LorentzMirror.Affine.Raw
