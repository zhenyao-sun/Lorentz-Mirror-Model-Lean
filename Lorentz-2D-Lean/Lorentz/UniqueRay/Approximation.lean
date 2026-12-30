module

public import Lorentz.UniqueRay
public import Mathlib.MeasureTheory.Measure.MeasuredSets

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory
open scoped Topology
open scoped ENNReal symmDiff

abbrev ParticleState := Config × Direction

/-- An event determined by observing the direction and finitely many pairings. -/
def LocalEvent (event : Set ParticleState) : Prop :=
  ∃ sites : Finset Vertex, ∀ s t : ParticleState,
    s.2 = t.2 → (∀ x ∈ sites, s.1 x = t.1 x) → (s ∈ event ↔ t ∈ event)

theorem localEvent_univ : LocalEvent Set.univ := ⟨∅, by simp⟩

theorem localEvent_isSetRing : IsSetRing {event | LocalEvent event} := by
  refine ⟨⟨∅, by simp⟩, ?_, ?_⟩
  · rintro _ _ ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S ∪ T, fun s t hd h ↦ ?_⟩
    exact (hS s t hd (fun x hx ↦ h x (Finset.mem_union_left T hx))).or
      (hT s t hd (fun x hx ↦ h x (Finset.mem_union_right S hx)))
  · rintro _ _ ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S ∪ T, fun s t hd h ↦ ?_⟩
    exact (hS s t hd (fun x hx ↦ h x (Finset.mem_union_left T hx))).and
      (hT s t hd (fun x hx ↦ h x (Finset.mem_union_right S hx))).not

theorem LocalEvent.measurable {event : Set ParticleState} (h : LocalEvent event) :
    MeasurableSet event := by
  obtain ⟨S, hS⟩ := h
  let obs (s : ParticleState) : Filling S × Direction := (fun x ↦ s.1 x, s.2)
  have hinside : Measurable (fun (s : ParticleState) (x : ↥S) ↦ s.1 x) :=
    Measurable.of_eval fun x ↦ (measurable_pi_apply (x : Vertex)).comp measurable_fst
  have hm : Measurable obs := hinside.prodMk measurable_snd
  have heq : event = obs ⁻¹' (obs '' event) := by
    ext s
    constructor
    · intro hs
      exact ⟨s, hs, rfl⟩
    · rintro ⟨t, ht, he⟩
      have hd := congrArg Prod.snd he
      have hap x (hx : x ∈ S) := congrFun (congrArg Prod.fst he) ⟨x, hx⟩
      exact (hS t s hd hap).mp ht
  rw [heq]
  exact (Set.toFinite _).measurableSet.preimage hm

theorem particleMeasurableSpace_eq_generateFrom_localEvent :
    (inferInstance : MeasurableSpace ParticleState) = MeasurableSpace.generateFrom
      {event | LocalEvent event} := by
  let m := MeasurableSpace.generateFrom {event | LocalEvent event}
  have hf : @Measurable ParticleState Config m _ Prod.fst := by
    apply Measurable.of_eval
    intro x t _
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{x}, fun s u _ h ↦ ?_⟩
    simp [h x (Finset.mem_singleton_self x)]
  have hd : @Measurable ParticleState Direction m _ Prod.snd := by
    intro t _
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨∅, fun s u he _ ↦ by simp [he]⟩
  apply le_antisymm
  · exact sup_le (measurable_iff_comap_le.mp hf)
      (measurable_iff_comap_le.mp hd)
  · exact MeasurableSpace.generateFrom_le fun _ he ↦ LocalEvent.measurable he

theorem exists_localEvent_measure_symmDiff_lt (μ : Measure ParticleState)
    [IsFiniteMeasure μ] {A : Set ParticleState} (hA : MeasurableSet A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B, LocalEvent B ∧ μ (B ∆ A) < ε := by
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing localEvent_isSetRing
    _ particleMeasurableSpace_eq_generateFrom_localEvent hA hε
  refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
  rintro B hB
  simpa using (Set.mem_singleton_iff.mp hB ▸ localEvent_univ : LocalEvent B)

/-- Every positive-measure event occupies an arbitrarily large relative
fraction of some positive-measure finite observation event. -/
theorem exists_localEvent_high_density (μ : Measure ParticleState) [IsFiniteMeasure μ]
    {A : Set ParticleState} (hA : MeasurableSet A) (hpos : 0 < μ.real A)
    {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ 1) :
    ∃ B, LocalEvent B ∧ 0 < μ.real B ∧ (1 - δ) * μ.real B < μ.real (B ∩ A) := by
  let ε := δ * μ.real A / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨B, hB, hdiff⟩ := exists_localEvent_measure_symmDiff_lt μ hA
    (ε := ENNReal.ofReal ε) (by positivity)
  have hd : μ.real (B ∆ A) < ε := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hε.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hdiff
  have hab : μ.real (A \ B) ≤ μ.real (B ∆ A) :=
    measureReal_mono (fun _ hx ↦ Or.inr hx)
  have hba : μ.real (B \ A) ≤ μ.real (B ∆ A) :=
    measureReal_mono (fun _ hx ↦ Or.inl hx)
  have hlow : μ.real A / 2 < μ.real B := by
    have h₁ := le_measureReal_sdiff (μ := μ) (s₁ := A) (s₂ := B)
    have h₂ : ε ≤ μ.real A / 2 := by
      dsimp [ε]
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) hpos.le]
    linarith
  refine ⟨B, hB, by linarith, ?_⟩
  have hbound := mul_lt_mul_of_pos_left hlow hδ
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := B) hA
  dsimp [ε] at hd
  linarith

open scoped Classical in
/-- A local approximation can itself take only the two sign values. -/
theorem exists_local_sign_mean_error_lt (μ : Measure ParticleState) [IsFiniteMeasure μ]
    {sign : ParticleState → ℝ} (hm : Measurable sign)
    (hsign : ∀ s, sign s = 1 ∨ sign s = -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set ParticleState, LocalEvent B ∧
      (∫ s, |(if s ∈ B then 1 else -1) - sign s| ∂μ) < ε := by
  let A := {s | sign s = 1}
  have hA : MeasurableSet A := measurableSet_eq_fun hm measurable_const
  obtain ⟨B, hB, hdiff⟩ := exists_localEvent_measure_symmDiff_lt μ hA
    (ε := ENNReal.ofReal (ε / 2)) (by positivity)
  refine ⟨B, hB, ?_⟩
  have heq (s : ParticleState) :
      |(if s ∈ B then 1 else -1) - sign s| = (B ∆ A).indicator (fun _ ↦ (2 : ℝ)) s := by
    by_cases hb : s ∈ B <;> rcases hsign s with hs | hs <;>
      norm_num [hb, hs, A, Set.indicator_apply, Set.mem_symmDiff]
  simp_rw [heq]
  rw [integral_indicator (hB.measurable.symmDiff hA), setIntegral_const, smul_eq_mul]
  have hreal : μ.real (B ∆ A) < ε / 2 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (show 0 ≤ ε / 2 by positivity)]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hdiff
  linarith

theorem measurable_prefixSum {shift : ParticleState → ParticleState}
    {g : ParticleState → ℝ} (hs : Measurable shift) (hg : Measurable g) (n : ℕ) :
    Measurable (prefixSum shift g n) := by
  induction n with
  | zero =>
    unfold prefixSum
    simp only [Finset.range_zero, Finset.sum_empty]
    exact measurable_const
  | succ n ih =>
    have heq : prefixSum shift g (n + 1) = g + prefixSum shift g n ∘ shift :=
      funext (prefixSum_succ shift g n)
    rw [heq]
    exact hg.add (ih.comp hs)

open scoped Classical in
/-- For every positive error rate there is a local two-valued observable
and a positive-measure event where its accumulated error is bounded at
every prefix. The event may also fix one choice of the initial sign. -/
theorem exists_local_sign_uniform_prefix_error (μ : Measure ParticleState)
    [IsFiniteMeasure μ] (hμ : 0 < μ.real Set.univ)
    {shift : ParticleState → ParticleState} (hshift : MeasurePreserving shift μ μ)
    {sign : ParticleState → ℝ} (hm : Measurable sign)
    (hsign : ∀ s, sign s = 1 ∨ sign s = -1) {η : ℝ} (hη : 0 < η) :
    ∃ B : Set ParticleState, LocalEvent B ∧ ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      0 < μ.real {s | sign s = c ∧ ∀ n : ℕ,
        prefixSum shift (fun x ↦ |(if x ∈ B then 1 else -1) - sign x|) n s ≤ η * (n : ℝ)} := by
  obtain ⟨B, hB, hmean⟩ := exists_local_sign_mean_error_lt μ hm hsign
    (ε := μ.real Set.univ * η) (mul_pos hμ hη)
  let g (s : ParticleState) := |(if s ∈ B then 1 else -1) - sign s|
  let bad := {s | ∃ n : ℕ, η * (n : ℝ) < prefixSum shift g n s}
  have hf : Measurable (fun s : ParticleState ↦ if s ∈ B then (1 : ℝ) else -1) :=
    Measurable.ite hB.measurable measurable_const measurable_const
  have hg : Measurable g := continuous_abs.measurable.comp (hf.sub hm)
  have hgin : Integrable g μ := by
    apply (integrable_const (2 : ℝ)).mono' hg.aestronglyMeasurable
    filter_upwards [] with s
    by_cases hb : s ∈ B <;> rcases hsign s with hs | hs <;> norm_num [g, hb, hs]
  have hmBad : MeasurableSet bad := by
    have he : bad = ⋃ n : ℕ, {s | η * (n : ℝ) < prefixSum shift g n s} := by
      ext s
      simp [bad]
    rw [he]
    exact MeasurableSet.iUnion fun n ↦
      measurableSet_lt measurable_const (measurable_prefixSum hshift.measurable hg n)
  have hbound : μ.real bad * η ≤ ∫ s, g s ∂μ :=
    measure_prefix_error_le hshift hg hgin (fun _ ↦ abs_nonneg _) η
  have hsmall : μ.real bad < μ.real Set.univ := by
    apply (mul_lt_mul_iff_of_pos_right hη).mp
    exact hbound.trans_lt hmean
  have hclean : 0 < μ.real badᶜ := by
    rw [measureReal_compl hmBad]
    linarith
  let good (c : ℝ) := {s | sign s = c ∧ ∀ n : ℕ, prefixSum shift g n s ≤ η * (n : ℝ)}
  have heq : good 1 ∪ good (-1) = badᶜ := by
    ext s
    simp only [good, bad, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
      not_exists, not_lt]
    constructor
    · exact fun h ↦ h.elim And.right And.right
    · exact fun h ↦ (hsign s).elim (fun hp ↦ Or.inl ⟨hp, h⟩) (fun hn ↦ Or.inr ⟨hn, h⟩)
  refine ⟨B, hB, ?_⟩
  by_cases hp : 0 < μ.real (good 1)
  · exact ⟨1, Or.inl rfl, hp⟩
  · have hz : μ.real (good 1) = 0 := le_antisymm (le_of_not_gt hp) measureReal_nonneg
    have hneg : 0 < μ.real (good (-1)) := by
      rw [← heq] at hclean
      have hle := measureReal_union_le (μ := μ) (good 1) (good (-1))
      linarith
    exact ⟨-1, Or.inr rfl, hneg⟩

/-- A uniform prefix error bound makes all sufficiently large confined
segments positive even after removing a strip with linear error. -/
theorem eventually_alternating_confined_segment_pos_of_values {State : Type*}
    (shift : State → State) (sign observable : State → ℝ)
    (s : State) (hvalues : ∀ j, sign (shift^[j] s) = (-1 : ℝ) ^ j)
    {η C δ W : ℝ} (hη : 0 ≤ η) (hW : 0 ≤ W) (hmargin : η * C < δ)
    (herror : ∀ n : ℕ, prefixSum shift (fun x ↦ |observable x - sign x|) n s ≤ η * (n : ℝ)) :
    ∀ᶠ r : ℕ in atTop, ∀ start length : ℕ,
      ((start + length : ℕ) : ℝ) ≤ C * (r : ℝ) ^ 2 →
      δ * (r : ℝ) ^ 2 ≤ (length : ℝ) →
      W * (r : ℝ) <
        ∑ j ∈ Finset.range length, (-1 : ℝ) ^ (start + j) *
          observable (shift^[start + j] s) := by
  let gap := δ - η * C
  have hgap : 0 < gap := sub_pos.mpr hmargin
  obtain ⟨R, hR⟩ := exists_nat_gt (W / gap)
  filter_upwards [eventually_ge_atTop R] with r hr start length hend hlen
  have hR' : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrbound : W / gap < (r : ℝ) := hR.trans_le hR'
  have hrpos : 0 < (r : ℝ) := (div_nonneg hW hgap.le).trans_lt hrbound
  have hgap_bound : W < (r : ℝ) * gap := (div_lt_iff₀ hgap).mp hrbound
  have hstrip := mul_lt_mul_of_pos_right hgap_bound hrpos
  have htimes := mul_le_mul_of_nonneg_left hend hη
  apply alternating_segment_pos_of_values shift sign observable s hvalues start length (herror _)
  dsimp [gap] at hstrip
  nlinarith

theorem eventually_alternating_confined_segment_pos {State : Type*}
    (shift : State → State) (sign observable : State → ℝ)
    (s : State) (hstart : sign s = 1) (hstep : ∀ x, sign (shift x) = -sign x)
    {η C δ W : ℝ} (hη : 0 ≤ η) (hW : 0 ≤ W) (hmargin : η * C < δ)
    (herror : ∀ n : ℕ, prefixSum shift (fun x ↦ |observable x - sign x|) n s ≤ η * (n : ℝ)) :
    ∀ᶠ r : ℕ in atTop, ∀ start length : ℕ,
      ((start + length : ℕ) : ℝ) ≤ C * (r : ℝ) ^ 2 →
      δ * (r : ℝ) ^ 2 ≤ (length : ℝ) →
      W * (r : ℝ) <
        ∑ j ∈ Finset.range length, (-1 : ℝ) ^ (start + j) *
          observable (shift^[start + j] s) :=
  eventually_alternating_confined_segment_pos_of_values shift sign observable s
    (fun j ↦ by simp [alternating_iterate shift sign hstep, hstart]) hη hW hmargin herror

end Lorentz.UniqueRay
