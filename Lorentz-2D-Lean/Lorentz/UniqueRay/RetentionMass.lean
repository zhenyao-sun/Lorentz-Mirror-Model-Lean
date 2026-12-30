module

public import Lorentz.UniqueRay.RetentionFromFlags

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory
open scoped Classical ENNReal Topology

/-- A finite retained past whose shared contacts inside the radius-`n`
square fit in a common finite set. The root is the dart at the cut. -/
def LocallyRetainable (e : Dart) (n cap : ℕ) : Set Config :=
  {ω | ∃ (rest : List ℤ) (U : Finset Vertex), n ≤ rest.length ∧ U.card ≤ cap ∧
    ((0 : ℤ) :: rest).IsChain (PastStep ω e) ∧
    ∀ j ∈ (0 : ℤ) :: rest, meetsFuture ω e 2 (orbit ω e j).tail →
      (orbit ω e j).tail ∈ square 0 n → (orbit ω e j).tail ∈ U}

private theorem measurableSet_meetsFuture_orbitTail (e : Dart) (i : ℤ) :
    MeasurableSet {ω | meetsFuture ω e 2 (orbit ω e i).tail} := by
  have hEq : {ω | meetsFuture ω e 2 (orbit ω e i).tail} =
      ⋃ x : Vertex, {ω | meetsFuture ω e 2 x} ∩
        (fun ω ↦ (orbit ω e i).tail) ⁻¹' {x} := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨_, h, rfl⟩
    · intro h
      obtain ⟨x, hx, hTail⟩ := Set.mem_iUnion.mp h
      change (orbit ω e i).tail = x at hTail
      change meetsFuture ω e 2 x at hx
      change meetsFuture ω e 2 (orbit ω e i).tail
      simpa only [hTail] using hx
  rw [hEq]
  exact MeasurableSet.iUnion fun x ↦ (measurableSet_meetsFuture e 2 x).inter
    (((measurable_of_countable Dart.tail).comp (measurable_orbit e i)) (measurableSet_singleton x))

theorem measurableSet_locallyRetainable (e : Dart) (n cap : ℕ) :
    MeasurableSet (LocallyRetainable e n cap) := by
  have hChain (l : List ℤ) : MeasurableSet {ω | l.IsChain (PastStep ω e)} := by
    induction l with
    | nil => simp
    | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b tail =>
        simpa only [List.isChain_cons_cons, Set.ofPred_and] using
          (measurableSet_pastStep e a b).inter ih
  have hEq : LocallyRetainable e n cap =
      ⋃ rest : List ℤ, ⋃ U : Finset Vertex,
        {ω : Config | n ≤ rest.length ∧ U.card ≤ cap} ∩
        ({ω | ((0 : ℤ) :: rest).IsChain (PastStep ω e)} ∩
        ⋂ j : ℤ, ⋂ (_ : j ∈ (0 : ℤ) :: rest),
          {ω | meetsFuture ω e 2 (orbit ω e j).tail →
            (orbit ω e j).tail ∈ square 0 n → (orbit ω e j).tail ∈ U}) := by
    ext ω
    simp [LocallyRetainable, and_assoc]
  rw [hEq]
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun U ↦ ?_
  refine (by by_cases h : n ≤ r.length ∧ U.card ≤ cap <;> simp [h] :
    MeasurableSet {ω : Config | n ≤ r.length ∧ U.card ≤ cap}).inter
      ((hChain _).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_))
  have htail := (measurable_of_countable Dart.tail).comp (measurable_orbit e j)
  exact (measurableSet_meetsFuture_orbitTail e j).imp
    ((htail (square 0 n).finite_toSet.measurableSet).imp (htail U.finite_toSet.measurableSet))

private def earlyWindowHit (e : Dart) (sites : Finset Vertex) (i : ℤ) : Set Config :=
  {ω | ¬ Periodic ω e ∧ ∃ j ≤ i, (orbit ω e j).tail ∈ sites}

private theorem measurableSet_earlyWindowHit (e : Dart) (sites : Finset Vertex) (i : ℤ) :
    MeasurableSet (earlyWindowHit e sites i) := by
  have he : earlyWindowHit e sites i = {ω | Periodic ω e}ᶜ ∩
      ⋃ j : ℤ, ⋃ (_ : j ≤ i), (fun ω ↦ (orbit ω e j).tail) ⁻¹' (↑sites : Set Vertex) := by
    ext ω
    simp [earlyWindowHit]
  rw [he]
  exact (measurableSet_periodic _).compl.inter
    (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      ((measurable_of_countable Dart.tail).comp (measurable_orbit e j))
        sites.finite_toSet.measurableSet)

private theorem exists_earlyWindowHit_small (q : ℝ) (hq : 0 < q ∧ q < 1)
    (e : Dart) (sites : Finset Vertex) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℕ, iidLaw q hq (earlyWindowHit e sites (-(r : ℤ))) < ε := by
  let bad (r : ℕ) := earlyWindowHit e sites (-(r : ℤ))
  have hn : Antitone bad := by
    intro r s hrs ω h
    obtain ⟨he, j, hj, ht⟩ := h
    exact ⟨he, j, by omega, ht⟩
  have hEmpty : (⋂ r, bad r) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω h
    have hAll := Set.mem_iInter.mp h
    obtain ⟨R, _, hR⟩ := exists_strict_flag_window (hAll 0).1 sites
    obtain ⟨_, j, hj, hj'⟩ := hAll R
    exact (not_lt_of_ge hj) (hR j hj').1
  have ht := tendsto_measure_iInter_atTop (μ := iidLaw q hq)
    (fun r : ℕ ↦ (measurableSet_earlyWindowHit e sites (-(r : ℤ))).nullMeasurableSet)
    hn ⟨0, measure_ne_top _ _⟩
  change Tendsto (fun r ↦ iidLaw q hq (bad r)) atTop
    (𝓝 (iidLaw q hq (⋂ r, bad r))) at ht
  rw [hEmpty, measure_empty] at ht
  exact (ht.eventually_lt_const hε).exists


/-- A common finite contact cap captures all but an arbitrarily small
part of the surviving-root event, uniformly over the depth and square
of the finite retention test. -/
theorem LastRayHypotheses.locallyRetainable_compl_small {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (e : Dart) {ε : ℝ} (hε : 0 < ε) :
    ∃ cap : ℕ, ∀ n : ℕ, iidLaw q hq ({ω | Periodic ω e}ᶜ \
      LocallyRetainable e n cap) ≤ ENNReal.ofReal ε := by
  obtain ⟨rateLimit, hLimit, hLoss⟩ := h.flaggedLaw_window_omission_uniform_small e
    (show 0 < ε / 3 by positivity)
  let rate := min rateLimit (min q (1 - q))
  have hrate : 0 < rate := lt_min hLimit (lt_min hq.1 (sub_pos.mpr hq.2))
  have hrateLimit : rate ≤ rateLimit := min_le_left _ _
  have hrq : rate ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hrs : rate ≤ 1 - q := (min_le_right _ _).trans (min_le_right _ _)
  have hq2 : 0 ≤ q / 2 := by linarith [hq.1]
  have hsmall (b : Pairing) : rate / 3 ≤ (pairingWeight q b).toReal := by
    cases b <;> simp [pairingWeight, ENNReal.toReal_ofReal, hq2,
      sub_nonneg.mpr hq.2.le] <;> linarith
  have hbase0 : 0 ≤ 1 - rate / 3 := by linarith [hrq, hq.2]
  have hbase1 : 1 - rate / 3 < 1 := by linarith
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hbase0 hbase1).eventually_lt_const
    (show 0 < ε / 3 by positivity)).exists
  refine ⟨k + 2, fun n ↦ ?_⟩
  let sites := square 0 n
  let μ := flaggedLaw q rate sites hq hrate.le hsmall
  let fail := {ω | Periodic ω e}ᶜ \ LocallyRetainable e n (k + 2)
  obtain ⟨r, hr⟩ := exists_earlyWindowHit_small q hq e sites
    (ENNReal.ofReal_pos.mpr (show 0 < ε / 3 by positivity))
  let lo := -(r : ℤ) - (n : ℤ)
  let lost : Set FlaggedConfig := {ω | ¬ Periodic (flaggedPhysical ω) e ∧
    ∃ a b : ℤ, a ≤ 1 ∧ 1 ≤ b ∧
      (∀ i, (orbit (flaggedPhysical ω) e i).tail ∈ sites → a ≤ i ∧ i < b) ∧
      orbitVisit (flaggedPhysical ω) e 1 ∉ sparseErase (flagsIn sites ω)
        (windowVisits (flaggedPhysical ω) e a b)}
  let many : Set FlaggedConfig := {ω | ¬ Periodic (flaggedPhysical ω) e ∧
    k ≤ (retainedPastContacts sites e lo 1 ω).card ∧
    ∃ hi ≥ (1 : ℤ),
      (∀ j, (orbit (flaggedPhysical ω) e j).tail ∈ sites → j ≤ hi) ∧
      orbitVisit (flaggedPhysical ω) e 1 ∈
        sparseErase (flagsIn sites ω) (windowVisits (flaggedPhysical ω) e lo hi)}
  let depth := flaggedPhysical ⁻¹' earlyWindowHit e sites (-(r : ℤ))
  have hf : MeasurableSet fail :=
    (measurableSet_periodic e).compl.diff (measurableSet_locallyRetainable e n (k + 2))
  have hμ : μ.map flaggedPhysical = iidLaw q hq :=
    flaggedLaw_physical_marginal q rate sites hq hrate.le hsmall
  have hfail : iidLaw q hq fail = μ (flaggedPhysical ⁻¹' fail) := by
    rw [← hμ, Measure.map_apply measurable_flaggedPhysical hf]
  have hdepth : μ depth ≤ ENNReal.ofReal (ε / 3) := by
    rw [← Measure.map_apply measurable_flaggedPhysical
      (measurableSet_earlyWindowHit e sites (-(r : ℤ))), hμ]
    exact hr.le
  have hlost : μ lost ≤ ENNReal.ofReal (ε / 3) := hLoss rate sites hrate.le hsmall hrateLimit
  have hlo : lo + (n : ℤ) < 1 := by dsimp [lo]; omega
  have hmany : μ many ≤ ENNReal.ofReal (ε / 3) :=
    (flaggedLaw_survivingPast_many_contacts_le q rate sites hq hrate.le (by linarith)
      hsmall e (by omega : lo ≤ 1) k).trans (ENNReal.ofReal_le_ofReal hk.le)
  have hsub : flaggedPhysical ⁻¹' fail ⊆ depth ∪ lost ∪ many := by
    intro ω hω
    have hωP : ¬ Periodic (flaggedPhysical ω) e := hω.1
    apply or_iff_not_imp_left.mpr
    intro hnot
    have hnotDepth : ω ∉ depth := fun hd ↦ hnot (Or.inl hd)
    have hnotLost : ω ∉ lost := fun hd ↦ hnot (Or.inr hd)
    have hEarly (j : ℤ) (hj : j ≤ lo + (n : ℤ)) :
        (orbit (flaggedPhysical ω) e j).tail ∉ sites := by
      intro hh
      apply hnotDepth
      exact ⟨hωP, j, by dsimp [lo] at hj; omega, hh⟩
    obtain ⟨R, _, hR⟩ := exists_strict_flag_window hωP sites
    let hi := max (R : ℤ) 1
    have hhi : 1 ≤ hi := le_max_right _ _
    have hwindow (j : ℤ) (hj : (orbit (flaggedPhysical ω) e j).tail ∈ sites) :
        lo ≤ j ∧ j < hi := by
      refine ⟨?_, (hR j hj).2.trans_le (le_max_left _ _)⟩
      by_contra! he
      exact hEarly j (by omega) hj
    have hMark : orbitVisit (flaggedPhysical ω) e 1 ∈ sparseErase (flagsIn sites ω)
        (windowVisits (flaggedPhysical ω) e lo hi) := by
      by_contra he
      exact hnotLost ⟨hωP, lo, hi, by omega, hhi, hwindow, he⟩
    by_contra! hNotMany
    have hcap : (retainedPastContacts sites e lo 1 ω).card ≤ k := by
      by_contra! hh
      exact hNotMany ⟨hωP, hh.le, hi, hhi, fun j hj ↦ (hwindow j hj).2.le, hMark⟩
    obtain ⟨rest, U, hr', hU, hchain, hcontact⟩ :=
      finite_retention_of_survivingPast sites e ω hlo hhi hEarly hcap hMark
    exact hω.2 ⟨rest, U, hr', hU, hchain, hcontact⟩
  calc
    _ = μ (flaggedPhysical ⁻¹' fail) := hfail
    _ ≤ μ depth + μ lost + μ many :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
      add_le_add (add_le_add hdepth hlost) hmany
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring


theorem locallyRetainable_antitone (e : Dart) (cap : ℕ) :
    Antitone (fun n ↦ LocallyRetainable e n cap) := by
  intro n m hnm ω h
  obtain ⟨rest, U, hm, hU, hChain, hContacts⟩ := h
  refine ⟨rest, U, hnm.trans hm, hU, hChain, fun j hj hf hbox ↦ hContacts j hj hf ?_⟩
  rw [mem_square] at hbox ⊢
  omega

def GloballyRetainable (e : Dart) : Set Config :=
  ⋃ cap : ℕ, ⋂ n : ℕ, LocallyRetainable e n cap

theorem measurableSet_globallyRetainable (e : Dart) : MeasurableSet (GloballyRetainable e) :=
  MeasurableSet.iUnion fun cap ↦ MeasurableSet.iInter fun n ↦ measurableSet_locallyRetainable e n cap

theorem LastRayHypotheses.ae_globallyRetainable {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (e : Dart) :
    ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e → ω ∈ GloballyRetainable e := by
  let μ := iidLaw q hq
  let I := {ω | Periodic ω e}ᶜ
  have hsmall (ε : ℝ) (hε : 0 < ε) : μ (I \ GloballyRetainable e) ≤ ENNReal.ofReal ε := by
    obtain ⟨cap, hcap⟩ := h.locallyRetainable_compl_small e hε
    let bad (n : ℕ) := I \ LocallyRetainable e n cap
    have hmono : Monotone bad := fun a b hab ↦ Set.sdiff_subset_sdiff_right
      (locallyRetainable_antitone e cap hab)
    have hsub : I \ GloballyRetainable e ⊆ ⋃ n, bad n := by
      rw [show (⋃ n, bad n) = I \ (⋂ n, LocallyRetainable e n cap) by simp [bad, Set.sdiff_iInter]]
      exact Set.sdiff_subset_sdiff_right (Set.subset_iUnion
        (fun cap ↦ ⋂ n, LocallyRetainable e n cap) cap)
    exact (measure_mono hsub).trans (by rw [hmono.measure_iUnion]; exact iSup_le hcap)
  have hnull : μ (I \ GloballyRetainable e) = 0 := by
    by_contra hne
    have hpos := ENNReal.toReal_pos hne (measure_ne_top _ _)
    have hh := hsmall ((μ (I \ GloballyRetainable e)).toReal / 2) (by positivity)
    have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal (by positivity)] at hh'
    linarith
  apply ae_iff.mpr
  have he : {ω | ¬ (¬ Periodic ω e → ω ∈ GloballyRetainable e)} =
      I \ GloballyRetainable e := by ext ω; simp [I]
  rwa [he]

/-- Almost surely the past of each surviving directed root has a
retention meeting the whole opposite half only finitely often. -/
theorem LastRayHypotheses.ae_past_retention {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (e : Dart) :
    ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e →
      ∃ (path : ℕ → ℤ) (U : Finset Vertex), path 0 = 0 ∧
        (∀ n, PastStep ω e (path n) (path (n + 1))) ∧
        (∀ n, (orbit ω e (path n)).tail ∈ futureVertices ω e 1 →
          (orbit ω e (path n)).tail ∈ U) := by
  filter_upwards [h.ae_globallyRetainable e] with ω hω he
  obtain ⟨cap, hcap⟩ := Set.mem_iUnion.mp (hω he)
  obtain ⟨path, U, hz, _, hstep, hcover⟩ := exists_past_retention_of_expanding_caps he
    {x | meetsFuture ω e 2 x} cap 0 (fun n ↦ Set.mem_iInter.mp hcap n)
  refine ⟨path, insert (orbit ω e 1).tail U, hz, hstep, fun n hn ↦ ?_⟩
  obtain ⟨j, hj, ht⟩ := hn
  by_cases hEq : j = 1
  · exact Finset.mem_insert.mpr (Or.inl (hEq ▸ ht.symm))
  · exact Finset.mem_insert_of_mem (hcover n ⟨j, by omega, ht⟩)


/-- Choose a past retention measurably for each cut. The contact cap can
depend on the configuration. -/
theorem LastRayHypotheses.exists_measurable_ae_past_retention
    {q : ℝ} {hq : 0 < q ∧ q < 1} (h : LastRayHypotheses q hq) (e : Dart) :
    ∃ path : ℕ → Config → ℤ, (∀ n, Measurable (path n)) ∧ (∀ ω, path 0 ω = 0) ∧
      ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e →
        (∀ n, PastStep ω e (path n ω) (path (n + 1) ω)) ∧
        ∃ U : Finset Vertex, ∀ n,
          (orbit ω e (path n ω)).tail ∈ futureVertices ω e 1 →
            (orbit ω e (path n ω)).tail ∈ U := by
  classical
  let P (ω : Config) (cap : ℕ) := ω ∈ ⋂ n : ℕ, LocallyRetainable e n cap
  have hP (k : ℕ) : MeasurableSet {ω | P ω k} :=
    MeasurableSet.iInter fun n ↦ measurableSet_locallyRetainable e n k
  obtain ⟨chooseCap, hMeas, hChoose⟩ := exists_measurable_choose P hP 0
  let fixed (cap : ℕ) := Classical.choose (exists_measurable_past_retention e 0 cap 2)
  have hFixed (cap : ℕ) := Classical.choose_spec (exists_measurable_past_retention e 0 cap 2)
  let path (n : ℕ) (ω : Config) := fixed (chooseCap ω) n ω
  have hpathMeas (n : ℕ) : Measurable (path n) := by
    have hu : Measurable (fun z : ℕ × Config ↦ fixed z.1 n z.2) :=
      measurable_from_prod_countable_right fun k ↦ (hFixed k).1 n
    exact hu.comp (hMeas.prodMk (measurable_id : Measurable (@id Config)))
  refine ⟨path, hpathMeas, fun ω ↦ (hFixed (chooseCap ω)).2.1 ω, ?_⟩
  filter_upwards [h.ae_globallyRetainable e] with ω hω he
  have hCap := hChoose ω (Set.mem_iUnion.mp (hω he))
  obtain ⟨hinit, hext⟩ := countedPastStep_of_expanding_caps he (futureVertices ω e 2)
    (chooseCap ω) 0 (fun n ↦ Set.mem_iInter.mp hCap n)
  obtain ⟨hs, U, _, hU⟩ := (hFixed (chooseCap ω)).2.2 ω he hinit hext
  refine ⟨hs, insert (orbit ω e 1).tail U, fun n hn ↦ ?_⟩
  obtain ⟨j, hj, ht⟩ := hn
  by_cases hEq : j = 1
  · exact Finset.mem_insert.mpr (Or.inl (hEq ▸ ht.symm))
  · exact Finset.mem_insert_of_mem (hU n ⟨j, by omega, ht⟩)

end Lorentz.UniqueRay
