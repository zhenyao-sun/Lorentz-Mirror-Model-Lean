import LorentzMirror.Escape.RootLate.SelectedTrialFailure

open MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} {region : Finset (Site d)}

/-- The mass allocated to the unsuccessful search is unavailable to the
selected-attempt term. Accounting for this disjointness gives the block
bound even when the chance of a successful trial is small. -/
theorem rootAttemptBlock_failure_sharp (L : ExteriorLinks ↥region d) (start : GridState region)
    (eligible : ℕ → Set (MarkedEnvironment d)) (record : Set (MarkedEnvironment d))
    (a length E : ℕ)
    (hrecord : linkedHistoryEvent L start a record)
    (hel : ∀ n, linkedHistoryEvent L start n (eligible n))
    (hf : ∀ n η, η ∈ eligible n → linkedFreshLive L start η n)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (trialFailure : ℕ → Set (MarkedEnvironment d))
    {c : ℝ} (hc : c ∈ Set.Icc 0 1)
    (htrial : ∀ j < a+length,
      Coefficient.markedEnvironmentLaw d p
        (firstEligibleMark L start (windowEligible eligible record a (a+length)) j ∩ trialFailure j) ≤
        Coefficient.markedEnvironmentLaw d p (firstEligibleMark L start
          (windowEligible eligible record a (a+length)) j)*ENNReal.ofReal (1-c)) :
    let el := windowEligible eligible record a (a+length)
    let bad := {η | η ∈ record ∧
      ((Finset.Ico a (a+length)).filter fun t => η ∉ eligible t).card ≤ E ∧
      ∀ t, a ≤ t → t < a+length → η ∈ eligible t → η ∉ linkedMarkAtNext L start t}
    Coefficient.markedEnvironmentLaw d p
      (bad ∪ ⋃ j : Fin (a+length), firstEligibleMark L start el j ∩ trialFailure j) ≤
        Coefficient.markedEnvironmentLaw d p record *
          ENNReal.ofReal ((1-c)+c*(1-p)^(length-E)) := by
  intro el bad
  let μ := Coefficient.markedEnvironmentLaw d p
  let A := fun j : Fin (a+length) => firstEligibleMark L start el j
  let all := ⋃ j, A j
  let F := ⋃ j : Fin (a+length), A j ∩ trialFailure j
  have hb : μ bad ≤ μ record*(1-ENNReal.ofReal p)^(length-E) :=
    window_noEligibleMark_le L start eligible record a length E hrecord hel hf hp
  have hpair : Pairwise (fun i j : Fin (a+length) => Disjoint (A i) (A j)) :=
    fun _ _ hne => firstEligibleMark_disjoint L start el (fun he => hne (Fin.ext he))
  have hA (j : Fin (a+length)) : MeasurableSet (A j) :=
    firstEligibleMark_measurable L start el (windowEligible_history L start eligible record a
      (a+length) hrecord hel) j
  have hm : MeasurableSet all := MeasurableSet.iUnion hA
  have hcover : bad ∪ all ⊆ record := by
    intro η hη
    rcases hη with hη | hη
    · exact hη.1
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hη
      have h := hj.1.2
      unfold el windowEligible at h
      split at h
      · exact h.1
      · exact False.elim h
  have hdisj : Disjoint bad all := by
    apply Set.disjoint_left.mpr
    intro η hb' ha'
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ha'
    have h := hj.1.2
    unfold el windowEligible at h
    split at h
    next hj' => exact hb'.2.2 j hj'.1 hj'.2 h.2 hj.2
    next _ => exact False.elim h
  have hmass : μ bad+μ all ≤ μ record := by
    rw [← measure_union hdisj hm]
    exact measure_mono hcover
  have hfail : μ F ≤ μ all*ENNReal.ofReal (1-c) := by
    refine (measure_iUnion_le _).trans ?_
    dsimp [all]
    rw [measure_iUnion hpair hA,← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun j => htrial j j.isLt
  have hrest : μ (bad ∪ F) ≤ μ bad+μ all*ENNReal.ofReal (1-c) :=
    (measure_union_le _ _).trans (add_le_add le_rfl hfail)
  have hrealMass := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,measure_ne_top _ _⟩) (measure_ne_top _ _)).mpr hmass
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hrealMass
  have hfin (n : ℕ) : (1-ENNReal.ofReal p)^n ≠ ⊤ := by
    induction n with
    | zero => rw [pow_zero]; exact ENNReal.one_ne_top
    | succ n ih =>
      rw [pow_succ]
      exact ENNReal.mul_ne_top ih (ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top))
  have hrealBad := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top
    (measure_ne_top _ _) (hfin _))).mpr hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_sub_of_le
    (by simpa using ENNReal.ofReal_le_ofReal hp.2) ENNReal.one_ne_top,ENNReal.toReal_one,ENNReal.toReal_ofReal hp.1] at hrealBad
  have hprod := mul_le_mul_of_nonneg_right hrealMass (sub_nonneg.mpr hc.2)
  have hbc := mul_le_mul_of_nonneg_right hrealBad hc.1
  refine hrest.trans ?_
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top⟩)
    (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)).mp
  have hnonneg : 0 ≤ (1-c)+c*(1-p)^(length-E) :=
    add_nonneg (sub_nonneg.mpr hc.2) (mul_nonneg hc.1 (pow_nonneg (sub_nonneg.mpr hp.2) _))
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top
    (measure_ne_top _ _) ENNReal.ofReal_ne_top),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc.2),ENNReal.toReal_ofReal hnonneg]
  nlinarith only [hprod,hbc]

/-- Eligibility with a deterministic cap on the recorded old lines and
marks. The extra gate is predictable and is automatic on capped
physical prefixes when the opening budgets fit the seed scale. -/
noncomputable def budgetSeedEligible (L : ExteriorLinks ↥region d)
    (start : GridState region) (p : ℝ) (N : ℕ) : Set (MarkedEnvironment d) :=
  {η | η ∈ linkedSeedEligible L start N ∧ 2*((linkedOldLinePairs L start η N).card+
    (insert 0 (linkedKnownMarks L start η N)).card+1) ≤ seedScale p}

theorem budgetSeedEligible_history (L : ExteriorLinks ↥region d)
    (start : GridState region) (p : ℝ) (N : ℕ) :
    linkedHistoryEvent L start N (budgetSeedEligible L start p N) := by
  intro η ξ h
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr (linkedSeedEligible_history L start N h)
  unfold linkedOldLinePairs
  rw [linkedUsedRows_history_eq L start h,linkedKnownMarks_history_eq L start h]

/-- A short real linked search either runs through its first seed
scale without a marked candidate, or fails its first selected
admissible trial. Both cases are estimated on the block-start event.
A natural stop can be excluded before applying this estimate. -/
theorem linkedFirstTrialBlock_failure_le
    (hd : 2 ≤ d) (L : ExteriorLinks ↥region d) (start : GridState region)
    (record : Set (MarkedEnvironment d)) (a E : ℕ) (low high : ℤ)
    (hs : linkedHistoryEvent L start a record)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3)) :
    let length := seedScale p
    let el := budgetSeedEligible L start p
    let wel := windowEligible el record a (a+length)
    let bad := {η | η ∈ record ∧
      ((Finset.Ico a (a+length)).filter fun t => η ∉ el t).card ≤ E ∧
      ∀ t, a ≤ t → t < a+length → η ∈ el t → η ∉ linkedMarkAtNext L start t}
    let fail := ⋃ j : Fin (a+length), firstEligibleMark L start wel j ∩
      (linkedTrialSuccessAt hd L start j low high p)ᶜ
    Coefficient.markedEnvironmentLaw d p (bad ∪ fail) ≤
      Coefficient.markedEnvironmentLaw d p record *
        ENNReal.ofReal ((1-seedSuccessFloor d)+seedSuccessFloor d*(1-p)^(length-E)) := by
  intro length el wel bad fail
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le,hp.2.trans (by norm_num)⟩
  apply rootAttemptBlock_failure_sharp L start el record a length E hs
    (budgetSeedEligible_history L start p) (fun n η he =>
      linkedSeedEligible_fresh L start n η he.1) hp'
    (fun j => (linkedTrialSuccessAt hd L start j low high p)ᶜ)
    ⟨(seedSuccessFloor_bounds hd).1.le,(seedSuccessFloor_bounds hd).2⟩
  intro j hj
  let cand := cleanBefore L start wel j ∩ wel j
  have hwel := windowEligible_history L start el record a (a+length) hs
    (budgetSeedEligible_history L start p)
  have hcand : linkedHistoryEvent L start j cand :=
    (cleanBefore_history L start wel hwel j).inter (hwel j)
  have he (η) (hη : η ∈ cand) : η ∈ el j := by
    have hh := hη.2
    unfold wel windowEligible at hh
    split at hh
    · exact hh.2
    · exact False.elim hh
  exact linkedSelectedTrial_failure_le hp hd L start j low high cand hcand
    (fun η hη => (he η hη).1) (fun η hη => (he η hη).2)

/-- On a capped physical opening record the predictable budget gate is
automatic throughout either search window. Thus the unfavorable query
count for the gated block is the actual physical ineligible count. -/
theorem budgetSeedEligible_physical_window
    (η : MarkedEnvironment d) (hη : ValidMarks η) (exterior : Environment d)
    (keep : Set (Site d)) (start a : GridState region) (s : State d)
    (low high : ℤ) (B N markCap : ℕ) (p : ℝ)
    (hB : (B : ℤ) = high-low+1)
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox low high z)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (ha : linkedState (physicalExteriorLinksWithin region exterior keep) start η N = some a)
    (hstop : ∀ k, 0 < k → k ≤ linkedPhysicalClock region η exterior keep start N →
      stateAt (matchingField η) s k ≠ s)
    (hmark : (linkedKnownMarks (physicalExteriorLinksWithin region exterior keep) start η N).card ≤ markCap)
    (Q : Finset ℕ) (hQ : Q ⊆ Finset.range N)
    (hbudget : 2*(N/B+5*d*markCap+3+markCap+2) ≤ seedScale p) :
    let L := physicalExteriorLinksWithin region exterior keep
    let U := N/B+5*d*markCap+3
    (Q.filter fun j => η ∉ budgetSeedEligible L start p j).card ≤
      (markCap+1+U*(U+(markCap+1)*d))*Fintype.card (Port d) := by
  intro L U
  obtain ⟨hb,hcount⟩ := linkedOpeningCaps η hη exterior keep start a s low high B N markCap hB hregion
    hexterior hstart ha hstop hmark Q hQ
  have hg (j : ℕ) (hjn : j ≤ N) :
      2*((linkedOldLinePairs L start η j).card+
        (insert 0 (linkedKnownMarks L start η j)).card+1) ≤ seedScale p := by
    have hl : linkedOldLinePairs L start η j ⊆ linkedOldLinePairs L start η N :=
      Finset.image_subset_image (linkedUsedRows_mono_time L start η hjn)
    have hm : insert 0 (linkedKnownMarks L start η j) ⊆ insert 0 (linkedKnownMarks L start η N) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_insert_self _ _
      · obtain ⟨k,hk,b,hr,he,hf⟩ := (mem_linkedKnownMarks_iff L start η j z).mp hz
        exact Finset.mem_insert_of_mem ((mem_linkedKnownMarks_iff L start η N z).mpr
          ⟨k,hk.trans_le hjn,b,hr,he,hf⟩)
    have hstep := Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.add_le_add (Finset.card_le_card hl) (Finset.card_le_card hm)) 1)
    exact hstep.trans (hb.trans hbudget)
  have heq : Q.filter (fun j => η ∉ budgetSeedEligible L start p j) =
      Q.filter (fun j => η ∉ linkedSeedEligible L start j) := by
    ext j
    simp only [Finset.mem_filter]
    exact and_congr_right (fun hj => not_congr (and_iff_left (hg j (Finset.mem_range.mp (hQ hj)).le)))
  rwa [heq]

/-- On the required search scale the exact block factor is bounded by
a dimension-only constant strictly smaller than one. -/
theorem seedBlock_factor_contracts {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hd : 2 ≤ d) (E : ℕ) (hE : 2*E ≤ seedScale p) :
    let c := seedSuccessFloor d
    (1-c)+c*(1-p)^(seedScale p-E) ≤ 1-c*(1-Real.exp (-1/2)) ∧
      1-c*(1-Real.exp (-1/2)) < 1 := by
  intro c
  have hceil : 1/p ≤ (seedScale p : ℝ) := Nat.le_ceil _
  have hpl : 1 ≤ p * (seedScale p : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hceil hp.1.le
    rwa [mul_one_div_cancel hp.1.ne'] at h
  have hhalf : seedScale p ≤ 2*(seedScale p-E) := by omega
  have hhalf' : (seedScale p : ℝ) ≤ 2*((seedScale p-E : ℕ) : ℝ) := by exact_mod_cast hhalf
  have hpexp : (1/2:ℝ) ≤ p*((seedScale p-E : ℕ) : ℝ) := by
    nlinarith only [hpl,mul_le_mul_of_nonneg_left hhalf' hp.1.le]
  have hpow : (1-p)^(seedScale p-E) ≤ Real.exp (-1/2) := by
    calc
      _ ≤ Real.exp (-p)^(seedScale p-E) :=
        pow_le_pow_left₀ (by linarith [hp.2]) (Real.one_sub_le_exp_neg p) _
      _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith only [hpexp])
  have hc := (seedSuccessFloor_bounds hd).1
  have he : Real.exp (-1/2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hpow hc.le],
    sub_lt_self _ (mul_pos hc (sub_pos.mpr he))⟩

end LorentzMirror.Escape.RootLate
