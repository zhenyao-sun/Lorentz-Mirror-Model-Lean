import LorentzMirror.Escape.RootLate.LinkedRootStop
import LorentzMirror.Escape.RootLate.RootExactClocks

open MeasureTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} (region : Finset (Site d))

theorem linkedHistory_of_interior_eq (L : ExteriorLinks ↥region d) (start : GridState region)
    {η ξ : MarkedEnvironment d} (he : ∀ z ∈ region, η z = ξ z) (N : ℕ) :
    linkedHistory L start η ξ N := by
  have hs (n : ℕ) : linkedState L start η n = linkedState L start ξ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [linkedState,linkedState,← ih]
      cases hw : linkedState L start η n with
      | none => rfl
      | some a =>
        simp only [Option.bind_some]
        rw [he _ a.1.property]
  intro n _
  unfold linkedAnswer
  rw [← hs]
  cases hw : linkedState L start η n with
  | none => rfl
  | some a => exact he _ a.1.property

/-- A success certificate is a finite linked history consistent with a
successful physical trial in the fixed exterior. On the supported law
this is equivalent to the actual trial event. -/
noncomputable def certifiedTrialSuccessAt (hd : 2 ≤ d) (exterior : Environment d)
    (keep : Set (Site d)) (start : GridState region) (N : ℕ) (low high : ℤ) (p : ℝ) :
    Set (MarkedEnvironment d) :=
  let L := physicalExteriorLinksWithin region exterior keep
  {η | ∃ ξ, ValidMarks ξ ∧ (∀ z ∉ region, exterior z = matchingField ξ z) ∧
    linkedHistory L start ξ η (N+(2*d*seedScale p+1)) ∧
    ξ ∈ linkedTrialSuccessAt hd L start N low high p}

theorem certifiedTrialSuccessAt_history (hd : 2 ≤ d) (exterior : Environment d)
    (keep : Set (Site d)) (start : GridState region) (N : ℕ) (low high : ℤ) (p : ℝ) :
    linkedHistoryEvent (physicalExteriorLinksWithin region exterior keep) start
      (N+(2*d*seedScale p+1)) (certifiedTrialSuccessAt region hd exterior keep start N low high p) := by
  intro η ξ hh
  constructor
  · rintro ⟨ζ,hv,he,hr,hs⟩
    exact ⟨ζ,hv,he,fun j hj => (hr j hj).trans (hh j hj),hs⟩
  · rintro ⟨ζ,hv,he,hr,hs⟩
    exact ⟨ζ,hv,he,fun j hj => (hr j hj).trans (hh j hj).symm,hs⟩

theorem certifiedTrialSuccessAt_iff (hd : 2 ≤ d) (exterior : Environment d)
    (keep : Set (Site d)) (hkeep : ∀ z ∈ region, z ∈ keep)
    (start : GridState region) (s : State d) (N : ℕ) (low high : ℤ) (p : ℝ)
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox low high z)
    (hstart : outState region start = reverseState s)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ high-low)
    (η : MarkedEnvironment d) (hη : ValidMarks η) :
    let L := physicalExteriorLinksWithin region exterior keep
    η ∈ certifiedTrialSuccessAt region hd exterior keep start N low high p ↔
      η ∈ linkedTrialSuccessAt hd L start N low high p := by
  intro L
  constructor
  · rintro ⟨ξ,hv,he,hh,hs⟩
    exact linkedTrialSuccessAt_replay region hd ξ η hv exterior keep hkeep start s N low high p
      hregion he hstart hwidth hh hs
  · intro hs
    let ξ : MarkedEnvironment d := fun z => if z ∈ region then η z else (true,exterior z)
    have he (z : Site d) (hz : z ∈ region) : ξ z = η z := if_pos hz
    have ho (z : Site d) (hz : z ∉ region) : exterior z = matchingField ξ z := by
      simp [matchingField,ξ,hz]
    have hv : ValidMarks ξ := by
      intro z hz
      by_cases h : z ∈ region
      · rw [he z h] at hz ⊢
        exact hη z hz
      · simp [ξ,h] at hz
    have hh := linkedHistory_of_interior_eq region L start he (N+(2*d*seedScale p+1))
    have hh' : linkedHistory L start η ξ N :=
      fun j hj => (hh j (hj.trans_le (Nat.le_add_right _ _))).symm
    obtain ⟨a,ha,ht⟩ := hs
    have ha' := (linkedState_history_eq L start hh' le_rfl).symm.trans ha
    have htrial := linkedTrialFamily_history_eq hd L start a N low high p hh'
    obtain ⟨len,hlen,hpos,ht⟩ := ht
    let axis := Equiv.swap (⟨d-1,by omega⟩ : Fin d) a.2.1
    let forward := fartherAxisSigns axis low high a.1.val
    have hlen' (j : Fin d) : len j ≤ 2*seedScale p :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (hlen j)).1).2
    have hleg (j : Fin d) (k : ℕ) (hk : k ≤ len j) :
        ξ (alongTrial axis a.1.val forward len hpos j k) =
          η (alongTrial axis a.1.val forward len hpos j k) :=
      he _ ((hregion _).mpr (trialQueries_inBox axis low high a.1.val ((hregion _).mp a.1.property)
        (seedScale p) hwidth len hpos hlen' j k hk))
    have htξ : ξ ∈ trialEvent axis a.1.val forward a.2.opposite ⟨0,by omega⟩ len hpos := by
      exact ⟨(he _ a.1.property).symm ▸ ht.1,(fun j => (hleg j (len j) le_rfl).symm ▸ ht.2.1 j),
        fun j k hk hk' => (hleg j k hk'.le).symm ▸ ht.2.2 j k hk hk'⟩
    have hmem : ξ ∈ linkedTrialFamily hd L start a η N low high p := ⟨len,hlen,hpos,htξ⟩
    exact ⟨ξ,hv,ho,hh,a,ha',htrial ▸ hmem⟩

/-- A short block fails when it is fully traversed before the capped
root stop and its first budget-eligible marked trial fails. The trial
is read by the block's right endpoint. -/
noncomputable def shortRootBlockFailure (hd : 2 ≤ d) (exterior : Environment d)
    (keep : Set (Site d)) (start : GridState region) (a markCap : ℕ)
    (low high : ℤ) (p : ℝ) : Set (MarkedEnvironment d) :=
  let length := seedScale p
  let L := physicalExteriorLinksWithin region exterior keep
  let el := windowEligible (budgetSeedEligible L start p) Set.univ a (a+length)
  {η | η ∈ cappedRootLive region L start (a+(2*d+4)*length) markCap ∧
    ∀ j < a+length, η ∈ firstEligibleMark L start el j →
      η ∉ certifiedTrialSuccessAt region hd exterior keep start j low high p}

theorem shortRootBlockFailure_history (hd : 2 ≤ d) (exterior : Environment d)
    (keep : Set (Site d)) (start : GridState region) (a markCap : ℕ)
    (low high : ℤ) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3)) :
    linkedHistoryEvent (physicalExteriorLinksWithin region exterior keep) start (a+(2*d+4)*seedScale p)
      (shortRootBlockFailure region hd exterior keep start a markCap low high p) := by
  intro η ξ hh
  let L := physicalExteriorLinksWithin region exterior keep
  let el := windowEligible (budgetSeedEligible L start p) Set.univ a (a+seedScale p)
  have huniv : linkedHistoryEvent L start a Set.univ := fun _ => by simp
  have hEl := windowEligible_history L start (budgetSeedEligible L start p) Set.univ a
    (a+seedScale p) huniv (budgetSeedEligible_history L start p)
  refine and_congr (cappedRootLive_history region L start _ markCap hh) ?_
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  have hs : j+(2*d*seedScale p+1) ≤ a+(2*d+4)*seedScale p := by
    have hpos := (seedScale_bounds hp).1
    rw [show (2*d+4)*seedScale p = 2*d*seedScale p+4*seedScale p by ring]
    omega
  have hf := (((cleanBefore_history L start el hEl j).inter (hEl j)).mono_time
    (Nat.le_succ j)).inter (linkedMarkAtNext_history L start j)
  exact imp_congr (hf.mono_time (by omega) hh)
    (not_congr ((certifiedTrialSuccessAt_history region hd exterior keep start j low high p).mono_time hs hh))

/-- The exact short block failure probability is bounded on every
predictably chosen starting event. Capped traversal supplies all
ineligible-query and trial-length conditions on the original tape. -/
theorem shortRootBlockFailure_le (hd : 2 ≤ d) (exterior : Environment d)
    (keep : Set (Site d)) (hkeep : ∀ z ∈ region, z ∈ keep)
    (start : GridState region) (s : State d) (a markCap E B : ℕ) (low high : ℤ)
    (record : Set (MarkedEnvironment d)) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox low high z)
    (hstart : outState region start = reverseState s)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ high-low)
    (hB : (B : ℤ) = high-low+1)
    (hrecord : linkedHistoryEvent (physicalExteriorLinksWithin region exterior keep) start a record) :
    let N := a+(2*d+4)*seedScale p
    let U := N/B+5*d*markCap+3
    let μ := Coefficient.markedEnvironmentLaw d p
    2*(U+markCap+2) ≤ seedScale p →
    (markCap+1+U*(U+(markCap+1)*d))*Fintype.card (Port d) ≤ E →
    2*E ≤ seedScale p →
    μ (record ∩ shortRootBlockFailure region hd exterior keep start a markCap low high p) ≤
      μ record * ENNReal.ofReal (1-seedSuccessFloor d*(1-Real.exp (-1/2))) := by
  intro N U μ hbudget hE hhalf
  let L := physicalExteriorLinksWithin region exterior keep
  let length := seedScale p
  let el := budgetSeedEligible L start p
  let wel := windowEligible el record a (a+length)
  let uni := windowEligible el Set.univ a (a+length)
  let bad := {η | η ∈ record ∧ ((Finset.Ico a (a+length)).filter fun t => η ∉ el t).card ≤ E ∧
    ∀ t, a ≤ t → t < a+length → η ∈ el t → η ∉ linkedMarkAtNext L start t}
  let fail := ⋃ j : Fin (a+length), firstEligibleMark L start wel j ∩
    (linkedTrialSuccessAt hd L start j low high p)ᶜ
  have hstep := linkedFirstTrialBlock_failure_le hd L start record a E low high hrecord hp
  have hincl : record ∩ shortRootBlockFailure region hd exterior keep start a markCap low high p
      ≤ᵐ[μ] bad ∪ fail := by
    filter_upwards [validMarks_ae d p] with η hη hbad
    have hr := hbad.1
    obtain ⟨⟨hl,hno,hmark⟩,hfail⟩ := hbad.2
    have hequiv (j : ℕ) : η ∈ wel j ↔ η ∈ uni j := by
      unfold wel uni windowEligible
      split <;> simp [hr]
    by_cases hcase : ∃ j < a+length, η ∈ wel j ∩ linkedMarkAtNext L start j
    · obtain ⟨j,hj,hjFirst⟩ := firstEligibleMark_exists L start wel (a+length) hcase
      have hUni : η ∈ firstEligibleMark L start uni j :=
        ⟨⟨fun i hi hI => hjFirst.1.1 i hi ((hequiv i).mpr hI),(hequiv j).mp hjFirst.1.2⟩,hjFirst.2⟩
      have hf := hfail j hj hUni
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hjFirst,fun h => hf
        ((certifiedTrialSuccessAt_iff region hd exterior keep hkeep start s j low high p
          hregion hstart hwidth η hη).mpr h)⟩)
    · apply Or.inl
      refine ⟨hr,?_,?_⟩
      · let ξ : MarkedEnvironment d := fun z => if z ∈ region then η z else (true,exterior z)
        have he (z : Site d) (hz : z ∈ region) : ξ z = η z := if_pos hz
        have ho (z : Site d) (hz : z ∉ region) : exterior z = matchingField ξ z := by
          simp [matchingField,ξ,hz]
        have hv : ValidMarks ξ := by
          intro z hz
          by_cases h : z ∈ region
          · rw [he z h] at hz ⊢
            exact hη z hz
          · simp [ξ,h] at hz
        have hh := linkedHistory_of_interior_eq region L start he N
        have hlξ := (cappedRootLive_history region L start N markCap hh).mpr ⟨hl,hno,hmark⟩
        obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hlξ.1
        have hstop : ∀ k, 0 < k → k ≤ linkedPhysicalClock region ξ exterior keep start N →
            stateAt (matchingField ξ) s k ≠ s := by
          intro k hk hkN heq
          obtain ⟨j,hj,hjN,hjret⟩ := (linkedRootReturn_iff_physical region ξ exterior keep start b s N ho
            hstart hb).mpr ⟨k,hk,hkN,heq⟩
          exact hlξ.2.1 j hj hjN hjret
        have hQ : Finset.Ico a (a+length) ⊆ Finset.range N := by
          intro j hj
          apply Finset.mem_range.mpr
          have hj' := (Finset.mem_Ico.mp hj).2
          dsimp [N,length] at *
          rw [show (2*d+4)*seedScale p = 2*d*seedScale p+4*seedScale p by ring]
          omega
        have hcount := budgetSeedEligible_physical_window ξ hv exterior keep start b s low high B N
          markCap p hB hregion ho hstart hb hstop hlξ.2.2 (Finset.Ico a (a+length)) hQ hbudget
        have hEq : (Finset.Ico a (a+length)).filter (fun t => η ∉ el t) =
            (Finset.Ico a (a+length)).filter (fun t => ξ ∉ el t) := by
          ext j
          simp only [Finset.mem_filter]
          refine and_congr_right fun hj => not_congr ?_
          exact (budgetSeedEligible_history L start p j (fun k hk =>
            hh k (hk.trans_le (Finset.mem_range.mp (hQ hj)).le))).symm
        rw [hEq]
        exact hcount.trans hE
      · intro j hj hj' hJ hmark'
        exact hcase ⟨j,hj',⟨by simp [wel,windowEligible,hj,hj',hr,hJ],hmark'⟩⟩
  exact (measure_mono_ae hincl).trans (hstep.trans
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (seedBlock_factor_contracts hp hd E hhalf).1)))

/-- Consecutive short physical blocks have geometric failure mass.
The complete starting history may include all previous failures,
since each selected success or failure is read by its block endpoint. -/
theorem shortRootPhysicalBlocks_fail_le
    (hd : 2 ≤ d) (exterior : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ region, z ∈ keep) (start : GridState region) (s : State d)
    (blockStart count markCap E B : ℕ) (low high : ℤ)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox low high z)
    (hstart : outState region start = reverseState s)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ high-low)
    (hB : (B : ℤ) = high-low+1)
    (hhalf : 2*E ≤ seedScale p) :
    let width := (2*d+4)*seedScale p
    let failure := fun j => shortRootBlockFailure region hd exterior keep start (j*width) markCap low high p
    (∀ j < count, let U := ((blockStart+j)*width+width)/B+5*d*markCap+3
      2*(U+markCap+2) ≤ seedScale p ∧
      (markCap+1+U*(U+(markCap+1)*d))*Fintype.card (Port d) ≤ E) →
    Coefficient.markedEnvironmentLaw d p (allBlocksFail failure blockStart count) ≤
      (ENNReal.ofReal (1-seedSuccessFloor d*(1-Real.exp (-1/2))))^count := by
  intro width failure hcap
  let L := physicalExteriorLinksWithin region exterior keep
  have hstep (j) (hj : j < count) : Coefficient.markedEnvironmentLaw d p
      (allBlocksFail failure blockStart j ∩ failure (blockStart+j)) ≤
      Coefficient.markedEnvironmentLaw d p (allBlocksFail failure blockStart j) *
        ENNReal.ofReal (1-seedSuccessFloor d*(1-Real.exp (-1/2))) := by
    have hrecord : linkedHistoryEvent L start ((blockStart+j)*width)
        (allBlocksFail failure blockStart j) := by
      intro η ξ hh
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      have ht : (blockStart+i)*width+width ≤ (blockStart+j)*width := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      exact ((shortRootBlockFailure_history region hd exterior keep start ((blockStart+i)*width)
        markCap low high hp).mono_time ht) hh
    exact shortRootBlockFailure_le region hd exterior keep hkeep start s ((blockStart+j)*width)
      markCap E B low high _ hp hregion hstart hwidth hB hrecord (hcap j hj).1 (hcap j hj).2 hhalf
  simpa using allBlocksFail_mul (Coefficient.markedEnvironmentLaw d p) failure blockStart count _ hstep

/-- At the exact cutoff every final linked window contains the
required aligned blocks. A union bound over possible starts gives
the finite missing-seed-window estimate. -/
theorem shortRoot_missing_window_le
    (hd : 2 ≤ d) (exterior : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ region, z ∈ keep) (start : GridState region) (s : State d)
    (horizon markCap E B : ℕ) (low high : ℤ)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox low high z)
    (hstart : outState region start = reverseState s)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ high-low) (hB : (B : ℤ) = high-low+1)
    (hhalf : 2*E ≤ seedScale p)
    (hH : 8*((2*d+4:ℕ):ℝ) ≤ Real.log (1/p)^2) :
    let width := (2*d+4)*seedScale p
    let count := ⌊Real.log (1/p)^2/(4*((2*d+4:ℕ):ℝ))⌋₊
    let failure := fun j => shortRootBlockFailure region hd exterior keep start (j*width) markCap low high p
    (∀ a < horizon, ∀ j < count, let U := ((a/width+1+j)*width+width)/B+5*d*markCap+3
      2*(U+markCap+2) ≤ seedScale p ∧
      (markCap+1+U*(U+(markCap+1)*d))*Fintype.card (Port d) ≤ E) →
    (∀ a, a < (a/width+1)*width ∧ (a/width+1+count)*width < a+cutoff p) ∧
    Coefficient.markedEnvironmentLaw d p
      (⋃ a ∈ Finset.range horizon, allBlocksFail failure (a/width+1) count) ≤
      (horizon : ℝ≥0∞) * (ENNReal.ofReal (1-seedSuccessFloor d*(1-Real.exp (-1/2))))^count := by
  intro width count failure hcap
  refine ⟨fun a => shortRoot_exact_blocks d a hp hH,?_⟩
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range horizon,
        (ENNReal.ofReal (1-seedSuccessFloor d*(1-Real.exp (-1/2))))^count := by
      apply Finset.sum_le_sum
      intro a ha
      exact shortRootPhysicalBlocks_fail_le region hd exterior keep hkeep start s (a/width+1)
        count markCap E B low high hp hregion hstart hwidth hB hhalf (hcap a (Finset.mem_range.mp ha))
    _ = _ := by simp [nsmul_eq_mul]

end LorentzMirror.Escape.RootLate
