import LorentzMirror.Escape.RootLate.LongTrialReplay

open MeasureTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ} {region : Finset (Site d)}

/-- The predictable gate for the first attempted seed in a long block. -/
noncomputable def longSeedEligible (L : ExteriorLinks ↥region d) (start : GridState region)
    (p : ℝ) (rowsCap N : ℕ) : Set (MarkedEnvironment d) :=
  {η | η ∈ budgetSeedEligible L start p N ∧
    (linkedUsedRows L start η N).card+((linkedKnownMarks L start η N).card+d+1)*d ≤ rowsCap}

theorem longSeedEligible_history (L : ExteriorLinks ↥region d) (start : GridState region)
    (p : ℝ) (rowsCap N : ℕ) : linkedHistoryEvent L start N (longSeedEligible L start p rowsCap N) := by
  intro η ξ h
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [budgetSeedEligible_history L start p N h,linkedUsedRows_history_eq L start h,
    linkedKnownMarks_history_eq L start h]

/-- A failed seed trial or a still-live long endpoint. Both alternatives
are decided by the linked history at the endpoint. -/
noncomputable def longAttemptFailure (hd : 2 ≤ d) (ω : Environment d) (keep : Set (Site d))
    (start : GridState region) (N deadline markCap : ℕ) (lo hi : ℤ) (p : ℝ) :
    Set (MarkedEnvironment d) :=
  (certifiedTrialSuccessAt region hd ω keep start N lo hi p)ᶜ ∪
    cappedRootLive region (physicalExteriorLinksWithin region ω keep) start deadline markCap

structure LongRootBox (d B : ℕ) where
  low : Site d
  sign : Fin d → Bool
  exterior : Environment d
  keep : Set (Site d)
  start : GridState (gridRegion low sign B)
  root : State d
  lo : ℤ
  hi : ℤ
  keepsInterior : ∀ z ∈ gridRegion low sign B, z ∈ keep
  coordinateBox : ∀ z, z ∈ gridRegion low sign B ↔ inCoordinateBox lo hi z
  rootBond : outState (gridRegion low sign B) start = reverseState root
  width : (B : ℤ) = hi-lo+1
  positive : 0 < B

namespace LongRootBox

noncomputable def links (Q : LongRootBox d B) :=
  physicalExteriorLinksWithin (gridRegion Q.low Q.sign B) Q.exterior Q.keep

end LongRootBox

/-- Finite long-scale conditions supplied by the retained arms and the
root estimates. They are independent of the selected opening record. -/
structure LongRootScale (Q : LongRootBox d B) (p : ℝ) where
  hd : 2 ≤ d
  hp : p ∈ Set.Ioc (0 : ℝ) (1/3)
  alpha : ℝ
  kappa : ℝ
  alpha_pos : 0 < alpha
  kappa_pos : 0 < kappa
  large : 1024*rootResolventConstant d kappa+2 ≤ -Real.log p
  pB_lower : 1 ≤ p*B
  pB_upper : p*B ≤ 2*(-Real.log p)^4
  coverage : kappa/(p*B) ≤ alpha
  direction : Fin d
  arms : Finset (Row Q.positive direction)
  kill : ∀ r ∈ arms, (gridExteriorLinks Q.low Q.sign Q.exterior Q.keep).move
    (rowPoint Q.positive direction
      ((routedPhysicalGrid Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior).order direction)
      r ⟨B-1,by have := Q.positive; omega⟩,
      ((routedPhysicalGrid Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior).port direction).opposite) = none
  ground : alpha * Fintype.card (Grid d B) ≤ (RoutedRows.groundSites Q.positive direction arms).card
  cap : ℕ
  turnCap : ℕ
  repeatCap : ℕ
  rowsCap : ℕ
  cap_lt : cap+1 < B
  room : 3*(cap:ℤ) ≤ Q.hi-Q.lo
  seedRoom : 6*((2*seedScale p+1:ℕ):ℤ) ≤ Q.hi-Q.lo
  repeatBound : let U := rowsCap+(2+d)*turnCap+2
    U*U*Fintype.card (Port d)+1 ≤ repeatCap
  half : let H := -Real.log p
    let n := ⌈H^14/p⌉₊
    let S := seedAtomConstant d
    let U := rowsCap+(2+d)*turnCap+2
    (1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d)) +
        ((n:ℝ)+1)*(1-p/2)^(cap+1)+(1+p)^n/(2:ℝ)^(turnCap+1) +
        6*((turnCap:ℝ)+1)*(U:ℝ)*p+2*p*repeatCap+
        n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*S*p^(d+1) ≤ 1/2

namespace LongRootScale

noncomputable def clock (p : ℝ) : ℕ := ⌈(-Real.log p)^14/p⌉₊

theorem selected_failure_le (Q : LongRootBox d B) {p : ℝ} (P : LongRootScale Q p)
    (N deadline markCap : ℕ) (hdeadline : N+(2*d*seedScale p+1)+clock p ≤ deadline)
    (candidate : Set (MarkedEnvironment d))
    (hc : linkedHistoryEvent Q.links Q.start N candidate)
    (hel : candidate ⊆ longSeedEligible Q.links Q.start p P.rowsCap N) :
    let μ := Coefficient.markedEnvironmentLaw d p
    let flagged := candidate ∩ linkedMarkAtNext Q.links Q.start N
    μ (flagged ∩ longAttemptFailure P.hd Q.exterior Q.keep Q.start N deadline markCap Q.lo Q.hi p) ≤
      μ flagged * ENNReal.ofReal (1-seedSuccessFloor d/2) := by
  intro μ flagged
  apply linkedFlaggedRecord_lift Q.links Q.start N candidate _ hc p _
  intro η hη
  let K := linkedRecord Q.links Q.start (linkedAnswer Q.links Q.start η) N
  let A := K ∩ linkedMarkAtNext Q.links Q.start N
  let F := longAttemptFailure P.hd Q.exterior Q.keep Q.start N deadline markCap Q.lo Q.hi p
  change μ (A ∩ F) ≤ μ A * ENNReal.ofReal (1-seedSuccessFloor d/2)
  by_cases hz : μ A = 0
  · rw [hz,zero_mul]
    exact (measure_mono Set.inter_subset_left).trans_eq hz
  have hvalid : ∃ ξ ∈ A, ValidMarks ξ := by
    by_contra! h
    have hnull : μ {ξ | ¬ValidMarks ξ} = 0 := ae_iff.mp (validMarks_ae d p)
    exact hz (le_antisymm ((measure_mono (μ := μ) (show A ⊆ {ξ | ¬ValidMarks ξ} from h)).trans_eq
      hnull) zero_le)
  obtain ⟨ξ,hξ,hv⟩ := hvalid
  have hh := (linkedActualRecord_iff_history Q.links Q.start η ξ N).mp hξ.1
  have hcξ := (hc hh).mpr hη
  obtain ⟨⟨hEligible,hBudget⟩,hRows⟩ := hel hcξ
  have hEl := hEligible
  obtain ⟨a,ha,_,_,_,_⟩ := hEl
  let C := linkedDepartureCylinder Q.links Q.start (linkedAnswer Q.links Q.start ξ) N
  have hK : K = C.event := by
    rw [linkedDepartureCylinder_event]
    ext ζ
    rw [linkedActualRecord_iff_history,linkedActualRecord_iff_history]
    exact ⟨fun h k hk => (h k hk).trans (hh k hk).symm,
      fun h k hk => (h k hk).trans (hh k hk)⟩
  have hstate (ζ : MarkedEnvironment d) (hζ : ζ ∈ K) : linkedState Q.links Q.start ζ N = some a := by
    have hζh := (linkedActualRecord_iff_history Q.links Q.start η ζ N).mp hζ
    exact (linkedState_history_eq Q.links Q.start
      (fun k hk => (hζh k hk).trans (hh k hk).symm) le_rfl).trans ha
  have hA : A = C.event ∩ {ζ | (ζ a.1.val).1 = true} := by
    ext ζ
    change (ζ ∈ K ∧ ζ ∈ linkedMarkAtNext Q.links Q.start N) ↔ _
    constructor
    · rintro ⟨hζ,b,hb,hflag⟩
      have he := Option.some.inj ((hstate ζ hζ).symm.trans hb)
      exact ⟨hK ▸ hζ,he.symm ▸ hflag⟩
    · intro hζ
      have hzK : ζ ∈ K := hK.symm ▸ hζ.1
      exact ⟨hzK,a,hstate ζ hzK,hζ.2⟩
  let trial := linkedTrialFamily P.hd Q.links Q.start a ξ N Q.lo Q.hi p
  let survivor := linkedSuccessfulSurvivor P.hd Q.links Q.start a ξ N Q.lo Q.hi p (clock p)
  have hsub : A ∩ F ≤ᵐ[μ] (A \ trial) ∪ survivor := by
    filter_upwards [validMarks_ae d p] with ζ hvζ hz'
    have hζ : ζ ∈ linkedRecord Q.links Q.start (linkedAnswer Q.links Q.start ξ) N :=
      (linkedDepartureCylinder_event Q.links Q.start _ _).symm ▸ (hK ▸ hz'.1.1)
    by_cases hcert : ζ ∈ certifiedTrialSuccessAt (gridRegion Q.low Q.sign B)
        P.hd Q.exterior Q.keep Q.start N Q.lo Q.hi p
    · rcases hz'.2 with ht | hl
      · exact (ht hcert).elim
      · exact Or.inr (certifiedTrial_live_long_survives (region := gridRegion Q.low Q.sign B) P.hd
          Q.exterior Q.keep Q.keepsInterior Q.start a Q.root N (clock p) deadline Q.lo Q.hi p
          Q.coordinateBox Q.rootBond P.seedRoom hdeadline ξ ζ hζ ha hcert hl.1)
    · refine Or.inl ⟨hz'.1,fun ht => hcert ?_⟩
      apply (certifiedTrialSuccessAt_iff (gridRegion Q.low Q.sign B) P.hd Q.exterior Q.keep
        Q.keepsInterior Q.start Q.root N Q.lo Q.hi p Q.coordinateBox Q.rootBond P.seedRoom ζ hvζ).mpr
      have heh : linkedHistory Q.links Q.start ξ ζ N := fun k hk =>
        (((linkedActualRecord_iff_history Q.links Q.start ξ ζ N).mp hζ) k hk).symm
      have he := linkedTrialFamily_history_eq P.hd Q.links Q.start a N Q.lo Q.hi p heh
      exact ⟨a,hstate ζ hz'.1.1,he ▸ ht⟩
  refine (measure_mono_ae hsub).trans ?_
  rw [hA]
  exact linkedLongTrial_failure_le P.hd Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior
    P.direction P.arms P.kill P.hp P.alpha_pos P.kappa_pos P.large P.pB_lower P.pB_upper
    P.coverage P.ground Q.start a ξ hv N Q.lo Q.hi Q.coordinateBox P.seedRoom P.cap P.turnCap
    P.repeatCap P.rowsCap P.cap_lt P.room ha hEligible hBudget hRows P.repeatBound P.half

/-- The entire long block remained live and below its mark cap. -/
noncomputable def blockFailure (Q : LongRootBox d B) (p : ℝ) (a markCap : ℕ) :
    Set (MarkedEnvironment d) :=
  cappedRootLive (gridRegion Q.low Q.sign B) Q.links Q.start (a+2*clock p) markCap

/-- The first eligible marked trial gives a stopping chance bounded
below on the original starting record of an actual long block. -/
theorem blockFailure_le (Q : LongRootBox d B) {p : ℝ} (P : LongRootScale Q p)
    (a markCap E : ℕ) (record : Set (MarkedEnvironment d))
    (hr : linkedHistoryEvent Q.links Q.start a record)
    (hfit : (2*d+3)*seedScale p ≤ clock p) (hhalf : 2*E ≤ seedScale p) :
    let N := a+2*clock p
    let U := N/B+5*d*markCap+3
    2*(U+markCap+2) ≤ seedScale p →
    U+(markCap+d+1)*d ≤ P.rowsCap →
    (markCap+1+U*(U+(markCap+1)*d))*Fintype.card (Port d) ≤ E →
    Coefficient.markedEnvironmentLaw d p (record ∩ blockFailure Q p a markCap) ≤
    Coefficient.markedEnvironmentLaw d p record *
      ENNReal.ofReal (1-(seedSuccessFloor d/2)*(1-Real.exp (-1/2))) := by
  intro N U hb hrow hE
  let L := Q.links
  let length := seedScale p
  let el := longSeedEligible L Q.start p P.rowsCap
  let wel := windowEligible el record a (a+length)
  let bad := {η | η ∈ record ∧ ((Finset.Ico a (a+length)).filter fun t => η ∉ el t).card ≤ E ∧
    ∀ t, a ≤ t → t < a+length → η ∈ el t → η ∉ linkedMarkAtNext L Q.start t}
  let fail := fun j => longAttemptFailure P.hd Q.exterior Q.keep Q.start j N markCap Q.lo Q.hi p
  let trials := ⋃ j : Fin (a+length), firstEligibleMark L Q.start wel j ∩ fail j
  let μ := Coefficient.markedEnvironmentLaw d p
  have hel := longSeedEligible_history L Q.start p P.rowsCap
  have hwel := windowEligible_history L Q.start el record a (a+length) hr hel
  have hl : 0 < length := (seedScale_bounds P.hp).1
  have hfit' : length+(2*d*length+1) ≤ clock p := by
    have hh : (2*d+3)*seedScale p = 2*d*length+3*length := by dsimp [length]; ring
    rw [hh] at hfit
    omega
  have htrial (j : ℕ) (hj : j < a+length) :
      μ (firstEligibleMark L Q.start wel j ∩ fail j) ≤
        μ (firstEligibleMark L Q.start wel j)*ENNReal.ofReal (1-seedSuccessFloor d/2) := by
    let candidate := cleanBefore L Q.start wel j ∩ wel j
    have hc := (cleanBefore_history L Q.start wel hwel j).inter (hwel j)
    have hel' : candidate ⊆ el j := by
      intro η hη
      have he := hη.2
      unfold wel windowEligible at he
      split at he
      · exact he.2
      · exact False.elim he
    exact selected_failure_le Q P j N markCap (by change j+(2*d*length+1)+clock p ≤ a+2*clock p; omega) candidate hc hel'
  by_cases hpos : 0 < seedSuccessFloor d
  · have hcf : seedSuccessFloor d/2 ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity,by linarith [(seedSuccessFloor_bounds P.hd).2]⟩
    have hstep := rootAttemptBlock_failure_sharp L Q.start el record a length E hr hel
      (fun j η h => linkedSeedEligible_fresh L Q.start j η h.1.1)
      ⟨P.hp.1.le,P.hp.2.trans (by norm_num)⟩ fail hcf htrial
    have hincl : record ∩ blockFailure Q p a markCap ≤ᵐ[μ] bad ∪ trials := by
      filter_upwards [validMarks_ae d p] with η hη hbad
      have hstart := hbad.1
      have hLive := hbad.2
      by_cases hcase : ∃ j < a+length, η ∈ wel j ∩ linkedMarkAtNext L Q.start j
      · obtain ⟨j,hj,hFirst⟩ := firstEligibleMark_exists L Q.start wel (a+length) hcase
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hFirst,Or.inr hLive⟩)
      · refine Or.inl ⟨hstart,?_,?_⟩
        · let ξ : MarkedEnvironment d := fun z => if z ∈ gridRegion Q.low Q.sign B then η z else
            (true,Q.exterior z)
          have he (z : Site d) (hz : z ∈ gridRegion Q.low Q.sign B) : ξ z = η z := if_pos hz
          have ho (z : Site d) (hz : z ∉ gridRegion Q.low Q.sign B) :
              Q.exterior z = matchingField ξ z := by simp [matchingField,ξ,hz]
          have hv : ValidMarks ξ := by
            intro z hz
            by_cases h : z ∈ gridRegion Q.low Q.sign B
            · rw [he z h] at hz ⊢
              exact hη z hz
            · simp [ξ,h] at hz
          have hh := linkedHistory_of_interior_eq (gridRegion Q.low Q.sign B) L Q.start he N
          have hlξ := (cappedRootLive_history (gridRegion Q.low Q.sign B) L Q.start N markCap hh).mpr hLive
          obtain ⟨b,hbLive⟩ := Option.isSome_iff_exists.mp hlξ.1
          have hstop : ∀ k, 0 < k → k ≤ linkedPhysicalClock (gridRegion Q.low Q.sign B) ξ Q.exterior Q.keep Q.start N →
              stateAt (matchingField ξ) Q.root k ≠ Q.root := by
            intro k hk hkN heq
            obtain ⟨j,hj,hjN,hjret⟩ := (linkedRootReturn_iff_physical (gridRegion Q.low Q.sign B)
              ξ Q.exterior Q.keep Q.start b Q.root N ho Q.rootBond hbLive).mpr ⟨k,hk,hkN,heq⟩
            exact hlξ.2.1 j hj hjN hjret
          have hwindow : Finset.Ico a (a+length) ⊆ Finset.range N := by
            intro j hj
            exact Finset.mem_range.mpr (by
              have hj' := (Finset.mem_Ico.mp hj).2
              dsimp [N]
              omega)
          have hc := budgetSeedEligible_physical_window ξ hv Q.exterior Q.keep Q.start b Q.root Q.lo Q.hi
            B N markCap p Q.width Q.coordinateBox ho Q.rootBond hbLive hstop hlξ.2.2 _ hwindow hb
          have hRowN : (linkedUsedRows L Q.start ξ N).card ≤ U := by
            have h := linkedUsedRows_physical_budget (gridRegion Q.low Q.sign B) ξ hv Q.exterior Q.keep
              Q.start b Q.root Q.lo Q.hi B N Q.width Q.coordinateBox ho Q.rootBond hbLive hstop
            exact h.trans (by dsimp [U]; gcongr; exact hlξ.2.2)
          have hEq : (Finset.Ico a (a+length)).filter (fun t => η ∉ el t) =
              (Finset.Ico a (a+length)).filter (fun t => ξ ∉ budgetSeedEligible L Q.start p t) := by
            ext j
            simp only [Finset.mem_filter]
            refine and_congr_right fun hj => not_congr ?_
            have hj' := (Finset.mem_range.mp (hwindow hj)).le
            have heq := hel j (fun k hk => hh k (hk.trans_le hj'))
            rw [← heq]
            change (_ ∧ _) ↔ _
            apply and_iff_left
            have hm : linkedKnownMarks L Q.start ξ j ⊆ linkedKnownMarks L Q.start ξ N := by
              intro z hz
              obtain ⟨k,hk,y,hy,hz',hf⟩ := (mem_linkedKnownMarks_iff L Q.start ξ j z).mp hz
              exact (mem_linkedKnownMarks_iff L Q.start ξ N z).mpr ⟨k,hk.trans_le hj',y,hy,hz',hf⟩
            have hm' := (Finset.card_le_card hm).trans hlξ.2.2
            have hR' := (Finset.card_le_card (linkedUsedRows_mono_time L Q.start ξ hj')).trans hRowN
            exact (by gcongr : _ ≤ U+(markCap+d+1)*d).trans hrow
          rw [hEq]
          exact hc.trans hE
        · intro j hj hj' hJ hmark'
          exact hcase ⟨j,hj',⟨by simp [wel,windowEligible,hj,hj',hstart,hJ],hmark'⟩⟩
    have hfac := (seedBlock_factor_contracts P.hp P.hd E hhalf).1
    have hfac' : (1-seedSuccessFloor d/2)+seedSuccessFloor d/2*(1-p)^(length-E) ≤
        1-(seedSuccessFloor d/2)*(1-Real.exp (-1/2)) := by
      dsimp [length] at *
      linarith only [hfac]
    exact (measure_mono_ae hincl).trans (hstep.trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hfac')))
  · exact (hpos (seedSuccessFloor_bounds P.hd).1).elim

/-- Iterate the long-block contraction on the true capped physical
walk. Each failure used in the next conditioning is already recorded
by the next block boundary. -/
theorem blocksFailure_le (Q : LongRootBox d B) {p : ℝ} (P : LongRootScale Q p)
    (count markCap E : ℕ) (hfit : (2*d+3)*seedScale p ≤ clock p) (hhalf : 2*E ≤ seedScale p)
    (hc : ∀ k < count, let U := (k*(2*clock p)+2*clock p)/B+5*d*markCap+3
      2*(U+markCap+2) ≤ seedScale p ∧ U+(markCap+d+1)*d ≤ P.rowsCap ∧
      (markCap+1+U*(U+(markCap+1)*d))*Fintype.card (Port d) ≤ E) :
    let failure := fun j => blockFailure Q p (j*(2*clock p)) markCap
    Coefficient.markedEnvironmentLaw d p (allBlocksFail failure 0 count) ≤
      (ENNReal.ofReal (1-(seedSuccessFloor d/2)*(1-Real.exp (-1/2))))^count := by
  intro failure
  let μ := Coefficient.markedEnvironmentLaw d p
  have hp (k : ℕ) (hk : k < count) :
      μ (allBlocksFail failure 0 k ∩ failure (0+k)) ≤ μ (allBlocksFail failure 0 k) *
      ENNReal.ofReal (1-(seedSuccessFloor d/2)*(1-Real.exp (-1/2))) := by
    have hr : linkedHistoryEvent Q.links Q.start (k*(2*clock p)) (allBlocksFail failure 0 k) := by
      intro η ξ h
      refine forall_congr' fun j => imp_congr_right fun hj => ?_
      have he : (0+j)*(2*clock p)+2*clock p ≤ k*(2*clock p) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      exact ((cappedRootLive_history _ Q.links Q.start _ markCap).mono_time he) h
    obtain ⟨hB,hR,hE⟩ := hc k hk
    simpa only [Nat.zero_add,failure] using blockFailure_le Q P (k*(2*clock p)) markCap E
      (allBlocksFail failure 0 k) hr hfit hhalf hB hR hE
  simpa using allBlocksFail_mul μ failure 0 count _ hp

end LongRootScale

end LorentzMirror.Escape.RootLate
