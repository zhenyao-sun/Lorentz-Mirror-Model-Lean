import LorentzMirror.Escape.RootLate.RetainedSeedSurvival
import LorentzMirror.Escape.RootLate.SeedIncidenceClear

open MeasureTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ} {region : Finset (Site d)}

noncomputable def linkedSuccessfulSurvivor (hd : 2 ≤ d) (L : ExteriorLinks ↥region d)
    (start a : GridState region) (η : MarkedEnvironment d) (N : ℕ)
    (lo hi : ℤ) (p : ℝ) (n : ℕ) : Set (MarkedEnvironment d) :=
  let axis := Equiv.swap (⟨d-1,by omega⟩ : Fin d) a.2.1
  let forward := fartherAxisSigns axis lo hi a.1.val
  let first : Fin d := ⟨0,by omega⟩
  let v := trialPort axis forward first
  let allowed := actualSeedLengths axis a.1.val forward (linkedOldLinePairs L start η N)
    (insert 0 (linkedKnownMarks L start η N)) p
  {ξ | ∃ (len : Fin d → ℕ) (hl : ∀ j, 0 < len j) (y : GridState region),
    (∀ j, len j ∈ allowed j) ∧
    y.1.val = seedEndpoint a.1.val axis forward len + v.displacement ∧ y.2 = v.opposite ∧
    ξ ∈ frozenSurvivalEvent Subtype.val L y
      (successfulSeedRecord axis a.1.val forward a.2.opposite first len hl
        (linkedDepartureCylinder L start (linkedAnswer L start η) N)) n []}

theorem linkedSuccessfulSurvivor_le
    (hd : 2 ≤ d) (hB : 0 < B)
    (low : Site d) (sign : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low sign B, z ∈ keep)
    (j : Fin d) (arms : Finset (Row hB j))
    (hkill : ∀ r ∈ arms, (gridExteriorLinks low sign ω keep).move
      (rowPoint hB j ((routedPhysicalGrid hB low sign ω keep hkeep).order j) r ⟨B-1,by omega⟩,
        ((routedPhysicalGrid hB low sign ω keep hkeep).port j).opposite) = none)
    {p α κ H : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3)) (hα : 0 < α) (hκ : 0 < κ)
    (hH : 1024*rootResolventConstant d κ+2 ≤ H)
    (hm : 1 ≤ p*B) (hm' : p*B ≤ 2*H^4) (hcoverage : κ/(p*B) ≤ α)
    (hground : α * Fintype.card (Grid d B) ≤ (RoutedRows.groundSites hB j arms).card)
    (start a : GridState (gridRegion low sign B)) (η : MarkedEnvironment d)
    (hη : ValidMarks η) (N : ℕ) (lo hi : ℤ)
    (hregion : ∀ z, z ∈ gridRegion low sign B ↔ inCoordinateBox lo hi z)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ hi-lo)
    (cap turnCap repeatCap rowsCap : ℕ) (hcap : cap+1 < B) (hroomCap : 3*(cap:ℤ) ≤ hi-lo) :
    let L := physicalExteriorLinksWithin (gridRegion low sign B) ω keep
    let U := rowsCap+(2+d)*turnCap+2
    let n := ⌈H^14/p⌉₊
    let S := seedAtomConstant d
    let Pre := linkedDepartureCylinder L start (linkedAnswer L start η) N
    let flagged := Pre.event ∩ {ξ | (ξ a.1.val).1 = true}
    let μ := Coefficient.markedEnvironmentLaw d p
    linkedState L start η N = some a → η ∈ linkedSeedEligible L start N →
    2*((linkedOldLinePairs L start η N).card+(insert 0 (linkedKnownMarks L start η N)).card+1)
      ≤ seedScale p →
    (linkedUsedRows L start η N).card+((linkedKnownMarks L start η N).card+d+1)*d ≤ rowsCap →
    U*U*Fintype.card (Port d)+1 ≤ repeatCap →
    (μ (linkedSuccessfulSurvivor hd L start a η N lo hi p n)).toReal ≤
      (μ (flagged ∩ linkedTrialFamily hd L start a η N lo hi p)).toReal *
      ((1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d)) +
        ((n:ℝ)+1)*(1-p/2)^(cap+1)+(1+p)^n/(2:ℝ)^(turnCap+1) +
        6*((turnCap:ℝ)+1)*(U:ℝ)*p+2*p*repeatCap+
        n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*S*p^(d+1)) := by
  intro L U n S Pre flagged μ ha hel hb hrows hrepeat
  let first : Fin d := ⟨0,by omega⟩
  let last : Fin d := ⟨d-1,by omega⟩
  let axis := Equiv.swap last a.2.1
  let forward := fartherAxisSigns axis lo hi a.1.val
  let v := trialPort axis forward first
  let allowed := actualSeedLengths axis a.1.val forward (linkedOldLinePairs L start η N)
    (insert 0 (linkedKnownMarks L start η N)) p
  let I := ∀ i, ↥(allowed i)
  let len (i : I) := fun k => (i k).val
  let pos (i : I) (k : Fin d) : 0 < len i k :=
    ((actualSeed_choice_bounds axis a.1.val forward _ _ hp hb k).2 _ (i k).property).1
  have hlen (i : I) (k : Fin d) : len i k ≤ 2*seedScale p :=
    ((actualSeed_choice_bounds axis a.1.val forward _ _ hp hb k).2 _ (i k).property).2.1
  let xy (i : I) := seedEndpoint a.1.val axis forward (len i) + v.displacement
  have hroom (i : I) (k : ℕ) (hk : k ≤ cap) :
      seedEndpoint a.1.val axis forward (len i) + (k+1) • v.displacement ∈ gridRegion low sign B :=
    (hregion _).mpr (fartherSeed_continuation_cap_room (by omega) axis lo hi _ ((hregion _).mp a.1.property)
      (seedScale p) cap hwidth hroomCap (len i) (pos i) (hlen i) k hk)
  let y (i : I) : GridState (gridRegion low sign B) :=
    (⟨xy i,by simpa [xy] using hroom i 0 (Nat.zero_le _)⟩,v.opposite)
  let D (i : I) := successfulSeedRecord axis a.1.val forward a.2.opposite first (len i) (pos i) Pre
  let T (i : I) := trialEvent axis a.1.val forward a.2.opposite first (len i) (pos i)
  have hD (i : I) : (D i).event = flagged ∩ T i := by
    rw [show (D i).event = Pre.event ∩ T i from successfulSeedRecord_event _ _ _ _ _ _ _ _]
    ext ξ
    exact ⟨fun h => ⟨⟨h.1,h.2.1.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have hTrial : linkedTrialFamily hd L start a η N lo hi p = ⋃ i : I, T i := by
    ext ξ
    constructor
    · rintro ⟨l,hl,hp',ht⟩
      exact Set.mem_iUnion.mpr ⟨fun k => ⟨l k,hl k⟩,ht⟩
    · intro h
      obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp h
      exact ⟨len i,fun k => (i k).property,pos i,hi'⟩
  have hEvent : linkedSuccessfulSurvivor hd L start a η N lo hi p n =
      ⋃ i : ↥(Finset.univ : Finset I), frozenSurvivalEvent Subtype.val L (y i.val) (D i.val) n [] := by
    ext ξ
    constructor
    · rintro ⟨l,hl,b,hm',hb₁,hb₂,hξ⟩
      let i : I := fun k => ⟨l k,hm' k⟩
      have he : b = y i := Prod.ext (Subtype.ext hb₁) hb₂
      subst b
      exact Set.mem_iUnion.mpr ⟨⟨i,Finset.mem_univ _⟩,hξ⟩
    · intro h
      obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp h
      exact ⟨len i.val,pos i.val,y i.val,fun k => (i.val k).property,rfl,rfl,hi'⟩
  have hpair' : Pairwise fun i k : I => Disjoint (D i).event (D k).event := by
    intro i k hn
    have hl : len i ≠ len k := fun he => hn (funext fun x => Subtype.ext (congrFun he x))
    rw [hD,hD]
    exact (trialEvent_disjoint axis a.1.val forward a.2.opposite first _ _ hl).mono
      Set.inter_subset_right Set.inter_subset_right
  have htot : (μ (flagged ∩ linkedTrialFamily hd L start a η N lo hi p)).toReal = ∑ i : I, (D i).mass p := by
    rw [hTrial,Set.inter_iUnion]
    simp_rw [← hD]
    rw [measure_iUnion hpair' (fun i => (D i).measurableSet_event),tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  by_cases hf : μ flagged = 0
  · have hz : μ (linkedSuccessfulSurvivor hd L start a η N lo hi p n) = 0 := by
      apply le_antisymm _ zero_le
      refine (measure_mono (show linkedSuccessfulSurvivor hd L start a η N lo hi p n ⊆ flagged from ?_)).trans_eq hf
      rw [hEvent]
      intro ξ hξ
      obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hξ
      have hh := hi'.1
      rw [hD] at hh
      exact hh.1
    rw [hz,ENNReal.toReal_zero,show μ (flagged ∩ linkedTrialFamily hd L start a η N lo hi p) = 0 from
      le_antisymm ((measure_mono (Set.inter_subset_left : flagged ∩ linkedTrialFamily hd L start a η N lo hi p ⊆ flagged)).trans_eq hf) zero_le]
    simp
  have hf' : 0 < (μ flagged).toReal := ENNReal.toReal_pos hf (measure_ne_top _ _)
  have hPre : 0 < Pre.mass p := by
    apply hf'.trans_le
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hw := actualLinkedSeed_success hp hd L start a η hη N ha hel axis forward
    (by simp [axis,last]) hb hPre
  change seedSuccessFloor d ≤ ∑ i : I, (D i).mass p / (μ flagged).toReal ∧
    ∀ z, (∑ i : I, if xy i = z then (D i).mass p / (μ flagged).toReal else 0) /
      (∑ i : I, (D i).mass p / (μ flagged).toReal) ≤ S * p^d at hw
  have htotal : 0 < ∑ i : I, (D i).mass p := by
    have h := (seedSuccessFloor_bounds hd).1.trans_le hw.1
    rw [← Finset.sum_div] at h
    exact (div_pos_iff.mp h).resolve_right (fun hh => hh.2.not_gt hf') |>.1
  have hatom (b : GridState (gridRegion low sign B)) :
      (∑ i : I, if y i = b then (D i).mass p else 0) ≤ S*(∑ i : I,(D i).mass p)*p^d := by
    have h := hw.2 b.1.val
    have he (i : I) : (if xy i = b.1.val then (D i).mass p / (μ flagged).toReal else 0) =
        (if xy i = b.1.val then (D i).mass p else 0)/(μ flagged).toReal := by
      by_cases hh : xy i = b.1.val <;> simp [hh]
    simp_rw [he,← Finset.sum_div,div_div_div_cancel_right₀ hf'.ne'] at h
    have h' := (div_le_iff₀ htotal).mp h
    refine (Finset.sum_le_sum (g := fun i : I => if xy i = b.1.val then (D i).mass p else 0) (fun i _ => ?_)).trans
      (h'.trans_eq (by ring))
    by_cases he : y i = b
    · have hp' : xy i = b.1.val := congrArg (fun r : GridState (gridRegion low sign B) => r.1.val) he
      rw [if_pos he,if_pos hp']
    · rw [if_neg he]
      split <;> exact (by first | exact ENNReal.toReal_nonneg | exact le_rfl)
  let s := fun i : I => seededTape axis a.1.val forward (len i) (pos i) L start
    (linkedAnswer L start η) N (y i) (linkedUsedRows L start η N)
  have hnew (i : I) : seedEndpoint a.1.val axis forward (len i) (axis last) ∉
      forbiddenCoordinates (linkedOldLinePairs L start η N)
        (insert 0 (linkedKnownMarks L start η N)) a.1.val (axis last) := by
    have h := ((actualSeed_choice_bounds axis a.1.val forward _ _ hp hb last).2 _ (i last).property).2.2
    simpa [seedEndpoint,signedOffset,apply_ite] using h
  have hlast : last ≠ first := by intro he; have := congrArg Fin.val he; dsimp [last,first] at this; omega
  have hret (i : I) : ∃ r, TapeIncidenceInvariant L cap (s i) r :=
    actualSeedTape_incidence_initial (by omega) axis a.1.val forward (len i) (pos i) last hlast
      low sign ω keep hkeep start (y i) η N cap rfl rfl (hnew i) (hroom i)
  let retired := fun i => (hret i).choose
  have hAll (i : I) : (s i).lastTurn = none ∧ (s i).elapsed = 0 ∧ (s i).turns = 0 ∧
      (s i).rows.card ≤ rowsCap ∧ TapeReportInvariant L cap (s i) (D i) ∧
      TapeIncidenceInvariant L cap (s i) (retired i) ∧ TapeBlankWitness (s i) (D i) := by
    refine ⟨rfl,rfl,rfl,(actualSeedTape_rows_card axis _ forward _ _ L start _ η N).trans hrows,?_,
      (hret i).choose_spec,actualSeedTape_blankWitness axis _ forward _ _ L start _ η hη N _ _⟩
    apply actualSeedTape_initial (by omega) axis a.1.val forward (len i) (pos i) last hlast
      low sign ω keep hkeep start (y i) η hη N cap a.2.opposite rfl rfl _ (hroom i)
    intro z hz he
    apply hnew i
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨z,Finset.mem_insert_of_mem hz,he⟩))
  rw [hEvent,htot]
  exact retainedSeedSurvival_le Finset.univ hd hB low sign ω keep hkeep j arms hkill
    ⟨hp.1,hp.2.trans (by norm_num)⟩ hα hκ (by unfold S seedAtomConstant; positivity) hH hm hm' hcoverage
    hground cap turnCap repeatCap rowsCap hcap s D retired
    (fun _ _ hn => hpair' (fun he => hn (Subtype.ext he))) hrepeat (fun i _ => hAll i) htotal hatom

end LorentzMirror.Escape.RootLate
