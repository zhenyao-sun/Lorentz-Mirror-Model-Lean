import LorentzMirror.Homogenization.RareRoot.PlantedIncidenceRecord
import LorentzMirror.Homogenization.RareRoot.PlantedRootWindow

open Filter MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

private theorem conditional_finiteFlag_transfer {X J Off : Type*}
    [MeasurableSpace X] [Finite J] [Finite Off]
    (ν : Measure X) (S : Set X) (hS : MeasurableSet S)
    (u v : X → Off → Bool) (hu : Measurable u) (hv : Measurable v)
    (F G : X → J → Fin 2) (assemble : (Off → Bool) → J → Fin 2)
    (hF : ∀ x ∈ S, F x = assemble (u x)) (hG : ∀ x, G x = assemble (v x))
    (hpat : ∀ p : Off → Bool, ν[{x | ∀ i, u x i = p i} | S] =
      ν {x | ∀ i, v x i = p i}) (test : Set (J → Fin 2)) :
    ν[F ⁻¹' test | S] = ν (G ⁻¹' test) := by
  have hmaps : (ν[|S]).map u = ν.map v := by
    apply Measure.ext_of_singleton
    intro p
    rw [Measure.map_apply hu (measurableSet_singleton _),
      Measure.map_apply hv (measurableSet_singleton _)]
    simpa only [preimage,mem_singleton_iff,funext_iff] using hpat p
  have he : S ∩ F ⁻¹' test = S ∩ u ⁻¹' (assemble ⁻¹' test) := by
    ext x
    constructor <;> rintro ⟨hx,hy⟩
    · exact ⟨hx,by simpa only [mem_preimage,← hF x hx] using hy⟩
    · exact ⟨hx,by simpa only [mem_preimage,hF x hx] using hy⟩
  have hG' : G ⁻¹' test = v ⁻¹' (assemble ⁻¹' test) := by
    ext x
    simp only [mem_preimage,hG]
  have ht : MeasurableSet (assemble ⁻¹' test) := (Set.to_countable _).measurableSet
  rw [cond_apply hS,he,← cond_apply hS,hG',← Measure.map_apply hu ht,hmaps,Measure.map_apply hv ht]

/-- A common conditional law for the entire finite signed-incidence word
at fixed escaping geometry. The names are the exact decoration flags. -/
theorem plantedThreshold_jointIncidence_eventually {J : Type} [Fintype J]
    (L M K h : ℝ) (g : AnchorGeometrySample b d) (root : State d)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (anchorGeometryDigits g) n)
    (hroot : Nonreturning (fun x => (g.2 x).2) root)
    (hfirst : ∀ a, Nonreturning (fun x => (g.2 x).2) a →
      ∃ n, 0 < n ∧ (stateAt (fun x => (g.2 x).2) a n).1 ∈
        zeroCutMarkedGridCore (B := B) L M K h (fun x => (g.2 x).1)
          (fun x => (g.2 x).2) (anchorGeometryDigits g))
    (q : J → RootedIncidenceIndex d) :
    ∀ᵐ u ∂latticeThresholdLaw d, ∀ᶠ n in atTop, ∀ test : Set (J → Fin 2),
      let s : RootedGridSample b d := (g.1,g.2,forceRootCut (physicalBond root) (thresholdCuts (rates n) u))
      let S := {bits | rootedOutgoingCutSource rank root (s,bits) ∧
        rootedOutgoingCutSource rank (reverseState root) (s,bits)}
      (commonSignLaw d)[(fun bits i => rootedDecorationFlag (B := B) L M K h rank
        (s,bits) (incidenceFlagName (q i))) ⁻¹' test | S] =
      commonSignLaw d ((fun bits i => plantedIncidenceFlag (fun x => (g.2 x).2)
        (zeroCutMarkedGridCore (B := B) L M K h (fun x => (g.2 x).1)
          (fun x => (g.2 x).2) (anchorGeometryDigits g)) root rank bits (q i)) ⁻¹' test) := by
  classical
  let ω : Environment d := fun x => (g.2 x).2
  let C := zeroCutMarkedGridCore (B := B) L M K h (fun x => (g.2 x).1) ω (anchorGeometryDigits g)
  let a i := incidenceTail (q i)
  let corePort : PhysicalDart d → State d
    | .inl t => t
    | .inr _ => root
  let off (i : J) := ∃ t : State d, a i = .inl t ∧
    PlantedDartValid ω C root (a i) ∧ physicalBond t ∉ trajectoryBonds ω root
  let Off := {i : J // off i}
  have hinl (i : Off) : a i.val = .inl (corePort (a i.val)) := by
    obtain ⟨t,ht,_,_⟩ := i.property
    simp [ht,corePort]
  have hoff (i : Off) : physicalBond (corePort (a i.val)) ∉ trajectoryBonds ω root := by
    obtain ⟨t,ht,_,hb⟩ := i.property
    simpa [ht,corePort] using hb
  have hvalid (i : Off) : (corePort (a i.val)).1 ∈ C ∧ Nonreturning ω (corePort (a i.val)) := by
    obtain ⟨t,ht,hv,_⟩ := i.property
    rw [ht] at hv
    simpa [ht,corePort,PlantedDartValid] using hv
  let boxes n := digitRootBox B (anchorGeometryDigits g) n
  have horbit (i : J) : ∀ᵐ u ∂latticeThresholdLaw d, ∀ᶠ n in atTop, ∀ bits,
      let s : RootedSignedSample b d := ((g.1,g.2,forceRootCut (physicalBond root) (thresholdCuts (rates n) u)),bits)
      rootedOutgoingCutSource rank root s ∧ rootedOutgoingCutSource rank (reverseState root) s →
      physicalBond (corePort (a i)) ∈ trajectoryBonds ω root →
      (hasOutgoingPathWitness rank (corePort (a i)) s ↔
        plantedOrbitForward rank bits ω root (corePort (a i)) = true) := by
    by_cases hmem : physicalBond (corePort (a i)) ∈ trajectoryBonds ω root
    · filter_upwards [plantedThreshold_rootOrbit_sign_eventually g root (corePort (a i))
        hroot hmem rank hr boxes hex rates hpos hrates] with u hu
      exact hu.mono fun _ hn bits hS _ => hn bits hS
    · exact ae_of_all _ fun _ => Eventually.of_forall fun _ _ _ H => (hmem H).elim
  filter_upwards [ae_thresholdCuts_eventually_false d rates hrates,
      plantedThreshold_active_ae ω root rates hpos,ae_all_iff.mpr horbit,
      plantedThreshold_offRoot_chartPatterns_eventually L M K h g root hroot rank hr boxes hex
        rates hpos hrates (fun i : Off => corePort (a i.val)) hoff (fun i => (hvalid i).2)
        (fun i => (hvalid i).1)] with u hcuts hactive horb hpat
  let cut n := forceRootCut (physicalBond root) (thresholdCuts (rates n) u)
  let core n := infiniteMarkedGridCore (B := B) L M K h (fun x => (g.2 x).1) ω
    (anchorGeometryDigits g) (cut n)
  have hlocal t := plantedInfiniteActivity_eventually ω root t hroot boxes
    (fun n => thresholdCuts (rates n) u) hex hcuts (fun n => hactive n t)
  have hcore x := plantedInfiniteCore_eventually (B := B) L M K h
    (fun x => (g.2 x).1) ω (anchorGeometryDigits g) cut hactive hlocal x
  have hc e : ∀ᶠ n in atTop, cut n e = plantedSingleCut root e := by
    filter_upwards [hcuts e] with n hn
    simp [cut,plantedSingleCut,forceRootCut,hn]
  have hrtn (i : J) : ∀ᶠ n in atTop, PlantedDartValid ω C root (a i) →
      namedReturn ω (cut n) (core n) (a i) = namedReturn ω (plantedSingleCut root) C (a i) := by
    by_cases hv : PlantedDartValid ω C root (a i)
    · let P : PlantedChartInput ω C root := ⟨hroot,hfirst,rank,hr,fun _ => false⟩
      let dart : PlantedDart ω C root := ⟨a i,hv⟩
      have he := (plantedMatePair ω C root P.escapes P.firstHit P.rank P.rank_injective P.bits dart).property.1
      filter_upwards [eventually_namedReturn_of_some atTop ω cut (plantedSingleCut root)
        core C hc hcore (a i) _ _ he] with n hn _
      exact hn.trans he.symm
    · exact Eventually.of_forall fun _ H => (hv H).elim
  have hout (i : J) : ∀ᶠ n in atTop, ∀ bits : State d → Bool,
      let s : RootedSignedSample b d := ((g.1,g.2,cut n),bits)
      rootedOutgoingCutSource rank root s ∧ rootedOutgoingCutSource rank (reverseState root) s →
      (rootedInfiniteArrowName (B := B) L M K h rank s (a i) ↔
        PlantedDartValid ω C root (a i) ∧
          if hI : off i then
            rootedInfiniteArrowName (B := B) L M K h rank s (.inl (corePort (a i)))
          else plantedDartForward rank (fun _ => false) ω root (a i) = true) := by
    generalize he : a i = dart
    cases dart with
    | inl t =>
      filter_upwards [hcore t.1,hlocal t,horb i] with n hn ht hb
      intro bits
      dsimp only
      intro hsource
      have heP : corePort (a i) = t := by rw [he]
      have hgate : rootedInfiniteArrowName (B := B) L M K h rank ((g.1,g.2,cut n),bits) (.inl t) ↔
          t.1 ∈ C ∧ Nonreturning ω t ∧ hasOutgoingPathWitness rank t ((g.1,g.2,cut n),bits) := by
        simp only [rootedInfiniteArrowName,rootedInfiniteChart,mem_infinitePhysicalOutgoingPorts_iff,
          decide_eq_true_eq]
        exact and_congr hn (and_congr ht Iff.rfl)
      rw [hgate]
      by_cases hv : PlantedDartValid ω C root (.inl t)
      · simp only [PlantedDartValid] at hv ⊢
        simp only [hv.1,hv.2,true_and]
        by_cases hi : off i
        · rw [dite_eq_left hi]
        · rw [dif_neg hi]
          have hmem : physicalBond t ∈ trajectoryBonds ω root :=
            Classical.byContradiction fun hm => hi ⟨t,he,he ▸ hv,hm⟩
          have hbm := hb bits hsource (heP ▸ hmem)
          rw [heP] at hbm
          have hsign : plantedOrbitForward rank bits ω root t =
              plantedOrbitForward rank (fun _ => false) ω root t := by
            unfold plantedOrbitForward
            simp [hmem]
          exact hbm.trans (by rw [hsign]; rfl)
      · exact ⟨fun h => (hv ⟨h.1,h.2.1⟩).elim,fun h => (hv h.1).elim⟩
    | inr t =>
      filter_upwards [hc (physicalBond t)] with n hn
      intro bits
      dsimp only
      intro hsource
      have hi : ¬ off i := by rintro ⟨v,hv,_,_⟩; rw [he] at hv; cases hv
      rw [dif_neg hi]
      change rootedOutgoingCutSource rank t ((g.1,g.2,cut n),bits) ↔ physicalBond t = physicalBond root ∧ true = true
      constructor
      · intro H
        exact ⟨(plantedSingleCut_eq_true root _).mp (hn.symm.trans H.1),rfl⟩
      · intro H
        rcases (plantedSingleCut_half root t).mp ((plantedSingleCut_eq_true root _).mpr H.1) with rfl | rfl
        · exact hsource.1
        · exact hsource.2
  -- A word is assembled from the off-root sign vector, deterministic
  -- source-ray signs, and fixed valid return labels.
  let assemble (v : Off → Bool) (i : J) :=
    rootedFlagBit (PlantedDartValid ω C root (a i) ∧
      (if hI : off i then v ⟨i,hI⟩ = true else
        plantedDartForward rank (fun _ => false) ω root (a i) = true) ∧
      match q i with
      | .inl (e,t) => ∃ m, namedReturn ω (plantedSingleCut root) C e = some (m,t)
      | .inr _ => True)
  filter_upwards [eventually_all.mpr hrtn,eventually_all.mpr hout,hpat] with n hret hname hp test
  let s : RootedGridSample b d := (g.1,g.2,cut n)
  let S := {bits | rootedOutgoingCutSource rank root (s,bits) ∧
    rootedOutgoingCutSource rank (reverseState root) (s,bits)}
  let U (bits : State d → Bool) (i : Off) :=
    decide (rootedInfiniteArrowName (B := B) L M K h rank (s,bits) (.inl (corePort (a i.val))))
  let V (bits : State d → Bool) (i : Off) := plantedOrbitForward rank bits ω root (corePort (a i.val))
  have hgateSet (t : State d) : MeasurableSet {bits | rootedOutgoingCutSource rank t (s,bits)} :=
    (MeasurableSet.const (sampleCut s (physicalBond t) = true)).inter
      ((measurable_const.prodMk measurable_id) (measurableSet_hasOutgoingPathWitness rank t)).compl
  have hS : MeasurableSet S := (hgateSet root).inter (hgateSet (reverseState root))
  have hU : Measurable U := measurable_pi_iff.mpr fun i => by
    have hm : Measurable (Prod.mk s : (State d → Bool) → RootedSignedSample b d) :=
      measurable_const.prodMk measurable_id
    have he := hm (measurableSet_rootedInfiniteArrowName (B := B) (b := b)
      L M K h rank (.inl (corePort (a i.val))))
    have heq : (fun bits => U bits i) = fun bits =>
        if rootedInfiniteArrowName (B := B) L M K h rank (s,bits) (.inl (corePort (a i.val)))
          then true else false := by
      funext bits
      by_cases hbit : rootedInfiniteArrowName (B := B) L M K h rank (s,bits) (.inl (corePort (a i.val))) <;>
        simp [U,hbit]
    rw [heq]
    exact measurable_const.ite he measurable_const
  have hV : Measurable V := measurable_pi_iff.mpr fun i =>
    (measurable_plantedOrbitForward rank hr root (corePort (a i.val))).comp (measurable_const.prodMk measurable_id)
  have hpattern (pat : Off → Bool) : (commonSignLaw d)[{bits | ∀ i, U bits i = pat i} | S] =
      commonSignLaw d {bits | ∀ i, V bits i = pat i} := by
    have he : {bits | ∀ i, U bits i = pat i} =
        {bits | ∀ i, rootedInfiniteArrowName (B := B) L M K h rank (s,bits) (.inl (corePort (a i.val))) ↔
          pat i = true} := by
      ext bits
      apply forall_congr'
      intro i
      cases pat i <;> simp [U]
    rw [he]
    exact hp pat
  refine conditional_finiteFlag_transfer _ S hS U V hU hV _ _ assemble ?_ ?_ hpattern test
  · intro bits hSB
    funext i
    have hgate := hname i bits hSB
    have hgate' : rootedInfiniteArrowName (B := B) L M K h rank (s,bits) (a i) ↔
        PlantedDartValid ω C root (a i) ∧ (if hI : off i then U bits ⟨i,hI⟩ = true else
          plantedDartForward rank (fun _ => false) ω root (a i) = true) := by
      simpa [U] using hgate
    change rootedDecorationFlag (B := B) L M K h rank (s,bits) (incidenceFlagName (q i)) = assemble (U bits) i
    cases hq : q i with
    | inr ar =>
      have htail : a i = ar := by simp [a,hq,incidenceTail]
      rw [← htail]
      simp only [incidenceFlagName,rootedOutgoingFlag,rootedDecorationFlag]
      apply rootedFlagBit_congr
      simpa [assemble,hq] using hgate'
    | inl pair =>
      rcases pair with ⟨ar,t⟩
      have htail : a i = ar := by simp [a,hq,incidenceTail]
      rw [← htail]
      simp only [incidenceFlagName,rootedArrivalFlag,rootedDecorationFlag]
      apply rootedFlagBit_congr
      simp only [assemble,hq,← htail]
      rw [hgate']
      constructor
      · rintro ⟨⟨hv,sg⟩,hend⟩
        have hn := hret i hv
        let P : PlantedChartInput ω C root := ⟨hroot,hfirst,rank,hr,fun _ => false⟩
        let dart : PlantedDart ω C root := ⟨a i,hv⟩
        have he := (plantedMatePair ω C root P.escapes P.firstHit P.rank P.rank_injective P.bits dart).property.1
        change ((namedReturn ω (cut n) (core n) (a i)).map Prod.snd).getD (a i) = t at hend
        rw [hn,he] at hend
        simp only [Option.map_some,Option.getD_some] at hend
        exact ⟨hv,sg,_,hend ▸ he⟩
      · rintro ⟨hv,sg,m,ht⟩
        refine ⟨⟨hv,sg⟩,?_⟩
        change ((namedReturn ω (cut n) (core n) (a i)).map Prod.snd).getD (a i) = t
        rw [hret i hv,ht]
        rfl
  · intro bits
    funext i
    change plantedIncidenceFlag ω C root rank bits (q i) = assemble (V bits) i
    apply rootedFlagBit_congr
    have he (hv : PlantedDartValid ω C root (a i)) :
        (plantedDartForward rank bits ω root (a i) = true) ↔
        (if hI : off i then V bits ⟨i,hI⟩ = true
          else plantedDartForward rank (fun _ => false) ω root (a i) = true) := by
      by_cases hi : off i
      · rw [dif_pos hi]
        obtain ⟨t,ht,_,_⟩ := hi
        simp [V,ht,corePort,plantedDartForward]
      · rw [dif_neg hi]
        generalize ht : a i = dart at *
        cases dart with
        | inr t => rfl
        | inl t =>
          have hm : physicalBond t ∈ trajectoryBonds ω root :=
            Classical.byContradiction fun hb => hi ⟨t,ht,ht.symm ▸ hv,hb⟩
          unfold plantedDartForward plantedOrbitForward
          simp [hm]
    exact and_congr_right fun hv => and_congr_left' (he hv)

end LorentzMirror.Homogenization
