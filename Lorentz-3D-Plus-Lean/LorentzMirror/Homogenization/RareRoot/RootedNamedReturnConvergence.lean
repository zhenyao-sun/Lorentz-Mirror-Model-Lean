import LorentzMirror.Homogenization.RareRoot.RootedGroundedMeasurable
import LorentzMirror.Homogenization.RareRoot.RootedPathReachability

open LorentzMirror.Moments LorentzMirror.Retention
open MeasureTheory Filter Set
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

local instance groundedReturnConv0 : MeasurableSpace (PhysicalDart d) := ⊤
local instance groundedReturnConv1 : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance groundedReturnConv2 : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance groundedReturnConv3 : MeasurableSingletonClass (Option (ℕ × PhysicalDart d)) := ⟨fun _ => trivial⟩

/-- Finite first-return readout at a fixed physical name, computed
from the precise rooted box and the actual retained core. -/
noncomputable def rootedFiniteNamedReturn (L M K h : ℝ) (n : ℕ) (a : PhysicalDart d)
    (z : RootedGridSample b d) : Option (ℕ × PhysicalDart d) :=
  let V : CutVolume d := ⟨digitRootBox B (sampleDigits z) n,sampleCut z⟩
  let C := finiteMarkedGridCore (B := B) L M K h (sampleMark z) (sampleMatching z)
    (sampleDigits z) (sampleCut z) n
  namedReturn (sampleMatching z) (finiteBoxCut V) C a

noncomputable def rootedInfiniteNamedReturn (L M K h : ℝ) (a : PhysicalDart d)
    (z : RootedGridSample b d) : Option (ℕ × PhysicalDart d) :=
  let C := infiniteMarkedGridCore (B := B) L M K h (sampleMark z) (sampleMatching z)
    (sampleDigits z) (sampleCut z)
  namedReturn (sampleMatching z) (sampleCut z) C a

theorem measurable_rootedFiniteNamedReturn (L M K h : ℝ) (n : ℕ) (a : PhysicalDart d) :
    Measurable (rootedFiniteNamedReturn (B := B) (b := b) L M K h n a) := by
  have hc : Measurable (fun z : RootedGridSample b d =>
      finiteBoxCut (CutVolume.mk (digitRootBox B (sampleDigits z) n) (sampleCut z))) := by
    apply measurable_pi_iff.mpr
    intro e
    exact (((measurable_pi_apply e).comp measurable_sampleCut).ite
      (measurableSet_sampleBox_containsBond (B := B) n e) measurable_const)
  exact measurable_namedReturn measurable_sampleMatching hc
    (fun x => measurableSet_finiteMarkedGridCore (B := B) L M K h n x) measurable_const

theorem measurable_rootedInfiniteNamedReturn (L M K h : ℝ) (a : PhysicalDart d) :
    Measurable (rootedInfiniteNamedReturn (B := B) (b := b) L M K h a) :=
  measurable_namedReturn measurable_sampleMatching measurable_sampleCut
    (fun x => measurableSet_infiniteMarkedGridCore (B := B) L M K h x) measurable_const

private theorem measurableSet_eventually_eq_countable
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableEq Y]
    (F : ℕ → Ω → Y) (G : Ω → Y) (hF : ∀ n, Measurable (F n)) (hG : Measurable G) :
    MeasurableSet {z | ∀ᶠ n in atTop, F n z = G z} := by
  rw [show {z | ∀ᶠ n in atTop, F n z = G z} =
    ⋃ m : ℕ, ⋂ n : ℕ, ⋂ _ : m ≤ n, {z | F n z = G z} by
      ext z
      simp [eventually_atTop]]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (hF n) hG

/-- Each actual named first-return readout stabilizes jointly on the
original rooted marked-and-cut law. This includes genuine terminal
sources and retained active port names and requires no sign choice. -/
theorem rootedNamedReturn_eventually_joint_ae (L M K h : ℝ)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂(gridDigitLaw b d).prod (markedCutSampleLaw d p rate),
      ∀ a : PhysicalDart d, NamedPathActive (sampleMatching z) (sampleCut z) a →
        namedTurn (sampleMatching z)
          (infiniteMarkedGridCore (B := B) L M K h (sampleMark z) (sampleMatching z)
            (sampleDigits z) (sampleCut z)) a = a →
        ∀ᶠ n in atTop, rootedFiniteNamedReturn (B := B) L M K h n a z =
          rootedInfiniteNamedReturn (B := B) L M K h a z := by
  let Ω := RootedGridSample b d
  let C (z : Ω) := infiniteMarkedGridCore (B := B) L M K h (sampleMark z) (sampleMatching z)
    (sampleDigits z) (sampleCut z)
  let good : Set Ω := {z | ∀ a : PhysicalDart d,
    NamedPathActive (sampleMatching z) (sampleCut z) a →
      namedTurn (sampleMatching z) (C z) a = a →
      ∀ᶠ n in atTop, rootedFiniteNamedReturn (B := B) L M K h n a z =
        rootedInfiniteNamedReturn (B := B) L M K h a z}
  have hm : MeasurableSet good := by
    rw [show good = ⋂ a : PhysicalDart d,
      ({z | NamedPathActive (sampleMatching z) (sampleCut z) a}ᶜ ∪
        {z | namedTurn (sampleMatching z) (C z) a = a}ᶜ) ∪
        {z | ∀ᶠ n in atTop, rootedFiniteNamedReturn (B := B) L M K h n a z =
          rootedInfiniteNamedReturn (B := B) L M K h a z} by
      ext z
      simp only [good,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff]
      exact forall_congr' fun a => by tauto]
    apply MeasurableSet.iInter
    intro a
    have ha : MeasurableSet {z : Ω | NamedPathActive (sampleMatching z) (sampleCut z) a} := by
      cases a with
      | inl a => exact measurableSet_sampleInfiniteActive a
      | inr a =>
        have hc : Measurable (fun z : Ω => sampleCut z (physicalBond a)) :=
          (measurable_pi_apply (physicalBond a)).comp measurable_sampleCut
        exact hc (measurableSet_singleton true)
    have ht : MeasurableSet {z : Ω | namedTurn (sampleMatching z) (C z) a = a} :=
      (measurable_namedTurn measurable_sampleMatching
        (fun x => measurableSet_infiniteMarkedGridCore (B := B) L M K h x) measurable_const)
        (measurableSet_singleton _)
    exact (ha.compl.union ht.compl).union (measurableSet_eventually_eq_countable _ _
      (fun n => measurable_rootedFiniteNamedReturn (B := B) L M K h n a)
      (measurable_rootedInfiniteNamedReturn (B := B) L M K h a))
  change ∀ᵐ z ∂_, z ∈ good
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)] with digits hd
  have hs : MeasurableSet (Prod.mk digits ⁻¹' good) := (measurable_const.prodMk measurable_id) hm
  apply (Measure.ae_prod_iff_ae_ae hs).mpr
  refine ae_of_all _ fun η => ?_
  let D := fun j k => digits (j,k)
  let ω := fun y => (η y).2
  let mark := fun y => (η y).1
  let boxes := digitRootBox B D
  let A cut := infiniteMarkedGridCore (B := B) L M K h mark ω D cut
  let Aₙ cut n := finiteMarkedGridCore (B := B) L M K h mark ω D cut n
  filter_upwards [markedGridCore_eventually_ae (B := B) L M K h mark ω D (NeZero.pos b) rate hpos hd,
    all_active_namedAssignedReturns_ae ω rate hpos] with cut hc hreturn
  intro a ha hstop
  exact namedReturn_boxMatching_eventually_eq ω cut (A cut) boxes (Aₙ cut) (fun _ => ω)
    (fun _ _ _ => rfl) hd hc a ha hstop (hreturn a ha (A cut))

/-- At fixed rate the finite rooted outgoing stars and destinations
stabilize simultaneously under the original signed law. This couples
the true finite orientations to the sign at each complete cut piece. -/
theorem ae_rootedGroundedFiniteChart_stabilizes (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      let A := rootedInfiniteChart (B := B) L M K h rank z
      let Aₙ (n : ℕ) := rootedGroundedFiniteChart (B := B) L M K h rank hr n z
      (∀ x, ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x) ∧
      ∀ x q, q ∈ A.outgoing x → ∀ᶠ n in atTop, (Aₙ n).jumpEnd (x,q) = A.jumpEnd (x,q) := by
  let γ := gridDigitLaw b d
  let ξ := markedCutSampleLaw d p rate
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hprod : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) (γ.prod ξ) := measurePreserving_fst
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1) (rootedSignedLaw b d p rate) γ :=
    measurePreserving_fst.comp hprod
  have hξ : MeasurePreserving (fun z : RootedSignedSample b d => z.1.2) (rootedSignedLaw b d p rate) ξ :=
    measurePreserving_snd.comp hprod
  filter_upwards [hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)),
    hprod.quasiMeasurePreserving.ae (markedGridCore_eventually_joint_ae (B := B) L M K h hb p rate hpos),
    hξ.quasiMeasurePreserving.ae (markedActivity_universal_stabilization_ae p rate hpos),
    ae_rootedSigned_fullNamedWitness (b := b) (d := d) p rate hpos,
    hprod.quasiMeasurePreserving.ae (rootedNamedReturn_eventually_joint_ae (B := B) L M K h hb p rate hpos)]
    with z hex hcore hact hpaths hret
  intro A Aₙ
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  let boxes := digitRootBox B (sampleDigits z.1)
  let C := rootedInfiniteCore (B := B) L M K h z
  let Cₙ (n : ℕ) := rootedCurrentCore (B := B) L M K h n z
  let V (n : ℕ) := rootedCurrentVolume (B := B) n z
  let s (n : ℕ) := rootedCurrentSigns (B := B) rank hr n z
  let O (n : ℕ) := (V n).orientationFromSigns ω (Cₙ n) (s n)
  let fore := sharedInfiniteForward ω cut rank z.2
  have hA : A = infinitePhysicalPortWalkChart ω cut C fore :=
    rootedInfiniteChart_eq_shared (B := B) L M K h rank z hr hex
  have hactive (a : State d) :
      ∀ᶠ n in atTop, Active ω (keptBonds (V n).sites (V n).cuts) a ↔ Active ω (infiniteKept cut) a :=
    hact a boxes hex
  have hstar (x : Site d) :
      ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x := by
    have hp (q : Port d) :
        ∀ᶠ n in atTop, q ∈ (Aₙ n).outgoing x ↔ q ∈ A.outgoing x := by
      let a : State d := (x,q)
      by_cases hcase : x ∈ C ∧ Active ω (infiniteKept cut) a
      · let w := Classical.choice (hpaths a hcase.2)
        have hw := witness_eventually_sharedPhysicalForward ω cut rank hr z.2 boxes hex a w
        filter_upwards [hex x,hcore x,hactive a,hw] with n hn hc ha hsign
        have hc' : x ∈ Cₙ n := hc.mpr hcase.1
        obtain ⟨e,he⟩ := active_siteJump_name (V n) ω (Cₙ n) a hn hc' (ha.mpr hcase.2)
        have hs : (O n).forward e = fore a := by
          rw [show fore a = sharedPathForward rank z.2 w.first w.last from
            dif_pos (hpaths a hcase.2)]
          exact hsign (Cₙ n) e he
        change q ∈ physicalOutgoingPorts (V n) ω (Cₙ n) (O n) x ↔ q ∈ A.outgoing x
        rw [mem_physicalOutgoingPorts_iff,hA,mem_infinitePhysicalOutgoingPorts_iff]
        constructor
        · rintro ⟨j,hj⟩
          have hj' : j.val = e := Subtype.ext (Subtype.ext
            (finiteDartName_injective (V n) (hj.trans he.symm)))
          exact ⟨hcase.1,hcase.2,hs ▸ (hj' ▸ j.property)⟩
        · rintro ⟨_,_,ho⟩
          exact ⟨⟨e,hs.trans ho⟩,he⟩
      · filter_upwards [hcore x,hactive a] with n hc ha
        have hn : ¬ q ∈ (Aₙ n).outgoing x := by
          intro hq
          obtain ⟨e,he⟩ := (mem_physicalOutgoingPorts_iff (V n) ω (Cₙ n) (O n) x q).mp hq
          have hh := jump_name_site_facts (V n) ω (Cₙ n) e.val a he
          exact hcase ⟨hc.mp hh.1,ha.mp hh.2⟩
        have hm : ¬ q ∈ A.outgoing x := by
          rw [hA,mem_infinitePhysicalOutgoingPorts_iff]
          exact fun h => hcase ⟨h.1,h.2.1⟩
        exact ⟨fun h => (hn h).elim,fun h => (hm h).elim⟩
    filter_upwards [eventually_all.mpr hp] with n hn
    exact Finset.ext hn
  refine ⟨hstar,fun x q hq => ?_⟩
  have hinfo := (mem_infinitePhysicalOutgoingPorts_iff ω cut C fore x q).mp (hA ▸ hq)
  have hstop : namedTurn ω C (.inl (x,q)) = .inl (x,q) := by
    simp [namedTurn,hinfo.1]
  filter_upwards [hstar x,hret (.inl (x,q)) hinfo.2.1 hstop] with n hn he
  have hm : q ∈ (Aₙ n).outgoing x := hn.symm ▸ hq
  obtain ⟨e,he'⟩ := (mem_physicalOutgoingPorts_iff (V n) ω (Cₙ n) (O n) x q).mp hm
  have ht := namedReturn_finiteBoxCut (V n) ω (Cₙ n) e.val
  change namedReturn ω (finiteBoxCut (V n)) (Cₙ n : Set (Site d))
      (physicalArrowName (V n) ω (Cₙ n) (O n) e) = some (_,physicalArrowEnd (V n) ω (Cₙ n) (O n) e) at ht
  rw [he'] at ht
  change (physicalPortWalkChart (V n) ω (Cₙ n) (O n)).jumpEnd (x,q) = _
  rw [physicalPortWalkChart_jumpEnd (V n) ω (Cₙ n) (O n) e (x,q) he',hA]
  change physicalArrowEnd (V n) ω (Cₙ n) (O n) e = ((rootedInfiniteNamedReturn (B := B)
    L M K h (.inl (x,q)) z.1).map Prod.snd).getD (.inl (x,q))
  rw [← he]
  change _ = ((namedReturn ω (finiteBoxCut (V n)) (Cₙ n : Set (Site d)) (.inl (x,q))).map Prod.snd).getD _
  simp [ht]

/-- At every actual retained core site the grounded harmonic value
converges jointly under the fixed-rate signed law. At a terminal name
the grounding value is identically zero. -/
theorem ae_rootedGroundedFiniteValue_tendsto (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      let A := rootedInfiniteChart (B := B) L M K h rank z
      let Aₙ (n : ℕ) := rootedGroundedFiniteChart (B := B) L M K h rank hr n z
      ∀ a : PhysicalDart d, (∀ v, a = .inl v → v.1 ∈ rootedInfiniteCore (B := B) L M K h z) →
        Tendsto (fun n => groundedChartValue (Aₙ n) f a) atTop (𝓝 (groundedChartValue A f a)) := by
  filter_upwards [ae_rootedGroundedFiniteChart_stabilizes (B := B) L M K h rank hr hb p rate hpos,
    ae_rootedWalk_absorbs_all_core_sites (B := B) L M K h rank hr hb p rate hpos] with z hz habs
  intro A Aₙ a ha
  cases a with
  | inr a => exact tendsto_const_nhds
  | inl a =>
    exact chartWalkMean_tendsto_of_stabilizes A Aₙ (.inl a) (fun _ => .inl a)
      (Eventually.of_forall fun _ => rfl) hz.1 hz.2 (habs a.1 (ha a rfl) a.2) f (R := 1) (by norm_num) hf

end LorentzMirror.Homogenization
