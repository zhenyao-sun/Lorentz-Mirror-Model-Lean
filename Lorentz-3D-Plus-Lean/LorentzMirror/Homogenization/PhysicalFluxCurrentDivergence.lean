import LorentzMirror.Homogenization.PhysicalFluxArrivalMoments
import LorentzMirror.Homogenization.SourceRootedCurrent
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention LorentzMirror.Retention.ClippedProbeScale

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The outward incidence displacement, with its sign read in the
actual oriented graph even when the labelled port receives the jump. -/
noncomputable def rootedFluxForcingPort (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (i : Fin d) (z : RootedSignedSample b d) : ℝ :=
  let q : PhysicalDart d := .inl a
  if rootedFluxDart (B := B) L M K h z q then
    let dx := rootedDartPosition (rootedInfiniteArrowEnd (B := B) L M K h z q) i - realSite a.1 i
    if rootedInfiniteArrowName (B := B) L M K h rank z q then dx else -dx
  else 0

noncomputable def rootedFluxForcingAt (L M K h : ℝ) (rank : State d → ℕ)
    (x : Site d) (i : Fin d) (z : RootedSignedSample b d) : ℝ :=
  ∑ q : Port d, rootedFluxForcingPort (B := B) L M K h rank (x,q) i z

/-- The true finite coordinate forcing eventually agrees with the
infinite named forcing at every prescribed core star, including
vacancies and terminal endpoints. -/
theorem ae_rootedFluxForcing_eventually
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ (x : Site d) (i : Fin d), ∀ᶠ n in atTop,
      rootedFiniteForcingAt (B := B) L M K h rank hr n x i z =
        rootedFluxForcingAt (B := B) L M K h rank x i z := by
  haveI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hprod : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)) :=
    measurePreserving_fst
  filter_upwards [ae_rootedFluxDart_finite_iff (B := B) L M K h rank hr hb p rate hpos,
    ae_rootedFluxPairing (B := B) L M K h rank hr hb p rate hpos,
    hprod.quasiMeasurePreserving.ae (rootedNamedReturn_eventually_joint_ae (B := B) L M K h hb p rate hpos)]
    with z hf ⟨P⟩ hret
  intro x i
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  let V (n : ℕ) := rootedCurrentVolume (B := B) n z
  let C (n : ℕ) := rootedCurrentCore (B := B) L M K h n z
  let s (n : ℕ) := rootedCurrentSigns (B := B) rank hr n z
  let O (n : ℕ) := (V n).orientationFromSigns ω (C n) (s n)
  let ports (n : ℕ) := finiteCurrentPorts (V n) ω (s n) (C n) x
  let f (n : ℕ) (q : Port d) :=
    if q ∈ ports n then
      ((finiteCurrentEndpoint (V n) ω (C n) (.inl (x,q))).map (fun y =>
        let dx := rootedDartPosition y i - realSite x i
        if ((V n).exposureBoxOrientation ω (s n)).outward (x,q) then dx else -dx)).getD 0
    else 0
  have hslot (q : Port d) : ∀ᶠ n in atTop, f n q =
      rootedFluxForcingPort (B := B) L M K h rank (x,q) i z := by
    let a : State d := (x,q)
    let v : PhysicalDart d := .inl a
    by_cases ha : rootedFluxDart (B := B) L M K h z v
    · let a' := (⟨v,ha⟩ : {q : PhysicalDart d // rootedFluxDart (B := B) L M K h z q})
      have hvalid : NamedPathActive ω cut v := ha.2
      have hfixed : namedTurn ω (rootedInfiniteCore (B := B) L M K h z) v = v := by
        have hx : x ∈ rootedInfiniteCore (B := B) L M K h z := ha.1
        simp [v,a,namedTurn,hx]
      filter_upwards [hf v,hret v hvalid hfixed] with n hn hroute
      obtain ⟨e,he⟩ := hn.1.mpr ha
      have hports : q ∈ ports n :=
        (finiteCurrentPorts_iff_jumpName (V n) ω (C n) (s n) a).mpr ⟨e,he⟩
      have hsign : ((V n).exposureBoxOrientation ω (s n)).outward (x,q) ↔
          rootedInfiniteArrowName (B := B) L M K h rank z v :=
        ((jump_forward_iff_outward (V n) ω (C n) (s n) e a he).symm).trans (hn.2 e he)
      have hend : finiteCurrentEndpoint (V n) ω (C n) v =
          some (rootedInfiniteArrowEnd (B := B) L M K h z v) := by
        change (rootedFiniteNamedReturn (B := B) L M K h n v z.1).map Prod.snd = _
        rw [hroute]
        have hR := P.ret a'
        change rootedInfiniteNamedReturn (B := B) L M K h v z.1 = _ at hR
        unfold rootedInfiniteArrowEnd
        rw [hR]
        rfl
      unfold f rootedFluxForcingPort
      rw [if_pos hports,if_pos ha,hend,Option.map_some,Option.getD_some]
      simp only [hsign]
      rfl
    · filter_upwards [hf v] with n hn
      have hp : q ∉ ports n := fun he =>
        ha (hn.1.mp ((finiteCurrentPorts_iff_jumpName (V n) ω (C n) (s n) a).mp he))
      simp [f,hp,rootedFluxForcingPort,show ¬ rootedFluxDart (B := B) L M K h z (.inl (x,q)) from ha]
  filter_upwards [eventually_all.mpr hslot] with n hn
  unfold rootedFiniteForcingAt rootedFluxForcingAt finiteNamedCoordinateForce
  let g (q : Port d) :=
    ((finiteCurrentEndpoint (V n) ω (C n) (.inl (x,q))).map (fun y =>
      let dx := rootedDartPosition y i - realSite x i
      if ((V n).exposureBoxOrientation ω (s n)).outward (x,q) then dx else -dx)).getD 0
  change (∑ q ∈ ports n, g q) = _
  have hsum := Finset.sum_filter (s := (Finset.univ : Finset (Port d))) (p := fun q => q ∈ ports n) (f := g)
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter] at hsum
  exact hsum.trans (Finset.sum_congr rfl fun q _ => hn q)


/-- An eventually exact pointwise identity identifies the representative
of a strong L² limit on the original probability space. -/
private theorem ae_eq_of_Lp_eventually_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : ℕ → X → ℝ) (g : X → ℝ) (F : ℕ → Lp ℝ 2 μ) (G : Lp ℝ 2 μ)
    (hf : ∀ n, (F n : X → ℝ) =ᵐ[μ] f n)
    (hF : Tendsto F atTop (𝓝 G)) (hg : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, f n z = g z) :
    (G : X → ℝ) =ᵐ[μ] g := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨s,hs,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hlim,ae_all_iff.mpr hf,hg] with z hz hfz hgz
  have hconst : Tendsto (fun n => F (s n) z) atTop (𝓝 (g z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hs.tendsto_atTop.eventually hgz] with n he
    exact (hfz (s n)).trans he |>.symm
  exact tendsto_nhds_unique hz hconst

/-- The complete outward half-port star of the source current has
the true named coordinate forcing as its signed divergence. -/
theorem rootedFluxCurrent_portDivergence_ae
    (L K M : ℕ) (h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (x : Site d) (i : Fin d)
    (J : Port d → Lp ℝ 2 (rootedSignedLaw b d p rate))
    (hJ : ∀ q, Tendsto (fun n => (rootedFiniteResolventAt_memLp (B := B) (b := b)
      n L K M h rank hr (x,q) i p rate).toLp _) atTop (𝓝 (J q))) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, -(∑ q, J q z) =
      rootedFluxForcingAt (B := B) L M K h rank x i z := by
  let μ := rootedSignedLaw b d p rate
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let f (n : ℕ) := rootedFiniteForcingAt (B := B) (b := b) L M K h rank hr n x i
  let g := rootedFluxForcingAt (B := B) (b := b) L M K h rank x i
  let F (n : ℕ) := (rootedFiniteForcingAt_memLp (B := B) (b := b) n L K M h rank hr x i p rate).toLp (f n)
  let G : Lp ℝ 2 μ := -(∑ q, J q)
  have hF : Tendsto F atTop (𝓝 G) :=
    rootedFiniteForcingAt_tendsto_of_current (B := B) L K M h rank hr x i p rate J hJ
  have hv : (G : _ → ℝ) =ᵐ[μ] g := ae_eq_of_Lp_eventually_eq μ f g F G
    (fun n => MemLp.coeFn_toLp _) hF
    ((ae_rootedFluxForcing_eventually (B := B) L M K h rank hr hb p rate hpos).mono (fun z hz => hz x i))
  filter_upwards [hv,Lp.coeFn_neg (∑ q, J q),Lp.coeFn_fun_finsetSum Finset.univ J] with z h₁ h₂ h₃
  exact (congrArg Neg.neg h₃).symm.trans (h₂.symm.trans h₁)


/-- The actual finite currents read from the two core ends of the
same compressed jump have opposite signs. -/
private theorem rootedFiniteResolventAt_opposite
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a a' : State d) (i : Fin d) (z : RootedSignedSample b d)
    (e : (rootedCurrentVolume (B := B) n z).Jump (sampleMatching z.1)
      (rootedCurrentCore (B := B) L M K h n z))
    (he : finiteDartName (rootedCurrentVolume (B := B) n z) e.val.val = .inl a)
    (he' : finiteDartName (rootedCurrentVolume (B := B) n z)
      ((rootedCurrentVolume (B := B) n z).reverseJump
        (sampleMatching z.1) (rootedCurrentCore (B := B) L M K h n z) e).val.val = .inl a') :
    rootedFiniteResolventAt (B := B) L M K h rank hr n a i z +
      rootedFiniteResolventAt (B := B) L M K h rank hr n a' i z = 0 := by
  let V := rootedCurrentVolume (B := B) n z
  let C := rootedCurrentCore (B := B) L M K h n z
  let ω := sampleMatching z.1
  let s := rootedCurrentSigns (B := B) rank hr n z
  have ha : a.2 ∈ finiteCurrentPorts V ω s C a.1 :=
    (finiteCurrentPorts_iff_jumpName V ω C s a).mpr ⟨e,he⟩
  have ha' : a'.2 ∈ finiteCurrentPorts V ω s C a'.1 :=
    (finiteCurrentPorts_iff_jumpName V ω C s a').mpr ⟨V.reverseJump ω C e,he'⟩
  unfold rootedFiniteResolventAt
  rw [if_pos ha,if_pos ha',finiteNamedIncidenceCurrent_of_jump V ω C _ a e he,
    finiteNamedIncidenceCurrent_of_jump V ω C _ a' (V.reverseJump ω C e) he',
    V.reverseJump_reverseJump]
  ring

set_option maxHeartbeats 550000 in
/-- A common sequence of true finite currents gives an antisymmetric
limit at all core-core endpoints, and zero at vacant core half-ports. -/
theorem rootedFluxCurrent_incidence_relations_ae
    (L K M : ℕ) (h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (J : State d → Fin d → Lp ℝ 2 (rootedSignedLaw b d p rate))
    (hJ : ∀ a i, Tendsto (fun n => (rootedFiniteResolventAt_memLp (B := B) (b := b)
      n L K M h rank hr a i p rate).toLp _) atTop (𝓝 (J a i))) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      (∀ a i, ¬ rootedFluxDart (B := B) L M K h z (.inl a) → J a i z = 0) ∧
      ∀ a a' i, rootedFluxDart (B := B) L M K h z (.inl a) →
        rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' →
        J a i z + J a' i z = 0 := by
  let μ := rootedSignedLaw b d p rate
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hprod : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      μ ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)) := measurePreserving_fst
  let f (n : ℕ) (a : State d) (i : Fin d) := rootedFiniteResolventAt (B := B) (b := b) L M K h rank hr n a i
  let F (n : ℕ) (a : State d) (i : Fin d) :=
    (rootedFiniteResolventAt_memLp (B := B) (b := b) n L K M h rank hr a i p rate).toLp (f n a i)
  have hcoe : ∀ᵐ z ∂μ, ∀ n a i, F n a i z = f n a i z :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun a => ae_all_iff.mpr fun i => MemLp.coeFn_toLp _
  have hzero (a : State d) (i : Fin d) :
      ∀ᵐ z ∂μ, ¬ rootedFluxDart (B := B) L M K h z (.inl a) → J a i z = 0 := by
    obtain ⟨s,hs,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp (hJ a i)).exists_seq_tendsto_ae
    filter_upwards [hlim,hcoe,ae_rootedFluxDart_finite_iff (B := B) L M K h rank hr hb p rate hpos]
      with z hz hcz hf
    intro ha
    have hh : ∀ᶠ n in atTop, F (s n) a i z = 0 := by
      filter_upwards [hs.tendsto_atTop.eventually (hf (.inl a))] with n hn
      rw [hcz]
      unfold f rootedFiniteResolventAt
      rw [if_neg]
      intro he
      exact ha (hn.1.mp ((finiteCurrentPorts_iff_jumpName _ _ _ _ a).mp he))
    exact tendsto_nhds_unique hz (tendsto_const_nhds.congr' (hh.mono fun _ hq => hq.symm))
  have hop (a a' : State d) (i : Fin d) : ∀ᵐ z ∂μ, rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' →
      J a i z + J a' i z = 0 := by
    have hl : Tendsto (fun n => F n a i + F n a' i) atTop (𝓝 (J a i + J a' i)) :=
      (hJ a i).add (hJ a' i)
    obtain ⟨s,hs,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
    have hadd : ∀ᵐ z ∂μ, ∀ n, (F n a i + F n a' i) z = F n a i z + F n a' i z :=
      ae_all_iff.mpr fun n => Lp.coeFn_add _ _
    filter_upwards [hlim,hcoe,hadd,Lp.coeFn_add (J a i) (J a' i),
      ae_rootedFluxDart_finite_iff (B := B) L M K h rank hr hb p rate hpos,
      ae_rootedFluxPairing (B := B) L M K h rank hr hb p rate hpos,
      hprod.quasiMeasurePreserving.ae (rootedNamedReturn_eventually_joint_ae (B := B) L M K h hb p rate hpos)]
      with z hz hcz haze haz hf ⟨P⟩ hret
    intro ha he
    let a₀ : {q : PhysicalDart d // rootedFluxDart (B := B) L M K h z q} := ⟨.inl a,ha⟩
    have hfixed : namedTurn (sampleMatching z.1) (rootedInfiniteCore (B := B) L M K h z)
        (.inl a) = .inl a := by
      have hx : a.1 ∈ rootedInfiniteCore (B := B) L M K h z := ha.1
      simp [namedTurn,hx]
    have hactive : NamedPathActive (sampleMatching z.1) (sampleCut z.1) (.inl a) := ha.2
    have hh : ∀ᶠ n in atTop, (F (s n) a i + F (s n) a' i) z = 0 := by
      filter_upwards [hs.tendsto_atTop.eventually (hf (.inl a)),
        hs.tendsto_atTop.eventually (hret (.inl a) hactive hfixed)] with n hn hret'
      obtain ⟨e,he₀⟩ := hn.1.mpr ha
      let V := rootedCurrentVolume (B := B) (s n) z
      let ω := sampleMatching z.1
      let C := rootedCurrentCore (B := B) L M K h (s n) z
      have he' : finiteDartName V (V.reverseJump ω C e).val.val = .inl a' := by
        have heq := namedCurrentEndpoint_of_jump V ω C e
        change (rootedFiniteNamedReturn (B := B) L M K h (s n) (finiteDartName V e.val.val) z.1).map Prod.snd = _ at heq
        rw [he₀,hret',P.ret a₀] at heq
        have hy : rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = (P.pair a₀).val := by
          unfold rootedInfiniteArrowEnd
          rw [P.ret a₀]
          rfl
        exact (Option.some.inj heq).symm.trans (hy.symm.trans he)
      rw [haze,hcz,hcz]
      exact rootedFiniteResolventAt_opposite L M K h rank hr (s n) a a' i z e he₀ he'
    exact haz.symm.trans (tendsto_nhds_unique hz (tendsto_const_nhds.congr' (hh.mono fun _ hq => hq.symm)))
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (hzero a),
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun a' => ae_all_iff.mpr (hop a a')] with z hz hop
  exact ⟨hz,hop⟩


namespace RootedFluxPairing

variable {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
variable (P : RootedFluxPairing (B := B) L M K h rank z)

theorem sum_outCore_as_ports (x : Site d) (f : RootedFluxArrow (B := B) L M K h rank z → ℝ)
    (F : Port d → ℝ)
    (hf : ∀ e : P.network.outArrows (.inl x), f e.val = F (P.outPortEquiv x e).val) :
    (∑ e ∈ P.network.outArrows (.inl x), f e) =
      ∑ q, if rootedFluxDart (B := B) L M K h z (.inl (x,q)) ∧
        rootedInfiniteArrowName (B := B) L M K h rank z (.inl (x,q)) then F q else 0 := by
  let A := (rootedInfiniteChart (B := B) L M K h rank z).outgoing x
  have hA (q : Port d) : q ∈ A ↔ rootedFluxDart (B := B) L M K h z (.inl (x,q)) ∧
      rootedInfiniteArrowName (B := B) L M K h rank z (.inl (x,q)) := by
    constructor
    · intro hq
      have hvalid := (mem_infinitePhysicalOutgoingPorts_iff
        (sampleMatching z.1) (sampleCut z.1) (rootedInfiniteCore (B := B) L M K h z)
        _ x q).mp hq
      exact ⟨⟨hvalid.1,hvalid.2.1⟩,hq⟩
    · exact And.right
  have hs := Fintype.sum_equiv (P.outPortEquiv x) (fun e => f e.val) (fun q => F q.val) hf
  calc
    _ = ∑ q ∈ A, F q := by
      rw [← Finset.sum_coe_sort (P.network.outArrows (.inl x)),← Finset.sum_coe_sort A]
      exact hs
    _ = _ := by
      have he : A = Finset.univ.filter (fun q => rootedFluxDart (B := B) L M K h z (.inl (x,q)) ∧
          rootedInfiniteArrowName (B := B) L M K h rank z (.inl (x,q))) := by
        ext q
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hA q
      rw [he,Finset.sum_filter]

theorem sum_inCore_as_ports (x : Site d) (f : RootedFluxArrow (B := B) L M K h rank z → ℝ)
    (F : Port d → ℝ)
    (hf : ∀ e : P.network.inArrows (.inl x), f e.val = F (P.inPortEquiv x e).val) :
    (∑ e ∈ P.network.inArrows (.inl x), f e) =
      ∑ q, if rootedFluxDart (B := B) L M K h z (.inl (x,q)) ∧
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl (x,q)) then F q else 0 := by
  let good (q : Port d) := rootedFluxDart (B := B) L M K h z (.inl (x,q)) ∧
    ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl (x,q))
  let A := Finset.univ.filter good
  let E : {q : Port d // good q} ≃ (A : Type) :=
    Equiv.subtypeEquivRight fun q => by simp [A]
  let J := (P.inPortEquiv x).trans E
  have hs := Fintype.sum_equiv J (fun e => f e.val) (fun q => F q.val) hf
  calc
    _ = ∑ q ∈ A, F q := by
      rw [← Finset.sum_coe_sort (P.network.inArrows (.inl x)),← Finset.sum_coe_sort A]
      exact hs
    _ = _ := Finset.sum_filter (s := (Finset.univ : Finset (Port d))) good F

/-- Put the outward readout on the genuine oriented arrow. If only
the receiving endpoint is a core site, its readout is negated. -/
noncomputable def edgeCurrent (J : State d → ℝ) (e : RootedFluxArrow (B := B) L M K h rank z) : ℝ :=
  match e.val.val with
  | .inl a => J a
  | .inr _ => (P.inDart e).elim (fun a => -J a) (fun _ => 0)

theorem edgeCurrent_at_core_tail (J : State d → ℝ) (x : Site d)
    (e : P.network.outArrows (.inl x)) :
    P.edgeCurrent J e.val = J (x,(P.outPortEquiv x e).val) := by
  unfold edgeCurrent
  rw [P.outPortEquiv_name x e]

theorem edgeCurrent_at_core_head (J : State d → ℝ)
    (hanti : ∀ a a', rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' → J a + J a' = 0)
    (x : Site d) (e : P.network.inArrows (.inl x)) :
    P.edgeCurrent J e.val = -J (x,(P.inPortEquiv x e).val) := by
  unfold edgeCurrent
  cases ha : e.val.val.val with
  | inr t => rw [P.inPortEquiv_name x e]; rfl
  | inl a =>
    have hv := e.val.val.property
    rw [ha] at hv
    have he := P.inDart_eq_chartEnd e.val
    rw [P.inPortEquiv_name x e,ha] at he
    exact eq_neg_of_add_eq_zero_left (hanti a _ hv he.symm)

theorem edgeCurrent_divergence_at_core (J : State d → ℝ)
    (hzero : ∀ a, ¬ rootedFluxDart (B := B) L M K h z (.inl a) → J a = 0)
    (hanti : ∀ a a', rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' → J a + J a' = 0)
    (x : Site d) :
    P.network.currentDivergence (P.edgeCurrent J) (.inl x) = -(∑ q : Port d, J (x,q)) := by
  unfold LocallyFiniteArrows.currentDivergence
  rw [P.sum_outCore_as_ports x (P.edgeCurrent J) (fun q => J (x,q)) (P.edgeCurrent_at_core_tail J x),
    P.sum_inCore_as_ports x (P.edgeCurrent J) (fun q => -J (x,q)) (P.edgeCurrent_at_core_head J hanti x),
    ← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hv : rootedFluxDart (B := B) L M K h z (.inl (x,q))
  · by_cases ho : rootedInfiniteArrowName (B := B) L M K h rank z (.inl (x,q))
    <;> simp [hv,ho]
  · simp [hv,hzero (x,q) hv]


private theorem infiniteHeadAtReceivingDart (e : RootedFluxArrow (B := B) L M K h rank z) :
    rootedInfiniteArrowEnd (B := B) L M K h z (P.inDart e) = e.val.val := by
  have ht := P.ret (P.pair e.val)
  rw [P.inv e.val] at ht
  change rootedInfiniteNamedReturn (B := B) L M K h (P.inDart e) z.1 = _ at ht
  unfold rootedInfiniteArrowEnd
  rw [ht]
  rfl

/-- The signed named forcing is exactly the sum of oriented
displacements in the two distinct labelled stars of the actual graph. -/
theorem displacementIncidence_eq_rootedFluxForcingAt (x : Site d) (i : Fin d) :
    P.network.displacementIncidence (P.displacement i) (.inl x) =
      rootedFluxForcingAt (B := B) L M K h rank x i z := by
  let F (q : Port d) :=
    rootedDartPosition (rootedInfiniteArrowEnd (B := B) L M K h z (.inl (x,q))) i - realSite x i
  have hout (e : P.network.outArrows (.inl x)) :
      P.displacement i e.val = F (P.outPortEquiv x e).val := by
    unfold displacement
    change RootedFluxPairing.vertexPosition (namedCurrentVertex (P.inDart e.val)) i -
      RootedFluxPairing.vertexPosition (namedCurrentVertex e.val.val.val) i = _
    rw [vertexPosition_namedCurrentVertex,vertexPosition_namedCurrentVertex,
      P.inDart_eq_chartEnd,P.outPortEquiv_name x e]
    rfl
  have hin (e : P.network.inArrows (.inl x)) :
      P.displacement i e.val = -F (P.inPortEquiv x e).val := by
    unfold displacement
    change RootedFluxPairing.vertexPosition (namedCurrentVertex (P.inDart e.val)) i -
      RootedFluxPairing.vertexPosition (namedCurrentVertex e.val.val.val) i = _
    rw [vertexPosition_namedCurrentVertex,vertexPosition_namedCurrentVertex,
      ← P.infiniteHeadAtReceivingDart e.val,P.inPortEquiv_name x e]
    unfold F rootedDartPosition
    simp only [Sum.elim_inl,neg_sub]
  unfold LocallyFiniteArrows.displacementIncidence rootedFluxForcingAt
  rw [P.sum_inCore_as_ports x (P.displacement i) (fun q => -F q) hin,
    P.sum_outCore_as_ports x (P.displacement i) F hout,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hv : rootedFluxDart (B := B) L M K h z (.inl (x,q))
  · by_cases ho : rootedInfiniteArrowName (B := B) L M K h rank z (.inl (x,q))
    <;> simp [rootedFluxForcingPort,F,hv,ho]
  · simp [rootedFluxForcingPort,hv]

end RootedFluxPairing


/-- The strong source limits on the half-ports define an actual
oriented jump current satisfying the displacement divergence on all
core stars simultaneously. -/
theorem rootedFluxEdgeCurrent_divergence_ae
    (L K M : ℕ) (h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (J : State d → Fin d → Lp ℝ 2 (rootedSignedLaw b d p rate))
    (hJ : ∀ a i, Tendsto (fun n => (rootedFiniteResolventAt_memLp (B := B) (b := b)
      n L K M h rank hr a i p rate).toLp _) atTop (𝓝 (J a i))) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∀ (P : RootedFluxPairing (B := B) L M K h rank z) (x : Site d) (i : Fin d),
        P.network.currentDivergence (P.edgeCurrent (fun a => J a i z)) (.inl x) =
          P.network.displacementIncidence (P.displacement i) (.inl x) := by
  have hd (x : Site d) (i : Fin d) := rootedFluxCurrent_portDivergence_ae (B := B)
    L K M h rank hr hb p rate hpos x i (fun q => J (x,q) i) (fun q => hJ (x,q) i)
  filter_upwards [rootedFluxCurrent_incidence_relations_ae (B := B) L K M h rank hr hb p rate hpos J hJ,
    ae_all_iff.mpr fun x => ae_all_iff.mpr (hd x)] with z ⟨hzero,hanti⟩ hdiv
  intro P x i
  rw [P.edgeCurrent_divergence_at_core (fun a => J a i z) (fun a => hzero a i)
      (fun a a' => hanti a a' i), hdiv x i,P.displacementIncidence_eq_rootedFluxForcingAt]


/-- The original source current on every named graph satisfies the
exact core divergence required by the tested flux expansion. -/
theorem exists_odd_sourceFluxEdgeCurrent_divergence (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
          (rate : I) (hpos : 0 < (rate : ℝ)),
        ∃ J : State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
          (∀ a i, Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
            top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
            (s*p*(box p:ℝ)) rank hr a i p rate).toLp _) atTop (𝓝 (J a i))) ∧
          ∀ᵐ z ∂rootedSignedLaw b (n+3) p rate,
            ∀ (P : RootedFluxPairing (B := box p) (lineMarkQuota p)
                (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p) (s*p*(box p:ℝ)) rank z)
                (x : Site (n+3)) (i : Fin (n+3)),
              P.network.currentDivergence (P.edgeCurrent (fun a => J a i z)) (.inl x) =
                P.network.displacementIncidence (P.displacement i) (.inl x) := by
  obtain ⟨b,hodd,hb,s,hs,hw⟩ := exists_odd_sourceRootedResolventAt_tendsto n
  refine ⟨b,hodd,hb,s,hs,?_⟩
  filter_upwards [hw] with p hp
  intro hB hb' rank hr rate hpos
  choose J hJ using hp rank hr rate hpos
  exact ⟨J,hJ,rootedFluxEdgeCurrent_divergence_ae (B := box p) (b := b)
    (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
    (s*p*(box p:ℝ)) rank hr hb p rate hpos J hJ⟩

end LorentzMirror.Homogenization
