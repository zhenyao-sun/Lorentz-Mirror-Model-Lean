import LorentzMirror.Affine.CommonUnsignedExposure
import LorentzMirror.Homogenization.RootedZeroCutTailLaw
import LorentzMirror.Homogenization.PhysicalReportCore
import LorentzMirror.Homogenization.CanonicalFiniteGeometry
import LorentzMirror.Homogenization.PhysicalLongJumpCounting

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Affine
open LorentzMirror.Affine.Raw LorentzMirror.Affine.CutVolume
open Filter MeasureTheory ProbabilityTheory LorentzMirror.Retention
open scoped Classical BigOperators unitInterval ENNReal Topology

private theorem erasedStop_reindex {X : Type*} [Finite X] {A B : Alternating X}
    (h : A = B) (e : A.Stop) :
    ∃ f : B.Stop, f.val = e.val ∧ B.length f = A.length e ∧
      ∀ n, B.step^[n] f.val = A.step^[n] e.val := by
  subst B
  exact ⟨e,rfl,rfl,fun _ => rfl⟩

/-- The unsigned retained report gives the full crossing list of
each compressed jump, including the intermediate named darts. -/
theorem actualJump_route_congr_unsigned {d : ℕ} {V : CutVolume d}
    {ω η : Environment d} {core : Finset (Site d)}
    (H : SameUnsignedExposure V ω η core) (e : V.Jump ω core) :
    ∃ f : V.Jump η core,
      (V.alternating η core).length f = (V.alternating ω core).length e ∧
      ∀ (i : Fin ((V.alternating η core).length f))
        (j : Fin ((V.alternating ω core).length e)),
        i.val = j.val → V.route η core f i = V.route ω core e j := by
  let A := erasedAlternating V ω core
  let B := erasedAlternating V η core
  let g : A.Stop := ⟨e.val.val,congrArg Subtype.val e.property⟩
  obtain ⟨f,hf,hlen,hroute⟩ := erasedStop_reindex (show A = B from
    erasedAlternating_congr V ω η core H.outside) g
  obtain ⟨e',he',hl',_,hr'⟩ := activeJump_of_erasedTrace V ω core g e.val.property
  have he : e' = e := Subtype.ext (Subtype.ext he')
  subst e'
  obtain ⟨j,_,hj,_,hr⟩ := activeJump_of_erasedTrace V η core f
    ((H.active_dart _).mp (hf.symm ▸ e.val.property))
  refine ⟨j,hj.trans (hlen.trans hl'.symm),?_⟩
  intro i k hik
  rw [hr i,hr' k]
  change B.step^[i.val] f.val = A.step^[k.val] g.val
  rw [hik,hroute]

/-- Reading only the physical unsigned report leaves the long-jump
event through every prescribed dart unchanged. -/
theorem longJumpThrough_congr_unsigned {d : ℕ} {V : CutVolume d}
    {ω η : Environment d} {core : Finset (Site d)}
    (H : SameUnsignedExposure V ω η core) (a : V.Dart) (R : ℝ) :
    V.LongJumpThrough ω core a R ↔ V.LongJumpThrough η core a R := by
  have forward {ω η : Environment d} (H : SameUnsignedExposure V ω η core)
      (h : V.LongJumpThrough ω core a R) : V.LongJumpThrough η core a R := by
    obtain ⟨e,i,hi,j,k,axis,hR⟩ := h
    obtain ⟨f,hlen,hr⟩ := actualJump_route_congr_unsigned H e
    let lift (i : Fin ((V.alternating ω core).length e)) :
        Fin ((V.alternating η core).length f) := ⟨i.val,hlen.symm ▸ i.isLt⟩
    have Hroute (a : Fin ((V.alternating ω core).length e)) :
        V.route η core f (lift a) = V.route ω core e a := hr (lift a) a rfl
    refine ⟨f,lift i,(Hroute i).trans hi,lift j,lift k,axis,?_⟩
    simpa only [Hroute] using hR
  exact ⟨forward H,forward H.symm⟩

/-- The finite zero-cut long-jump event uses only the original
marked-and-matching restriction to its ambient box. -/
theorem ambientZeroCutLongJump_congr_box {d B b : ℕ} [NeZero B] [NeZero b]
    (top L K M : ℕ) (slope : ℝ) (a : State d) (R : ℕ) (c : AmbientCell d (b^top))
    (field field' : Site d → Bool × Matching d)
    (he : ∀ y ∈ cube d (B*b^top), field y = field' y) :
    ambientZeroCutLongJump (B := B) L M K slope a R top c field ↔
      ambientZeroCutLongJump (B := B) L M K slope a R top c field' := by
  let sites := cube d (B*b^top)
  let V : CutVolume d := ⟨sites,fun _ => false⟩
  let ω : Environment d := fun y => (field y).2
  let η : Environment d := fun y => (field' y).2
  let m (y : Site d) := (field y).1
  let m' (y : Site d) := (field' y).1
  let core := uncenteredMarkedGridCore (B := B) (b := b) L M K slope m ω V.cut top
  let core' := uncenteredMarkedGridCore (B := B) (b := b) L M K slope m' η V.cut top
  have he' (y : Site d) (hy : y ∈ V.sites) : ω y = η y :=
    congrArg Prod.snd (he y hy)
  have ha (q : State d) (hq : q.1 ∈ sites) :
      LorentzMirror.Retention.Active ω (keptBonds sites (cutSet V.cut)) q ↔
        LorentzMirror.Retention.Active η (keptBonds sites (cutSet V.cut)) q :=
    active_boxMatching_congr V ω η he' q.1 hq q.2
  have hk : core = core' := uncenteredMarkedGridCore_congr_active b top (NeZero.pos b)
    L K M slope m m' ω η V.cut V.cut (fun y hy => congrArg Prod.fst (he y hy)) ha
  have H : SameUnsignedExposure V ω η core := by
    refine ⟨fun y hy _ => he' y hy,?_⟩
    intro q
    exact (V.active_iff_retention ω q).trans ((ha (q.1.val,q.2) q.1.property).trans
      (V.active_iff_retention η q).symm)
  let x := ambientCellCorner B c + a.1
  change (∃ hx : x ∈ V.sites, V.LongJumpThrough ω core (.inl (⟨x,hx⟩,a.2)) R) ↔
    ∃ hx : x ∈ V.sites, V.LongJumpThrough η core' (.inl (⟨x,hx⟩,a.2)) R
  rw [← hk]
  exact exists_congr fun hx => longJumpThrough_congr_unsigned H _ _

theorem measurableSet_ambientZeroCutLongJump {d B b : ℕ} [NeZero B] [NeZero b]
    (top L K M : ℕ) (slope : ℝ) (a : State d) (R : ℕ) (c : AmbientCell d (b^top)) :
    MeasurableSet {field | ambientZeroCutLongJump (B := B) L M K slope a R top c field} := by
  let sites := cube d (B*b^top)
  let E : Set (MarkedSample sites) := {f | ambientZeroCutLongJump (B := B)
    L M K slope a R top c ((fun y => (LorentzMirror.Moments.sampleMark f y,profileEnvironment sites f y)))}
  have he : MeasurableSet E := MeasurableSet.of_discrete
  have hpre : {field | ambientZeroCutLongJump (B := B) L M K slope a R top c field} =
      sites.restrict ⁻¹' E := by
    ext field
    exact ambientZeroCutLongJump_congr_box top L K M slope a R c field
      ((fun y => (LorentzMirror.Moments.sampleMark (sites.restrict field) y,
        profileEnvironment sites (sites.restrict field) y)))
      (fun x hx => by simp [LorentzMirror.Moments.sampleMark,profileEnvironment,sites,hx])
  rw [hpre]
  exact sites.measurable_restrict he

/-- The original zero-cut rooted event is exactly the corresponding
event under the independent uniform ambient cell and marked field. -/
theorem rootedZeroCutLongJump_measure_eq_ambient {d B b : ℕ} [NeZero B] [NeZero b]
    (top L K M : ℕ) (slope p : ℝ) (a : State d) (R : ℕ) :
    ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutLongJump (B := B) L M K slope a R top) =
    ((uniformOn (Set.univ : Set (AmbientCell d (b^top)))).prod (markedEnvironmentLaw d p))
      {z | ambientZeroCutLongJump (B := B) L M K slope a R top z.1 z.2} := by
  let E := {z : AmbientCell d (b^top) × (Site d → Bool × Matching d) |
    ambientZeroCutLongJump (B := B) L M K slope a R top z.1 z.2}
  have hE : MeasurableSet E := by
    have hm : Measurable (fun z => if z ∈ E then true else false) := by
      apply measurable_from_prod_countable_right
      intro c
      exact measurable_const.ite (measurableSet_ambientZeroCutLongJump (B := B)
        top L K M slope a R c) measurable_const
    have he : E = (fun z => if z ∈ E then true else false) ⁻¹' ({true} : Set Bool) := by
      ext z
      simp
    rw [he]
    exact hm (measurableSet_singleton true)
  let f (z : RootedZeroCutSample b d) :=
    let c := digitAmbientRoot (fun j k => z.1 (j,k)) top
    (c,fun y => z.2 (-ambientCellCorner B c+y))
  have hf : MeasurePreserving f _ _ :=
    uncenterMarkedEnvironment_preserves B top p
  have hh : rootedZeroCutLongJump (B := B) L M K slope a R top = f ⁻¹' E := by
    ext z
    obtain ⟨digits,field⟩ := z
    let c := digitAmbientRoot (fun j k => digits (j,k)) top
    let x := ambientCellCorner B c
    have hfield : (fun y => field (-x+(x+y))) = field := by
      funext y
      rw [← add_assoc,neg_add_cancel,zero_add]
    have he := rootedZeroCutLongJump_recenter_iff (B := B) L M K slope a R top digits
      (fun y => field (-x+y))
    dsimp only at he
    rw [hfield] at he
    exact he
  rw [hh,hf.measure_preimage hE.nullMeasurableSet]

/-- Uncut finite volumes built from the all-false physical footprint
have exactly the empty cut field. -/
theorem sampleVolume_false_cuts {d : ℕ} (sites : Finset (Site d)) :
    sampleVolume sites (fun _ => false) = CutVolume.mk sites (fun _ => false) := by
  unfold sampleVolume
  congr
  funext q
  split <;> rfl

/-- Restricting the original ambient lattice field to the actual finite
marked profile preserves the fixed-offset zero-cut event. -/
theorem ambientZeroCutLongJump_eq_finiteProfile {d B b : ℕ} [NeZero B] [NeZero b]
    (top L K M : ℕ) (slope : ℝ) (a : State d) (R : ℕ) (c : AmbientCell d (b^top))
    (field : Site d → Bool × Matching d) :
    let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
    let sites := cellSites anchor (B*b^top)
    let V := sampleVolume sites (fun _ => false)
    let w := sites.restrict field
    let η := profileEnvironment sites w
    let base := sampledCellBase sites anchor B L K M slope true (w,fun _ => false)
    let corners := frontierCorners anchor B b top base
    let K' := V.retainedCore η (LorentzMirror.Moments.sampleMark w) corners
      (frontierCorners_inside anchor (NeZero.pos b) base)
    ambientZeroCutLongJump (B := B) L M K slope a R top c field ↔
      ∃ hx : ambientCellCorner B c + a.1 ∈ V.sites,
        V.LongJumpThrough η K' (.inl (⟨ambientCellCorner B c+a.1,hx⟩,a.2)) R := by
  intro anchor sites V w η base corners K'
  have hs : cube d (B*b^top) = sites := cube_eq_cellSites_centered _ _
  have hV : V = CutVolume.mk sites (fun _ => false) := sampleVolume_false_cuts sites
  have hη (y : Site d) (hy : y ∈ sites) :
      field y = (LorentzMirror.Moments.sampleMark w y,η y) := by
    simp [w,η,LorentzMirror.Moments.sampleMark,profileEnvironment,extendSample,hy]
  rw [ambientZeroCutLongJump_congr_box top L K M slope a R c field
    (fun y => (LorentzMirror.Moments.sampleMark w y,η y))
    (fun y hy => hη y (hs ▸ hy))]
  let u : FairProfile V.sites V.cuts := ⟨w,V.markedProfileReferenceSigns w⟩
  have hcore := (uncenteredMarkedGridCore_eq_report (B := B) b top (NeZero.pos b)
    L K M slope (fun _ => false) u).trans
      (fullBoxMomentCoreRule_observed anchor (NeZero.pos b) L K M slope (fun _ => false) u)
  unfold ambientZeroCutLongJump
  dsimp only
  have hvol : CutVolume.mk (cube d (B*b^top)) (fun _ => false) = V :=
    (congrArg (fun S => CutVolume.mk S (fun _ => false)) hs).trans hV.symm
  have transport {U W : CutVolume d} (eq : U = W) (x : Site d) (K : Finset (Site d)) :
      (∃ hx : x ∈ U.sites, U.LongJumpThrough η K (.inl (⟨x,hx⟩,a.2)) (R : ℝ)) ↔
        ∃ hx : x ∈ W.sites, W.LongJumpThrough η K (.inl (⟨x,hx⟩,a.2)) (R : ℝ) := by
    subst W
    rfl
  refine (transport hvol _ _).trans ?_
  have hcut : V.cut = (fun _ => false) := congrArg CutVolume.cut hV
  change uncenteredMarkedGridCore (B := B) (b := b) L M K slope
    (LorentzMirror.Moments.sampleMark w) η V.cut top = K' at hcore
  rw [← hcut,hcore]

/-- The original finite cut law at zero rate is the deterministic
all-false cut field. -/
theorem cutLaw_zero_eq_dirac {d : ℕ} (sites : Finset (Site d)) :
    cutLaw sites 0 = Measure.dirac (fun _ => false) := by
  let μ := cutLaw sites 0
  let q : CutSample sites := fun _ => false
  have hq : μ {q} = 1 := by
    unfold μ cutLaw
    rw [Measure.pi_singleton]
    simp [q,bernoulliMeasure_zero]
  apply Measure.ext
  intro s hs
  change μ s = Measure.dirac q s
  rw [Measure.dirac_apply' _ hs]
  by_cases h : q ∈ s
  · rw [Set.indicator_of_mem h]
    apply le_antisymm
    · exact (measure_mono (Set.subset_univ s)).trans_eq measure_univ
    · change (1 : ℝ≥0∞) ≤ μ s
      rw [← hq]
      exact measure_mono (Set.singleton_subset_iff.mpr h)
  · rw [Set.indicator_of_notMem h]
    have hsc : s ⊆ {q}ᶜ := fun y hy hy' => h (by simpa using (Set.mem_singleton_iff.mp hy') ▸ hy)
    have hz : μ {q}ᶜ = 0 := by
      rw [measure_compl (measurableSet_singleton q) (by simp),measure_univ,hq,tsub_self]
    exact le_antisymm ((measure_mono hsc).trans_eq hz) zero_le

/-- The rooted zero-cut long-jump tail, with no extra probability
premise beyond the witness used for the original finite jump powers. -/
theorem rootedZeroCutLongJump_le_of_witness {d B b : ℕ} [NeZero B] [NeZero b]
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (slope c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (top : ℕ) (a : State d) (R : ℕ), 0 < R →
      FullBoxWitnessBound (d := d) (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B b top p L K M slope
        (ENNReal.ofReal (Real.exp (-κ))) →
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        (rootedZeroCutLongJump (B := B) L M K slope a R top) ≤ ENNReal.ofReal (C/(R : ℝ)^r) := by
  obtain ⟨J,hJ,hcount⟩ := physicalFullBox_longJump_count_of_witness p hp hB hb hd transverse hne
    L K M N hbudget slope c κ hc hκ hsmall hcost r
  refine ⟨(B : ℝ)^d * J,mul_nonneg (by positivity) hJ,?_⟩
  intro top a R hR hw
  let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
  let sites := cellSites anchor (B*b^top)
  let V := sampleVolume sites (fun _ => false)
  let η (w : MarkedSample sites) := profileEnvironment sites w
  let base (w : MarkedSample sites) :=
    sampledCellBase sites anchor B L K M slope true (w,fun _ => false)
  let core (w : MarkedSample sites) :=
    V.retainedCore (η w) (LorentzMirror.Moments.sampleMark w) (frontierCorners anchor B b top (base w))
      (frontierCorners_inside anchor (NeZero.pos b) (base w))
  let count (w : MarkedSample sites) :=
    (↑(Finset.univ.filter (fun q : V.Dart => V.LongJumpThrough (η w) (core w) q (R : ℝ))).card : ℝ)
  let ξ := markedBoxLaw sites p
  let E := {z : AmbientCell d (b^top) × (Site d → Bool × Matching d) |
    ambientZeroCutLongJump (B := B) L M K slope a R top z.1 z.2}
  let ν := uniformOn (Set.univ : Set (AmbientCell d (b^top)))
  let θ := markedEnvironmentLaw d p
  letI : IsProbabilityMeasure θ := by unfold θ markedEnvironmentLaw; infer_instance
  have hE : MeasurableSet E := by
    have hm : Measurable (fun z => if z ∈ E then true else false) := by
      apply measurable_from_prod_countable_right
      intro c
      exact measurable_const.ite (measurableSet_ambientZeroCutLongJump (B := B)
        top L K M slope a R c) measurable_const
    have he : E = (fun z => if z ∈ E then true else false) ⁻¹' ({true} : Set Bool) := by
      ext z
      simp
    rw [he]
    exact hm (measurableSet_singleton true)
  have hs : V.sites = cube d (B*b^top) := (cube_eq_cellSites_centered _ _).symm
  have hv : 0 < (sites.card : ℝ) := by
    have h : 0 < sites.card := by
      rw [show sites = cube d (B*b^top) from hs,card_cube]
      exact pow_pos (Nat.mul_pos (NeZero.pos B) (pow_pos (NeZero.pos b) top)) d
    exact_mod_cast h
  have hcount' : (∫ w, count w ∂ξ) * (R : ℝ)^r ≤ J * sites.card := by
    have h := hcount anchor top (0 : I) R hR hw
    dsimp only at h
    rw [show markedFiniteLaw sites p (0 : I) = ξ.prod (Measure.dirac (fun _ => false)) from
      congrArg (fun μ => ξ.prod μ) (cutLaw_zero_eq_dirac sites),
      Measure.prod_dirac,integral_map (by fun_prop : Measurable (fun w : MarkedSample sites =>
        (w,(fun _ => false : CutSample sites)))).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable] at h
    exact h
  have hR' : 0 < (R : ℝ)^r := pow_pos (by exact_mod_cast hR) _
  have hbounded : (∫ w, count w ∂ξ) / sites.card ≤ J / (R : ℝ)^r := by
    apply (div_le_div_iff₀ hv hR').mpr
    simpa [mul_comm J] using hcount'
  rw [rootedZeroCutLongJump_measure_eq_ambient]
  change (ν.prod θ) E ≤ _
  rw [Measure.prod_apply_symm hE]
  let G0 (w : MarkedSample sites) := (B : ℝ)^d * (count w / sites.card)
  let G (f : Site d → Bool × Matching d) := G0 (sites.restrict f)
  have hgi : Integrable G θ := by
    have hmap : θ.map sites.restrict = ξ := markedEnvironmentLaw_map_profile p sites
    have h : Integrable G0 (θ.map sites.restrict) := by
      rw [hmap]
      exact (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
    exact (integrable_map_measure (measurable_of_countable G0).aestronglyMeasurable
      (sites.measurable_restrict.aemeasurable (μ := θ))).mp h
  have hgn (f : Site d → Bool × Matching d) : 0 ≤ G f := by dsimp [G,G0,count]; positivity
  calc
    _ ≤ ∫⁻ f, ENNReal.ofReal (G f) ∂θ := by
      apply lintegral_mono
      intro f
      let A := Finset.univ.filter (fun c : AmbientCell d (b^top) =>
        ambientZeroCutLongJump (B := B) L M K slope a R top c f)
      have ha : (fun x => (x,f)) ⁻¹' E = ↑A := by ext x; simp [E,A]
      change ν ((fun x => (x,f)) ⁻¹' E) ≤ ENNReal.ofReal (G f)
      rw [ha,show ν (A : Set (AmbientCell d (b^top))) = _ from uniformOn_univ,Measure.count_apply_finset]
      have hcard : 0 < (Fintype.card (AmbientCell d (b^top)) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := AmbientCell d (b^top))
      rw [← ENNReal.ofReal_natCast A.card,← ENNReal.ofReal_natCast (Fintype.card (AmbientCell d (b^top))),
        ← ENNReal.ofReal_div_of_pos hcard]
      apply ENNReal.ofReal_le_ofReal
      have he (c : AmbientCell d (b^top)) :
          ambientZeroCutLongJump (B := B) L M K slope a R top c f ↔
            ∃ hx : ambientCellCorner B c + a.1 ∈ V.sites,
              V.LongJumpThrough (η (sites.restrict f)) (core (sites.restrict f))
                (.inl (⟨ambientCellCorner B c+a.1,hx⟩,a.2)) R :=
        ambientZeroCutLongJump_eq_finiteProfile (B := B) top L K M slope a R c f
      have hA : (A.card : ℝ) = ∑ c : AmbientCell d (b^top),
        if ∃ hx : ambientCellCorner B c + a.1 ∈ V.sites,
          V.LongJumpThrough (η (sites.restrict f)) (core (sites.restrict f))
            (.inl (⟨ambientCellCorner B c+a.1,hx⟩,a.2)) R then (1 : ℝ) else 0 := by
        simp only [← he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,A]
      rw [hA]
      exact fixedOffset_longJumpThrough_average_le (NeZero.pos B) (pow_pos (NeZero.pos b) top)
        V hs (η (sites.restrict f)) (core (sites.restrict f)) a R
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hgn)]
      apply ENNReal.ofReal_le_ofReal
      change (∫ f, (B : ℝ)^d * (count (sites.restrict f) / sites.card) ∂θ) ≤ _
      rw [integral_const_mul,integral_div,← integral_map sites.measurable_restrict.aemeasurable
        (measurable_of_countable count).aestronglyMeasurable,
        show θ.map sites.restrict = ξ from markedEnvironmentLaw_map_profile p sites]
      simpa only [mul_div_assoc] using
        (mul_le_mul_of_nonneg_left hbounded (show 0 ≤ (B : ℝ)^d by positivity))

/-- At zero cut, a nonreturning named physical ray reaches the
retained core almost surely. The sole uniform geometric input is
the same original-law full-box witness bound used by the moments. -/
theorem rootedZeroCutMiss_measure_zero_of_witness {d B b : ℕ} [NeZero B] [NeZero b]
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (slope c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (hwitness : ∀ top, FullBoxWitnessBound (d := d)
      (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B b top p L K M slope
      (ENNReal.ofReal (Real.exp (-κ))))
    (a : State d) :
    ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0 := by
  obtain ⟨C,hC,h⟩ := rootedZeroCutLongJump_le_of_witness (B := B) p hp hB hb hd transverse hne
    L K M N hbudget slope c κ hc hκ hsmall hcost 1
  have hb' : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
    omega
  apply le_antisymm _ zero_le
  let u (n : ℕ) : ℝ := (n : ℝ)+1
  have hu : Tendsto u atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n => ENNReal.ofReal (C / u n)) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero,div_eq_mul_inv,Pi.inv_apply] using
      ENNReal.tendsto_ofReal (hu.inv_tendsto_atTop.const_mul C)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => ?_
  have htail := measure_rootedZeroCutMiss_le (B := B) hb' p L M K slope a (n+1)
    (ENNReal.ofReal (C / (↑(n+1 : ℕ) : ℝ)^1))
    (Eventually.of_forall fun top => h top a (n+1) (by omega) (hwitness top))
  simpa [u] using htail

end LorentzMirror.Homogenization
