import LorentzMirror.Escape.Retention.ClippedProbeActualExpansion
import LorentzMirror.Escape.Retention.DisjointWitnessEventProduct
import LorentzMirror.Escape.Retention.CompleteLinePhysicalActivity

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory ProbabilityTheory LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical ENNReal BigOperators Topology ProbabilityTheory

local instance (p : ℝ) : NeZero (box p) := ⟨by
  obtain ⟨j,hj⟩ := odd_box p
  omega⟩

/-- The local expansion exception after fixing the exact original
matching field. The first two tests must pass to charge this event
to the marked-cut estimate. -/
noncomputable def markedExpansionException {d : ℕ} (p c : ℝ) (V : CutVolume d)
    (corner : Site d) (hc : cellSites corner (box p) ⊆ V.sites)
    (ω : Environment d) (z : V.sites → Bool × Matching d) : Prop :=
  let complete := V.actualCompleteLines corner hc ω
  (∀ l : CellLine d (box p), ∀ j : Fin d, j ≠ l.axis →
    (Finset.univ.filter (fun k : Fin (box p) =>
      CellLine.atOffset j (Function.update l.base l.axis k) ∉ complete)).card ≤ expansionSliceQuota p) ∧
  (∀ l ∈ complete, (Finset.univ.filter (fun k : Fin (box p) =>
    (z (V.cellOffsetSite corner hc (Function.update l.base l.axis k))).1 = true)).card ≤ lineMarkQuota p) ∧
  ∃ U S : Finset (CellLine d (box p)), complete ⊆ U ∧ S ⊆ U ∧ 2*S.card ≤ U.card ∧
    ((contactsCut (V.physicalMarkedContacts corner hc z) CellLine.fullContactTail
      CellLine.fullContactHead U S).card:ℝ) < c*p*(box p:ℝ)*S.card

theorem markedExpansionException_congr_flags {d : ℕ} (p c : ℝ) (V : CutVolume d)
    (corner : Site d) (hc : cellSites corner (box p) ⊆ V.sites)
    (ω : Environment d) (z z' : V.sites → Bool × Matching d)
    (he : ∀ x ∈ cellSites corner (box p), ∀ hx : x ∈ V.sites,
      (z ⟨x,hx⟩).1 = (z' ⟨x,hx⟩).1) :
    markedExpansionException p c V corner hc ω z ↔
      markedExpansionException p c V corner hc ω z' := by
  classical
  have hf (a : Fin d → Fin (box p)) :
      (z (V.cellOffsetSite corner hc a)).1 = (z' (V.cellOffsetSite corner hc a)).1 := by
    exact he _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩) _
  have hcontact : V.physicalMarkedContacts corner hc z = V.physicalMarkedContacts corner hc z' := by
    ext e
    simp only [physicalMarkedContacts,Finset.mem_filter,Finset.mem_univ,true_and,hf]
  unfold markedExpansionException
  simp only [hf,hcontact]

/-- The selected disjoint cells' actual expansion exceptions multiply
in the original posterior. They may rely on the pinned physical
matching throughout the ambient box. -/
theorem measure_simultaneousMarkedExpansionExceptions_eventually (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ {I : Type} [Fintype I] (V : CutVolume d) (corner : I → Site d)
        (hc : ∀ i, cellSites (corner i) (box p) ⊆ V.sites)
        (hdis : Pairwise fun i j => Disjoint (cellSites (corner i) (box p)) (cellSites (corner j) (box p)))
        (ω : Environment d),
        (markedEnvironmentLaw d p)[|{η | ∀ x ∈ V.sites, (η x).2 = ω x}]
          (⋂ i, {η | markedExpansionException p c V (corner i) (hc i) ω (V.sites.restrict η)}) ≤
          ENNReal.ofReal (Real.exp (-(Fintype.card I:ℝ)*(c*p*(box p:ℝ)))) := by
  obtain ⟨c,hc₀,hsc⟩ := actualMarkedContact_superset_failure_eventually d hd
  refine ⟨c,hc₀,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),hsc] with p hp hscale I inst V corner hc hdis ω
  classical
  let cell (i : I) := cellSites (corner i) (box p)
  let lift (i : I) : cell i ↪ V.sites := ⟨fun x => ⟨x.val,hc i x.property⟩,fun _ _ h =>
    Subtype.ext (congrArg (fun a : V.sites => a.val) h)⟩
  let blocks (i : I) := Finset.univ.map (lift i)
  have hm (i : I) (x : V.sites) : x ∈ blocks i ↔ x.val ∈ cell i := by
    simp only [blocks,Finset.mem_map,Finset.mem_univ,true_and]
    exact ⟨fun ⟨y,hy⟩ => (congrArg (fun a : V.sites => a.val) hy) ▸ y.property,
      fun hx => ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩⟩
  have hb : Pairwise fun i j => Disjoint (blocks i) (blocks j) := by
    intro i j hij
    exact Finset.disjoint_left.mpr fun x hxi hxj =>
      Finset.disjoint_left.mp (hdis hij) ((hm i x).mp hxi) ((hm j x).mp hxj)
  let E (i : I) := {η : Site d → Bool × Matching d | markedExpansionException p c V (corner i) (hc i) ω (V.sites.restrict η)}
  let A := {η : Site d → Bool × Matching d | ∀ x ∈ V.sites, (η x).2 = ω x}
  let μ := (markedEnvironmentLaw d p)[|A]
  let extend (i : I) (flags : blocks i → Bool) (x : V.sites) :=
    (if hx : x ∈ blocks i then flags ⟨x,hx⟩ else false,ω x.val)
  let ev (i : I) := {flags | markedExpansionException p c V (corner i) (hc i) ω (extend i flags)}
  have he (i : I) : (fun η : Site d → Bool × Matching d =>
        (blocks i).restrict (fun x => (η x.val).1)) ⁻¹' ev i = E i := by
    ext η
    apply markedExpansionException_congr_flags p c V (corner i) (hc i) ω
    intro x hx hxa
    have hx' := (hm i ⟨x,hxa⟩).mpr hx
    simp [extend,hx',Finset.restrict]
  have ha : V.sites.restrict (π := fun _ => Bool × Matching d) ⁻¹'
      Set.pi Set.univ (fun i : V.sites => (Prod.snd : Bool × Matching d → Matching d) ⁻¹' {ω i.val}) = A := by
    ext η
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_singleton_iff,
      Finset.restrict,A,Set.mem_setOf_eq]
    exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x x.property⟩
  have hprod := markedMatchingProfile_disjoint_flagEvents hp (fun i : V.sites => ω i.val)
    blocks hb ev Finset.univ
  simp only [ha,he,Finset.mem_univ,Set.iInter_true] at hprod
  change μ (⋂ i, E i) ≤ _
  rw [show μ (⋂ i, E i) = ∏ i, μ (E i) from hprod]
  have hbound (i : I) : μ (E i) ≤ ENNReal.ofReal (Real.exp (-c*p*(box p:ℝ))) := by
    let a : Set (V.sites → Bool × Matching d) := {z | ∀ x, (z x).2 = ω x.val}
    let e : Set (V.sites → Bool × Matching d) :=
      {z | markedExpansionException p c V (corner i) (hc i) ω z}
    have he' : E i = V.sites.restrict ⁻¹' e := rfl
    have ha' : A = V.sites.restrict ⁻¹' a := ha.symm.trans (by
      congr 1
      ext z
      simp [a])
    have hmap (D : Set (V.sites → Bool × Matching d)) :
        markedEnvironmentLaw d p (V.sites.restrict ⁻¹' D) = markedBoxLaw V.sites p D := by
      rw [← Measure.map_apply V.sites.measurable_restrict MeasurableSet.of_discrete,
        markedEnvironmentLaw_map_profile]
      rfl
    rw [show μ = (markedEnvironmentLaw d p)[|A] from rfl,ha',he',
      cond_apply (V.sites.measurable_restrict MeasurableSet.of_discrete),← Set.preimage_inter,
      hmap,hmap,← cond_apply (MeasurableSet.of_discrete : MeasurableSet a)]
    by_cases hslice : ∀ l : CellLine d (box p), ∀ j : Fin d, j ≠ l.axis →
        (Finset.univ.filter (fun k : Fin (box p) => CellLine.atOffset j (Function.update l.base l.axis k)
          ∉ V.actualCompleteLines (corner i) (hc i) ω)).card ≤ expansionSliceQuota p
    · exact (measure_mono (fun _ hz => hz.2)).trans (hscale V (corner i) (hc i) ω hslice)
    · have hempty : e = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz => hslice hz.1
      simp [hempty]
  calc
    _ ≤ ∏ _ : I, ENNReal.ofReal (Real.exp (-c*p*(box p:ℝ))) := Finset.prod_le_prod fun i _ => hbound i
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]
      congr 2
      ring


theorem completeLines_congr_in_volume {d B : ℕ} [NeZero B]
    (V : CutVolume d) (corner : Site d) (hc : cellSites corner B ⊆ V.sites)
    (ω ξ : Environment d) (he : ∀ x ∈ V.sites, ω x = ξ x) :
    V.actualCompleteLines corner hc ω = V.actualCompleteLines corner hc ξ := by
  have transfer (u v : Environment d) (huv : ∀ z ∈ V.sites, u z = v z) (s : State d)
      (hu : ¬ Active u (keptBonds V.sites V.cuts) s) :
      ¬ Active v (keptBonds V.sites V.cuts) s := by
    have hf := keptBonds_finite V.sites V.cuts
    obtain ⟨n,hpos,hreturn,hkeep⟩ := (inactive_iff_internal_circuit u hf s).mp hu
    have hp (k : ℕ) (hk : k ≤ n) : stateAt u s k = stateAt v s k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have ha := (physicalBond_mem_keptBonds.mp (hkeep k (by omega))).2.2
        rw [stateAt_succ,stateAt_succ,← ih (by omega)]
        exact Prod.ext rfl (congrArg (fun m : Matching d => m (stateAt u s k).2.opposite) (huv _ ha))
    exact (inactive_iff_internal_circuit v hf s).mpr
      ⟨n,hpos,(hp n le_rfl).symm.trans hreturn,fun k hk => hp k hk.le ▸ hkeep k hk⟩
  have hactive (s : State d) :
      Active ω (keptBonds V.sites V.cuts) s ↔ Active ξ (keptBonds V.sites V.cuts) s :=
    ⟨fun h => by_contra (fun hn => transfer ξ ω (fun z hz => (he z hz).symm) s hn h),
      fun h => by_contra (fun hn => transfer ω ξ he s hn h)⟩
  ext L
  simp only [actualCompleteLines,Finset.mem_filter,Finset.mem_univ,true_and,
    completeLine_iff_fullRowActive V _ corner hc L (NeZero.pos B),hactive]

/-- The original unconditional cost of the selected disjoint
expansion exceptions. Exact matching fibres are averaged with their
actual masses. -/
theorem measure_originalSimultaneousMarkedExpansionExceptions_eventually (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ {I : Type} [Fintype I] (V : CutVolume d) (corner : I → Site d)
        (hc : ∀ i, cellSites (corner i) (box p) ⊆ V.sites)
        (hdis : Pairwise fun i j => Disjoint (cellSites (corner i) (box p)) (cellSites (corner j) (box p))),
        markedEnvironmentLaw d p (⋂ i, {η : Site d → Bool × Matching d |
          markedExpansionException p c V (corner i) (hc i) (fun x => (η x).2) (V.sites.restrict η)}) ≤
          ENNReal.ofReal (Real.exp (-(Fintype.card I:ℝ)*(c*p*(box p:ℝ)))) := by
  obtain ⟨c,hc₀,hsc⟩ := measure_simultaneousMarkedExpansionExceptions_eventually d hd
  refine ⟨c,hc₀,?_⟩
  filter_upwards [hsc] with p hscale I inst V corner hc hdis
  classical
  let μ := markedEnvironmentLaw d p
  let read (η : Site d → Bool × Matching d) (x : V.sites) := (η x.val).2
  have hread : Measurable read :=
    Measurable.of_eval fun x => measurable_snd.comp (measurable_pi_apply x.val)
  let extend (r : V.sites → Matching d) (x : Site d) :=
    if hx : x ∈ V.sites then r ⟨x,hx⟩ else Matching.straight d
  let E := ⋂ i, {η : Site d → Bool × Matching d |
    markedExpansionException p c V (corner i) (hc i) (fun x => (η x).2) (V.sites.restrict η)}
  let F (r : V.sites → Matching d) := ⋂ i, {η : Site d → Bool × Matching d |
    markedExpansionException p c V (corner i) (hc i) (extend r) (V.sites.restrict η)}
  let q := ENNReal.ofReal (Real.exp (-(Fintype.card I:ℝ)*(c*p*(box p:ℝ))))
  have he (r : V.sites → Matching d) :
      (read ⁻¹' {r}) ∩ E = (read ⁻¹' {r}) ∩ F r := by
    ext η
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
    apply and_congr_right
    intro hr
    have hh (x : Site d) (hx : x ∈ V.sites) : (η x).2 = extend r x := by
      simpa [extend,hx,read] using congrFun hr ⟨x,hx⟩
    have hlines (i : I) := completeLines_congr_in_volume V (corner i) (hc i)
      (fun x => (η x).2) (extend r) hh
    simpa only [Set.mem_iInter,Set.mem_setOf_eq,E,F,markedExpansionException,hlines]
  have hr (r : V.sites → Matching d) : μ[E | read ⁻¹' {r}] ≤ q := by
    rw [cond_apply (hread (measurableSet_singleton _)),he,← cond_apply (hread (measurableSet_singleton _))]
    have ha : read ⁻¹' {r} = {η : Site d → Bool × Matching d | ∀ x ∈ V.sites, (η x).2 = extend r x} := by
      ext η
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_setOf_eq]
      constructor
      · intro h x hx
        simpa [extend,hx,read] using congrFun h ⟨x,hx⟩
      · intro h
        funext x
        simpa [extend,x.property,read] using h x x.property
    rw [ha]
    exact hscale V corner hc hdis (extend r)
  haveI : IsProbabilityMeasure μ := by unfold μ markedEnvironmentLaw; infer_instance
  have hsum : ∑ r : V.sites → Matching d, μ (read ⁻¹' {r}) = 1 := by
    have htotal := measure_iUnion (μ := μ) (f := fun r : V.sites → Matching d => read ⁻¹' {r})
      (fun a b hab => Set.disjoint_left.mpr fun η ha hb => hab (ha.symm.trans hb))
      (fun r => hread (measurableSet_singleton r))
    have hall : (⋃ r : V.sites → Matching d, read ⁻¹' ({r} : Set _)) = Set.univ := by
      ext η
      simp
    rw [hall,measure_univ,tsum_fintype] at htotal
    exact htotal.symm
  change μ E ≤ q
  rw [← sum_meas_smul_cond_fiber hread μ]
  simp only [Measure.coe_finsetSum,Measure.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑ r, μ (read ⁻¹' {r}) * q :=
      Finset.sum_le_sum fun r _ => by gcongr; exact hr r
    _ = q := by rw [← Finset.sum_mul,hsum,one_mul]

end LorentzMirror.Retention.ClippedProbeScale
