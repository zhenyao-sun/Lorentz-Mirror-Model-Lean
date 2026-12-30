import LorentzMirror.Homogenization.SpatialPhysicalPotential
import LorentzMirror.Homogenization.ActualAnchoredCocycle
import LorentzMirror.Homogenization.RareRoot.OriginalCoreConnected
import LorentzMirror.Homogenization.RareRoot.SelectedRouteAlmostSure
import LorentzMirror.Homogenization.OrdinaryAnchorPresence

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- A finite route is represented by the two observed incidence
names and the direction used at each step. -/
abbrev ObservedGradientRoute (d : ℕ) := List (State d × State d × Bool)

local instance observedGradientIndexSpace : MeasurableSpace (Option ℕ) := ⊤
local instance observedGradientIndexSingleton : MeasurableSingletonClass (Option ℕ) := ⟨fun _ => trivial⟩

def observedGradientRoutePresent (L M K h : ℝ) (z : RootedZeroSignedSample b d) :
    Site d → Site d → ObservedGradientRoute d → Prop
  | x,y,[] => x = y
  | x,y,(s,t,back)::r =>
      let a := if back then t.1 else s.1
      let c := if back then s.1 else t.1
      x = a ∧ zeroOrientedJoin (B := B) L M K h s t z ∧
        observedGradientRoutePresent L M K h z c y r

def observedGradientRouteIntegral (w : State d → ℂ) : ObservedGradientRoute d → ℂ
  | [] => 0
  | (s,_,back)::r => (if back then -w s else w s) + observedGradientRouteIntegral w r

theorem measurableSet_observedGradientRoutePresent (L M K h : ℝ) (x y : Site d)
    (r : ObservedGradientRoute d) :
    MeasurableSet {z : RootedZeroSignedSample b d |
      observedGradientRoutePresent (B := B) L M K h z x y r} := by
  induction r generalizing x with
  | nil => exact MeasurableSet.const _
  | cons v r ih =>
    obtain ⟨s,t,back⟩ := v
    change MeasurableSet ({z | x = (if back then t.1 else s.1)} ∩
      ({z | zeroOrientedJoin (B := B) L M K h s t z} ∩
        {z | observedGradientRoutePresent (B := B) L M K h z (if back then s.1 else t.1) y r}))
    exact (MeasurableSet.const _).inter ((measurableSet_zeroOrientedJoin L M K h s t).inter (ih _))

theorem measurable_observedGradientRouteIntegral
    (w : RootedZeroSignedSample b d → State d → ℂ) (hw : ∀ a, Measurable (fun z => w z a))
    (r : ObservedGradientRoute d) :
    Measurable (fun z => observedGradientRouteIntegral (w z) r) := by
  induction r with
  | nil => exact measurable_const
  | cons v r ih =>
    obtain ⟨s,t,back⟩ := v
    cases back
    · exact (hw s).add ih
    · exact (hw s).neg.add ih

theorem observedGradientRouteIntegral_eq_difference (L M K h : ℝ)
    (z : RootedZeroSignedSample b d) (w : State d → ℂ) (F : Site d → ℂ)
    (hF : ∀ s t, zeroOrientedJoin (B := B) L M K h s t z → w s = F t.1-F s.1)
    (x y : Site d) (r : ObservedGradientRoute d)
    (hr : observedGradientRoutePresent (B := B) L M K h z x y r) :
    observedGradientRouteIntegral w r = F y-F x := by
  induction r generalizing x with
  | nil =>
    change x = y at hr
    subst y
    simp [observedGradientRouteIntegral]
  | cons v r ih =>
    obtain ⟨s,t,back⟩ := v
    obtain ⟨rfl,hjoin,hrest⟩ := hr
    cases back <;> simp only [observedGradientRouteIntegral,Bool.false_eq_true,
      ite_false,ite_true,hF s t hjoin,ih _ hrest] <;> ring

theorem observedGradientRoutePresent_append (L M K h : ℝ) (z : RootedZeroSignedSample b d)
    (x y t : Site d) (r s : ObservedGradientRoute d)
    (hr : observedGradientRoutePresent (B := B) L M K h z x y r)
    (hs : observedGradientRoutePresent (B := B) L M K h z y t s) :
    observedGradientRoutePresent (B := B) L M K h z x t (r++s) := by
  induction r generalizing x with
  | nil =>
    change x = y at hr
    simpa only [List.nil_append,hr] using hs
  | cons v r ih =>
    obtain ⟨a,c,back⟩ := v
    exact ⟨hr.1,hr.2.1,ih _ hr.2.2⟩

/-- Independently of the potential gauge, any reachable displacement
has a measurable realization obtained by reading the first present
finite route in a fixed countable enumeration. -/
noncomputable def observedGradientDifference (L M K h : ℝ)
    (w : RootedZeroSignedSample b d → State d → ℂ) (x y : Site d)
    (z : RootedZeroSignedSample b d) : ℂ :=
  let P (j : ℕ) := ∃ r : ObservedGradientRoute d,
    Encodable.decode (α := ObservedGradientRoute d) j = some r ∧
      observedGradientRoutePresent (B := B) L M K h z x y r
  if e : ∃ j, P j then
    match Encodable.decode (α := ObservedGradientRoute d) (Nat.find e) with
    | some r => observedGradientRouteIntegral (w z) r
    | none => 0
  else 0

set_option maxHeartbeats 400000 in
theorem observedGradientDifference_eq_of_route (L M K h : ℝ)
    (w : RootedZeroSignedSample b d → State d → ℂ) (x y : Site d)
    (z : RootedZeroSignedSample b d) (F : Site d → ℂ)
    (hF : ∀ s t, zeroOrientedJoin (B := B) L M K h s t z → w z s = F t.1-F s.1)
    (r : ObservedGradientRoute d) (hr : observedGradientRoutePresent (B := B) L M K h z x y r) :
    observedGradientDifference (B := B) L M K h w x y z = F y-F x := by
  unfold observedGradientDifference
  let P (j : ℕ) := ∃ r : ObservedGradientRoute d,
    Encodable.decode (α := ObservedGradientRoute d) j = some r ∧
      observedGradientRoutePresent (B := B) L M K h z x y r
  have hP : ∃ j, P j := ⟨Encodable.encode r,r,Encodable.encodek _,hr⟩
  rw [dif_pos hP]
  obtain ⟨r',he,hr'⟩ := Nat.find_spec hP
  rw [he]
  exact observedGradientRouteIntegral_eq_difference L M K h z (w z) F hF x y r' hr'

theorem measurable_observedGradientDifference (L M K h : ℝ)
    (w : RootedZeroSignedSample b d → State d → ℂ) (hw : ∀ a, Measurable (fun z => w z a))
    (x y : Site d) :
    Measurable (observedGradientDifference (B := B) L M K h w x y) := by
  let Ω := RootedZeroSignedSample b d
  let P (z : Ω) (j : ℕ) := ∃ r : ObservedGradientRoute d,
    Encodable.decode (α := ObservedGradientRoute d) j = some r ∧
      observedGradientRoutePresent (B := B) L M K h z x y r
  have hP (j : ℕ) : MeasurableSet {z : Ω | P z j} := by
    cases hd : Encodable.decode (α := ObservedGradientRoute d) j with
    | none => simp [P,hd]
    | some r =>
      have he : {z : Ω | P z j} = {z | observedGradientRoutePresent (B := B) L M K h z x y r} := by
        ext z
        change (∃ r', Encodable.decode j = some r' ∧ _) ↔ _
        rw [hd]
        exact ⟨fun ⟨r',he,hr'⟩ => (Option.some.inj he).symm ▸ hr', fun hz => ⟨r,rfl,hz⟩⟩
      rw [he]
      exact measurableSet_observedGradientRoutePresent (B := B) (b := b) L M K h x y r
  let j (z : Ω) : Option ℕ := if e : ∃ j, P z j then some (Nat.find e) else none
  have hj : Measurable j := by
    apply measurable_to_countable'
    intro v
    cases v with
    | none =>
      have he : {z : Ω | j z = none} = (⋃ k, {z : Ω | P z k})ᶜ := by
        ext z
        simp only [mem_setOf_eq,mem_compl_iff,mem_iUnion]
        by_cases h : ∃ k, P z k <;> simp [j,h]
      change MeasurableSet {z : Ω | j z = none}
      rw [he]
      exact (MeasurableSet.iUnion hP).compl
    | some k =>
      have he : {z : Ω | j z = some k} =
          {z : Ω | P z k} ∩ ⋂ t : Fin k, {z : Ω | P z t}ᶜ := by
        ext z
        simp only [mem_setOf_eq,mem_inter_iff,mem_iInter,mem_compl_iff]
        by_cases h : ∃ k, P z k
        · simp only [j,dif_pos h,Option.some.injEq,Nat.find_eq_iff]
          exact and_congr_right fun _ => ⟨fun h t => h t t.isLt,
            fun h t ht => h ⟨t,ht⟩⟩
        · refine iff_of_false (by simp [j,h]) (fun hh => h ⟨k,hh.1⟩)
      change MeasurableSet {z : Ω | j z = some k}
      rw [he]
      exact (hP k).inter (MeasurableSet.iInter fun t => (hP t).compl)
  let read : Ω × Option ℕ → ℂ := fun v =>
    match v.2.bind (Encodable.decode (α := ObservedGradientRoute d)) with
    | none => 0
    | some r => observedGradientRouteIntegral (w v.1) r
  have hm : Measurable read := by
    apply measurable_from_prod_countable_left
    intro e
    cases he : e.bind (Encodable.decode (α := ObservedGradientRoute d)) with
    | none => simpa only [read,he] using (measurable_const : Measurable (fun _ : Ω => (0:ℂ)))
    | some r => simpa only [read,he] using measurable_observedGradientRouteIntegral w hw r
  have he : observedGradientDifference (B := B) L M K h w x y = read ∘ fun z => (z,j z) := by
    funext z
    unfold observedGradientDifference
    by_cases h : ∃ k, P z k
    · obtain ⟨r,hr,_⟩ := Nat.find_spec h
      simp [P,read,j,h,hr]
    · simp [P,read,j,h]
  rw [he]
  exact hm.comp (measurable_id.prodMk hj)

/-- The ordinary source core is connected by the observed oriented
incidences when each incidence is allowed in either route direction. -/
theorem ae_sourceObservedCore_gradientRoute {n : ℕ} (hb : 3 ≤ b)
    (L M K h p : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0) :
    ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ x y,
      x ∈ zeroSampleCore (B := B) L M K h z.1 →
      y ∈ zeroSampleCore (B := B) L M K h z.1 →
      ∃ r, observedGradientRoutePresent (B := B) L M K h z x y r := by
  let ν := (gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)
  let μ := zeroObservedLaw b (n+3) p rank
  let : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  have hm := (zeroObservedLaw_geometry_preserves (b := b) p rank hr).quasiMeasurePreserving
  have hex := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b (n+3))
    (ν := markedEnvironmentLaw (n+3) p)).ae (digitRootBox_exhausts_ae (B := B) (by omega) (NeZero.pos B))
  have hstraight := (measurePreserving_snd (μ := gridDigitLaw b (n+3))
    (ν := markedEnvironmentLaw (n+3) p)).quasiMeasurePreserving.ae
    (markedEnvironmentLaw_ae_blank_straight (n+3) p)
  filter_upwards [hm.ae hex,hm.ae hstraight,ae_zeroObservedEnd_reciprocal (B := B) L M K h rank hr p
    (by omega) hmiss] with z he hs hz
  intro x y hx hy
  let ω : Environment (n+3) := fun t => (z.1.2 t).2
  let core := zeroSampleCore (B := B) L M K h z.1
  have hcore : core = zeroCutMarkedGridCore (B := B) L M K h (fun t => (z.1.2 t).1)
      ω (anchorGeometryDigits z.1) :=
    zeroSampleCore_eq_of_exhaustion L M K h z.1 he
  have hconn : Relation.ReflTransGen (OriginalNamedAdj ω core) x y := by
    change x ∈ core at hx
    change y ∈ core at hy
    rw [hcore] at hx hy ⊢
    exact originalNamedCore_connected hb L M K h hcap hsize hpos z.1 he hs x hx y hy
  have hedge (a t : Site (n+3)) (hat : OriginalNamedAdj ω core a t) :
      ∃ r, observedGradientRoutePresent (B := B) L M K h z a t r := by
    obtain ⟨s,v,j,hs,_,hNR,hret,hends⟩ := hat
    have hstar : s.2 ∈ zeroCurrentPorts ω core s.1 := by
      simp [zeroCurrentPorts,hs,hNR]
    obtain ⟨v',hv',he',hback,hbit⟩ := hz s hstar
    have hhead : observedZeroEndpoint (B := B) L M K h s z = some (.inl v) := by
      change (namedReturn ω (fun _ => false) core (.inl s)).map Prod.snd = _
      rw [hret]
      rfl
    have hv : v' = v := Sum.inl.inj (Option.some.inj (he'.symm.trans hhead))
    subst v'
    cases hsign : z.2 s with
    | false =>
      have hj : zeroOrientedJoin (B := B) L M K h v s z :=
        ⟨⟨hv',by simp [hbit,hsign]⟩,hback⟩
      rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨[(v,s,true)],rfl,hj,rfl⟩
      · exact ⟨[(v,s,false)],rfl,hj,rfl⟩
    | true =>
      have hj : zeroOrientedJoin (B := B) L M K h s v z :=
        ⟨⟨hstar,hsign⟩,hhead⟩
      rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨[(s,v,false)],rfl,hj,rfl⟩
      · exact ⟨[(s,v,true)],rfl,hj,rfl⟩
  clear hx hy
  induction hconn with
  | refl => exact ⟨[],rfl⟩
  | tail _ htail ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := hedge _ _ htail
    exact ⟨r++s,observedGradientRoutePresent_append L M K h z x _ _ r s hr hs⟩

/-- Recenter a site outside the retained core to its own cell anchor.
Both the actual core and the replacement transform by a cell shift. -/
noncomputable def sourceGradientSite (L M K h : ℝ) (z : RootedZeroSignedSample b d) (x : Site d) : Site d :=
  if x ∈ zeroSampleCore (B := B) L M K h z.1 then x
  else zeroObservedAnchorSite (B := B) L M K h (walkCellIndex B x) z

theorem measurable_sourceGradientSite (L M K h : ℝ) (x : Site d) :
    Measurable (fun z : RootedZeroSignedSample b d => sourceGradientSite (B := B) L M K h z x) :=
  measurable_const.ite ((measurableSet_zeroSampleCore (B := B) L M K h x).preimage measurable_fst)
    (measurable_zeroObservedAnchorSite (B := B) L M K h (walkCellIndex B x))

/-- Choose a measurable invariant conull set for the countable physical
translations. This also makes the zero extension on its complement
exactly covariant. -/
theorem exists_observedInvariant_conull (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (P : RootedZeroSignedSample b d → Prop) (hP : ∀ᵐ z ∂zeroObservedLaw b d p rank, P z) :
    ∃ E : Set (RootedZeroSignedSample b d), MeasurableSet E ∧
      (∀ᵐ z ∂zeroObservedLaw b d p rank, z ∈ E) ∧
      (∀ z ∈ E, P z) ∧
      ∀ q z, shiftZeroObserved (B := B) q z ∈ E ↔ z ∈ E := by
  let μ := zeroObservedLaw b d p rank
  let T := shiftZeroObserved (B := B) (b := b) (d := d)
  have hh : (univ : Set (RootedZeroSignedSample b d)) =ᵐ[μ] {z | P z} := by
    filter_upwards [hP] with z hz
    simp [hz]
  obtain ⟨S,hs,hSm,hSe⟩ := (nullMeasurableSet_univ.congr hh).exists_measurable_subset_ae_eq
  have ha : ∀ᵐ z ∂μ, z ∈ S := by
    filter_upwards [hSe,hP] with z hz h
    exact hz.mpr h
  let E := ⋂ q : Site d, T q ⁻¹' S
  have hT q := shiftZeroObserved_preserves (B := B) (b := b) p q rank hr
  refine ⟨E,MeasurableSet.iInter (fun q => hSm.preimage (hT q).measurable),?_,?_,?_⟩
  · have hAll : ∀ᵐ z ∂μ, ∀ q : Site d, T q z ∈ S :=
      ae_all_iff.mpr (fun q => (hT q).quasiMeasurePreserving.ae ha)
    simpa only [E,mem_iInter,mem_preimage] using hAll
  · intro z hz
    apply hs
    have := mem_iInter.mp hz 0
    simpa only [mem_preimage,T,shiftZeroObserved_zero] using this
  · intro q z
    simp only [E,mem_iInter,mem_preimage,T,shiftZeroObserved_add]
    exact ⟨fun h r => by simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using h (r-q),fun h r => h (q+r)⟩

/-- The abstract potential supplied by the common weak field can be
replaced by a measurable physical potential with exactly covariant
increments on all sites. Its differences agree on the actual core. -/
theorem exists_sourceMeasurableGradientPotential {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (ρ : ℝ≥0∞) (hρ : ρ ≤ 1/2)
    (witness : ∀ a j, FullBoxWitnessBound (d := n+3) a B b j p L K M h ρ)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (w : RootedZeroSignedSample b (n+3) → State (n+3) → ℂ)
    (hw : ∀ a, Measurable (fun z => w z a))
    (hcov : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ q a,
      w z (shiftState (cellOffset B q) a) = w (shiftZeroObserved (B := B) q z) a)
    (F : RootedZeroSignedSample b (n+3) → Site (n+3) → ℂ)
    (hF : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ a t,
      zeroOrientedJoin (B := B) L M K h a t z → w z a = F z t.1-F z a.1) :
    ∃ G : RootedZeroSignedSample b (n+3) → Site (n+3) → ℂ,
      (∀ x, Measurable (fun z => G z x)) ∧
      (∀ q z x y, G z (cellOffset B q+y)-G z (cellOffset B q+x) =
        G (shiftZeroObserved (B := B) q z) y-G (shiftZeroObserved (B := B) q z) x) ∧
      ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ x y,
        x ∈ zeroSampleCore (B := B) L M K h z.1 → y ∈ zeroSampleCore (B := B) L M K h z.1 →
        G z y-G z x = F z y-F z x := by
  let μ := zeroObservedLaw b (n+3) p rank
  let T := shiftZeroObserved (B := B) (b := b) (d := n+3)
  let core (z : RootedZeroSignedSample b (n+3)) := zeroSampleCore (B := B) L M K h z.1
  let anchor := zeroObservedAnchorSite (B := B) (b := b) (d := n+3) L M K h
  let site := sourceGradientSite (B := B) (b := b) (d := n+3) L M K h
  have hgeom := zeroObservedLaw_geometry_preserves (b := b) p rank hr
  have hEx := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b (n+3))
    (ν := markedEnvironmentLaw (n+3) p)).ae (digitRootBox_exhausts_ae (B := B) (by omega) (NeZero.pos B))
  have hAnch : ∀ᵐ z ∂μ, ∀ q, anchor q z ∈ core z := by
    have ht := ae_all_iff.mpr (fun q => ae_zeroObservedAnchorSite_core (B := B) hb L K M h p
      hsize hpos rank hr q ρ hρ witness)
    filter_upwards [ht,hgeom.quasiMeasurePreserving.ae hEx] with v hv he
    intro q
    change anchor q v ∈ zeroSampleCore (B := B) L M K h v.1
    rw [zeroSampleCore_eq_of_exhaustion L M K h v.1 he]
    exact hv q
  have hSite : ∀ᵐ z ∂μ, ∀ q x, site z (cellOffset B q+x) = cellOffset B q + site (T q z) x := by
    filter_upwards [hgeom.quasiMeasurePreserving.ae
      (ae_zeroSampleCore_translate (B := B) L M K h p (by omega : 1 < b))] with z hz
    intro q x
    have h := hz q x
    change x ∈ core (T q z) ↔ cellOffset B q+x ∈ core z at h
    unfold site sourceGradientSite
    change (if cellOffset B q+x ∈ core z then cellOffset B q+x
      else anchor (walkCellIndex B (cellOffset B q+x)) z) = cellOffset B q +
      (if x ∈ core (T q z) then x else anchor (walkCellIndex B x) (T q z))
    rw [walkCellIndex_translate]
    dsimp only [anchor,T]
    rw [zeroObservedAnchorSite_translate,← h]
    split <;> rfl
  have P : ∀ᵐ z ∂μ,
      (∀ q, anchor q z ∈ core z) ∧
      (∀ q x, site z (cellOffset B q+x) = cellOffset B q + site (T q z) x) ∧
      (∀ x y, x ∈ core z → y ∈ core z → ∃ r, observedGradientRoutePresent (B := B) L M K h z x y r) ∧
      (∀ q a t, zeroOrientedJoin (B := B) L M K h a t (T q z) ↔
        zeroOrientedJoin (B := B) L M K h (shiftState (cellOffset B q) a) (shiftState (cellOffset B q) t) z) ∧
      (∀ q a, w z (shiftState (cellOffset B q) a) = w (T q z) a) ∧
      (∀ a t, zeroOrientedJoin (B := B) L M K h a t z → w z a = F z t.1-F z a.1) := by
    filter_upwards [hAnch,hSite,ae_sourceObservedCore_gradientRoute (B := B) hb L M K h p hcap hsize hpos
      rank hr hmiss,ae_zeroOrientedJoin_cellTranslate (B := B) L M K h p rank hr (by omega),
      hcov,hF] with z za zs zr zj zc zf
    exact ⟨za,zs,zr,zj,zc,zf⟩
  obtain ⟨E,hEm,hE,hGood,hET⟩ := exists_observedInvariant_conull (B := B) p rank hr _ P
  let A (z : RootedZeroSignedSample b (n+3)) x :=
    observedGradientDifference (B := B) L M K h w (anchor 0 z) (site z x) z
  let G z x := E.indicator (fun z => A z x) z
  have hg (z) (hz : z ∈ E) (x : Site (n+3)) : G z x = F z (site z x)-F z (anchor 0 z) := by
    have hs : site z x ∈ core z := by
      unfold site sourceGradientSite
      split
      · assumption
      · exact (hGood z hz).1 _
    obtain ⟨r,hr'⟩ := (hGood z hz).2.2.1 _ _ ((hGood z hz).1 0) hs
    dsimp only [G]
    rw [indicator_of_mem hz]
    exact observedGradientDifference_eq_of_route L M K h w _ _ z (F z)
      (hGood z hz).2.2.2.2.2 r hr'
  refine ⟨G,?_,?_,?_⟩
  · intro x
    apply Measurable.indicator _ hEm
    let V (v : RootedZeroSignedSample b (n+3) × (Site (n+3) × Site (n+3))) :=
      observedGradientDifference (B := B) L M K h w v.2.1 v.2.2 v.1
    have hV : Measurable V := by
      apply measurable_from_prod_countable_left
      intro t
      exact measurable_observedGradientDifference L M K h w hw t.1 t.2
    exact hV.comp (measurable_id.prodMk ((measurable_zeroObservedAnchorSite (B := B) L M K h 0).prodMk
      (measurable_sourceGradientSite (B := B) L M K h x)))
  · intro q z x y
    by_cases hz : z ∈ E
    · have hz' := (hET q z).mpr hz
      rw [hg z hz,hg z hz,hg _ hz',hg _ hz',
        (hGood z hz).2.1 q x,(hGood z hz).2.1 q y]
      have hs (a : Site (n+3)) : site (T q z) a ∈ core (T q z) := by
        unfold site sourceGradientSite
        split
        · assumption
        · exact (hGood _ hz').1 _
      obtain ⟨r,hr'⟩ := (hGood _ hz').2.2.1 _ _ (hs x) (hs y)
      have h1 := observedGradientRouteIntegral_eq_difference L M K h (T q z)
        (w (T q z)) (F (T q z)) (hGood _ hz').2.2.2.2.2 _ _ r hr'
      have h2 := observedGradientRouteIntegral_eq_difference L M K h (T q z) (w (T q z))
        (fun a => F z (cellOffset B q+a)) (fun a t hj => by
          rw [← (hGood z hz).2.2.2.2.1 q a]
          exact (hGood z hz).2.2.2.2.2 _ _ (((hGood z hz).2.2.2.1 q a t).mp hj)) _ _ r hr'
      linear_combination h1 - h2
    · have hz' : T q z ∉ E := fun he => hz ((hET q z).mp he)
      change G z (cellOffset B q+y)-G z (cellOffset B q+x) = G (T q z) y-G (T q z) x
      simp only [G,indicator_of_notMem hz,indicator_of_notMem hz',sub_zero]
  · filter_upwards [hE] with z hz
    intro x y hx hy
    rw [hg z hz,hg z hz]
    have hx' : site z x = x := if_pos hx
    have hy' : site z y = y := if_pos hy
    rw [hx',hy']
    ring

end LorentzMirror.Homogenization
