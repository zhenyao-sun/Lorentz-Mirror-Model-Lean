module

public import Lorentz.EntranceRouteCuts
public import Lorentz.RouteChainCap

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery LocalCounts unitInterval MeasureTheory
open scoped ENNReal BigOperators

/-- Count the actual physically joined routes by left window only. The
right window is determined by the terminal exit. -/
def entranceTubeTraceTest (c : Vertex) (R g : ℝ) (l : List Dart) : Prop :=
  let N := entranceNormalizer c R
  ∃ first e : Dart, l.head? = some first ∧ l.getLast? = some e ∧
    entranceBand g 0 (N first.tail.toPoint) ∧ entranceNear g 0 (N first.tail.toPoint) ∧
    entranceBand g 6 (N e.head.toPoint) ∧ entranceFar g 6 (N e.head.toPoint) ∧
    ∀ d ∈ l, ∀ t : I, ∃ j : Fin 7, entranceBand g j.val (N (d.point t))

noncomputable def entranceTubeCount (c : Vertex) (R g : ℝ) (ω : Config) : ℕ :=
  orientedWindowCount (entranceUnionCut (entranceLegCut c R g)) (entranceTubeTraceTest c R g) ω

private theorem entranceLong_sub (c : Vertex) (R : ℝ) (i : ℕ) (p q : Point) :
    entranceLong i (entranceNormalizer c R q) - entranceLong i (entranceNormalizer c R p) =
      (entranceLong i q - entranceLong i p) / R := by
  unfold entranceLong
  split <;> change _ = _ / R <;> simp [entranceNormalizer] <;> ring

private theorem spanTest_of_entranceLong {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (e : Dart) (he : (a.trace ω).getLast? = some e) (i : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (h : s ≤ entranceLong i e.head.toPoint - entranceLong i a.dart.tail.toPoint) :
    spanTest Set.univ s (a.trace ω) := by
  have ha : a.dart ∈ a.trace ω := List.mem_of_head? (terminal_head?_eq a ω)
  have hb : e ∈ a.trace ω := List.mem_of_getLast? he
  refine ⟨a.dart.tail.toPoint, ⟨Set.mem_univ _, a.dart, ha, 0, by norm_num, by simp [Dart.point]⟩,
    e.head.toPoint, ⟨Set.mem_univ _, e, hb, 1, by norm_num, by simp [Dart.point]⟩, ?_⟩
  unfold euclideanDistance
  apply (Real.le_sqrt hs (by positivity)).mpr
  have hk := pow_le_pow_left₀ hs h 2
  change s^2 ≤ ((a.dart.tail.1 : ℝ) - e.head.1)^2 + ((a.dart.tail.2 : ℝ) - e.head.2)^2
  unfold entranceLong at hk
  split at hk <;> simp only [Vertex.toPoint] at hk <;>
    nlinarith [sq_nonneg ((a.dart.tail.1 : ℝ) - e.head.1), sq_nonneg ((a.dart.tail.2 : ℝ) - e.head.2)]

theorem entranceLeftover_long {c : Vertex} {R g : ℝ} (hR : 0 < R)
    {cuts : Fin 7 → Finset Vertex} {ω Ω : Config}
    (P : EntranceStripPaths g (entranceNormalizer c R) cuts ω) (hg : |g| ≤ 0.4)
    (hLeft : ∀ i : Fin 6, ((P.liftedStart hg i.succ).trace Ω).getLast? = some (P.last i.castSucc))
    (a : CutStub (entranceUnionCut cuts)) (ha : a ∈ P.leftoverLabels hg) :
    spanTest Set.univ (R / 1000) (a.trace Ω) := by
  have hm : ∃ i : Fin 6, a = P.liftedStart hg i.succ := by
    simp [EntranceStripPaths.leftoverLabels, routeChainLabels] at ha
    rcases ha with h | h | h | h | h | h
    · exact ⟨5, h⟩
    · exact ⟨4, h⟩
    · exact ⟨3, h⟩
    · exact ⟨2, h⟩
    · exact ⟨1, h⟩
    · exact ⟨0, h⟩
  obtain ⟨i, rfl⟩ := hm
  have hSep := entranceBand_leftover_span g i.val i.isLt _ _ (P.start_mem_band i.succ) (P.far i.castSucc)
  change (0.001 : ℝ) ≤ entranceLong i.val (entranceNormalizer c R (P.last i.castSucc).head.toPoint) -
    entranceLong i.val (entranceNormalizer c R (P.start i.succ).dart.tail.toPoint) at hSep
  rw [entranceLong_sub] at hSep
  have hs := (le_div_iff₀ hR).mp hSep
  exact spanTest_of_entranceLong _ _ _ (hLeft i) i.val (by positivity) (by
    change R / 1000 ≤ entranceLong i.val (P.last i.castSucc).head.toPoint -
      entranceLong i.val (P.start i.succ).dart.tail.toPoint
    linarith)

noncomputable def entranceLegStarts (c : Vertex) (R g : ℝ) (ω : Config) (j : Fin 7) :
    Finset (CutStub (entranceLegCut c R g j)) :=
  open Classical in Finset.univ.filter fun a ↦ entranceLegTest c R g j (a.trace ω)

@[simp] theorem entranceLegStarts_card (c : Vertex) (R g : ℝ) (ω : Config) (j : Fin 7) :
    (entranceLegStarts c R g ω j).card =
      orientedWindowCount (entranceLegCut c R g j) (entranceLegTest c R g j) ω := rfl

noncomputable def entrancePicks (c : Vertex) (R g : ℝ) (ω : Config) :
    Finset ((j : Fin 7) → CutStub (entranceLegCut c R g j)) :=
  Fintype.piFinset (entranceLegStarts c R g ω)

/-- Every simultaneous choice of seven actual gate crossings has the checked
physical route surgery, with exact exterior ports and long leftovers. -/
noncomputable def entrancePaths_of_picks (c : Vertex) {R : ℝ} (hR : 1000 ≤ R)
    (g : ℝ) (ω : Config) (r : entrancePicks c R g ω) :
    EntranceStripPaths g (entranceNormalizer c R) (entranceLegCut c R g) ω := by
  classical
  have hh (j : Fin 7) := entranceLeg_crossing c hR g j (r.val j) ω
    ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp r.property j)).2)
  choose last hlast hnear hfar hband using hh
  exact ⟨r.val, last, hlast, fun _ _ hv ↦ entranceLegCut_mem_band c (by linarith) _ _ hv, hband, hnear, hfar⟩

/-- The product of the seven crossing counts in every good filling supplies
seven-leg input records. Each output drops the six long leftover labels at a
cost of at most the sixth power of their oriented cap. -/
theorem entranceTube_mean_from_good (q : ℝ) (hq : 0 < q ∧ q < 1) (c : Vertex) {R g : ℝ}
    (hR : 1000 ≤ R) (hg : |g| ≤ 0.4) (k cap : ℕ)
    (good : Finset (entranceUnionCut (entranceLegCut c R g) → Pairing))
    (hgood : ∀ f ∈ good,
      let U := entranceUnionCut (entranceLegCut c R g)
      let ω := Adaptive.extendFilling U f
      (∀ j : Fin 7, k ≤ orientedWindowCount (entranceLegCut c R g j) (entranceLegTest c R g j) ω) ∧
        longCount U Set.univ (R / 1000) ω ≤ cap) :
    (iidLaw q hq).real ((fun (ω : Config) (v : entranceUnionCut (entranceLegCut c R g)) ↦ ω v) ⁻¹'
        (good : Set (entranceUnionCut (entranceLegCut c R g) → Pairing))) * (k : ℝ)^7 ≤
      (2 * (finiteEnergy q).toReal)^6 * (2 * ((cap : ℝ)+12))^6 *
        ∫ ω, (entranceTubeCount c R g ω : ℝ) ∂iidLaw q hq := by
  classical
  let cuts := entranceLegCut c R g
  let U := entranceUnionCut cuts
  let mass (f : U → Pairing) := iidLaw q hq (patternCylinder U (Adaptive.extendFilling U f))
  let w (f : U → Pairing) := Adaptive.extendFilling U f
  let starts (f : U → Pairing) := entrancePicks c R g (w f)
  let labels := good.sigma starts
  let F (r : labels) := r.val.1
  let P (r : labels) := entrancePaths_of_picks c hR g (w (F r))
    ⟨r.val.2, (Finset.mem_sigma.mp r.property).2⟩
  let idLabels (r : labels) := ((P r).liftedStart hg 0, (P r).leftoverLabels hg)
  let old (r : labels) : RouteChainRecord U := (w (F r), idLabels r)
  have hExt (r : labels) := entrance_route_switch g hg (entranceNormalizer c R)
    (entranceNormalizer_injective c (by linarith)) cuts (w (F r)) (P r)
  choose Ω changed hSub hCard hAgree hExit hTube hLeft hUndo using hExt
  let out (r : labels) : RouteChainRecord U := (Ω r, idLabels r)
  let os := (Finset.univ : Finset labels).image out
  have hInj : Function.Injective old := by
    intro r s h
    have hf : F r = F s := by
      funext v
      exact (Adaptive.extendFilling_apply (F r) v).symm.trans
        ((congrFun (congrArg Prod.fst h) v).trans (Adaptive.extendFilling_apply (F s) v))
    have hlabels : idLabels r = idLabels s := congrArg Prod.snd h
    have h₀ : (P r).liftedStart hg 0 = (P s).liftedStart hg 0 := congrArg Prod.fst hlabels
    have hrest : (P r).leftoverLabels hg = (P s).leftoverLabels hg := congrArg Prod.snd hlabels
    simp only [EntranceStripPaths.leftoverLabels, routeChainLabels, List.cons.injEq] at hrest
    apply Subtype.ext
    apply Sigma.ext hf
    apply heq_of_eq
    funext j
    apply stub_eq_of_dart_eq
    change ((P r).start j).dart = ((P s).start j).dart
    fin_cases j
    · exact congrArg (fun a : CutStub U ↦ a.dart) h₀
    · exact congrArg (fun a : CutStub U ↦ a.dart) hrest.2.2.2.2.2.1
    · exact congrArg (fun a : CutStub U ↦ a.dart) hrest.2.2.2.2.1
    · exact congrArg (fun a : CutStub U ↦ a.dart) hrest.2.2.2.1
    · exact congrArg (fun a : CutStub U ↦ a.dart) hrest.2.2.1
    · exact congrArg (fun a : CutStub U ↦ a.dart) hrest.2.1
    · exact congrArg (fun a : CutStub U ↦ a.dart) hrest.1
  have hsums := routeChain_weighted_count_indexed q hq 6 (Finset.univ : Finset labels) os old out changed
    hInj.injOn (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun r _ ↦ ⟨hSub r,hCard r⟩) (fun r _ ↦ hAgree r) (by intros; rfl)
    (fun r _ ↦ routeChainLabels_length _ _) (fun r _ ↦ hUndo r)
  let filling (o : RouteChainRecord U) : U → Pairing := fun v ↦ o.1 v
  have hOf (r : labels) : Adaptive.extendFilling U (filling (out r)) = Ω r := by
    funext v
    by_cases hv : v ∈ U
    · exact Adaptive.extendFilling_apply _ ⟨v,hv⟩
    · have he := hAgree r v (fun h ↦ hv (hSub r h))
      simpa [Adaptive.extendFilling, w, hv] using he
  let key (o : RouteChainRecord U) := (filling o, o.2.1)
  let result := (Finset.univ : Finset ((U → Pairing) × CutStub U)).filter fun o ↦
    entranceTubeTraceTest c R g (o.2.trace (w o.1))
  have hKey (o : RouteChainRecord U) (ho : o ∈ os) : key o ∈ result := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ho
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change entranceTubeTraceTest c R g (((P r).liftedStart hg 0).trace (Adaptive.extendFilling U (filling (out r))))
    rw [hOf r]
    exact ⟨_, _, terminal_head?_eq _ _, hExit r, (P r).start_mem_band 0, (P r).near 0,
      (P r).last_mem_band 6, (P r).far 6, hTube r⟩
  have hForget := routeChain_forget_leftovers (sites := U) q hq 6 (cap+12) (R/1000) os result key
    (fun z ↦ w z.1) hKey
    (by intro o ho; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ho; exact hOf r)
    (by
      intro a ha b hb he ht
      have ha' : w (key a).1 = a.1 := by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha; exact hOf r
      have hb' : w (key b).1 = b.1 := by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hb; exact hOf r
      exact Prod.ext ((ha'.symm.trans (congrArg (fun z ↦ w z.1) he)).trans hb')
        (Prod.ext (congrArg Prod.snd he) ht))
    (by
      intro o ho
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ho
      refine ⟨routeChainLabels_length _ _, entranceLeftover_long (by linarith) (P r) hg (hLeft r), ?_⟩
      have hb := longCount_le_of_agree_off U (changed r) Set.univ (R/1000) (w (F r)) (Ω r) (hAgree r)
      have hc := (hgood (F r) (Finset.mem_sigma.mp r.property).1).2
      change longCount U Set.univ (R/1000) (w (F r)) ≤ cap at hc
      change longCount U Set.univ (R/1000) (Ω r) ≤ cap + 12
      have hd := hCard r
      omega)
  have hOutput : (∑ z ∈ result, mass z.1) =
      ∑ f : U → Pairing, ((entranceTubeCount c R g (w f) : ℕ) : ℝ≥0∞) * mass f := by
    have hUniv : (Finset.univ : Finset ((U → Pairing) × CutStub U)) = Finset.univ ×ˢ Finset.univ := by simp
    simp only [result, hUniv, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  change (∑ o ∈ os, iidLaw q hq (patternCylinder U o.1)) ≤
    ((2 * (cap+12) : ℕ) : ℝ≥0∞)^6 * ∑ z ∈ result, mass z.1 at hForget
  rw [hOutput] at hForget
  have hInput : (∑ r : labels, mass (F r)) = ∑ f ∈ good, ((starts f).card : ℝ≥0∞) * mass f := by
    rw [Finset.sum_coe_sort labels (fun r ↦ mass r.1)]
    change ∑ r ∈ good.sigma starts, mass r.1 = _
    rw [Finset.sum_sigma]
    simp only [Finset.sum_const, nsmul_eq_mul]
  change (∑ r : labels, mass (F r)) ≤ _ at hsums
  rw [hInput] at hsums
  have hprod (f : U → Pairing) (hf : f ∈ good) : k^7 ≤ (starts f).card := by
    change k^7 ≤ (Fintype.piFinset (entranceLegStarts c R g (w f))).card
    rw [Fintype.card_piFinset]
    calc
      k^7 = ∏ _j : Fin 7, k := by simp
      _ ≤ _ := Finset.prod_le_prod fun j _ ↦ (hgood f hf).1 j
  have hlow : (∑ f ∈ good, (k : ℝ≥0∞)^7 * mass f) ≤
      ∑ f ∈ good, ((starts f).card : ℝ≥0∞) * mass f := by
    exact Finset.sum_le_sum fun f hf ↦ mul_le_mul' (by exact_mod_cast hprod f hf) le_rfl
  have ht := hlow.trans (hsums.trans (mul_le_mul_of_nonneg_left hForget (by positivity)))
  have hmass (f : U → Pairing) : mass f ≠ ∞ := measure_ne_top _ _
  have hA : (2 * finiteEnergy q : ℝ≥0∞)^6 ≠ ∞ := ENNReal.pow_ne_top
    (ENNReal.mul_ne_top (by norm_num) (finiteEnergy_ne_top q hq))
  have hB : (((2*(cap+12) : ℕ) : ℝ≥0∞)^6) ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hC : (∑ f : U → Pairing, ((entranceTubeCount c R g (w f) : ℕ) : ℝ≥0∞) * mass f) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun f _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hmass f))
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hA (ENNReal.mul_ne_top hB hC)) ht
  rw [ENNReal.toReal_sum (s := good) (f := fun f ↦ (k : ℝ≥0∞)^7 * mass f)
    (fun f _ ↦ ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)) (hmass f))] at hreal
  simp only [ENNReal.toReal_sum (fun f _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hmass f)),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_mul,
    Nat.cast_add, Nat.cast_ofNat, ENNReal.toReal_ofNat] at hreal
  have hGoodMass := Adaptive.fillingLaw_eventMass_eq_iid q hq U good
  have hMean := Adaptive.fillingLaw_mean_eq_iid q hq U
    (fun f ↦ (entranceTubeCount c R g (w f) : ℝ))
  have hr (ω : Config) : entranceTubeCount c R g (w (fun v : U ↦ ω v)) = entranceTubeCount c R g ω := by
    unfold entranceTubeCount orientedWindowCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro a _
    change entranceTubeTraceTest c R g (a.trace (w fun v : U ↦ ω v)) ↔ entranceTubeTraceTest c R g (a.trace ω)
    have ha : a.trace (w fun v : U ↦ ω v) = a.trace ω :=
      a.trace_eq_of_agree (fun v hv ↦ Adaptive.extendFilling_apply (fun v : U ↦ ω v) ⟨v,hv⟩)
    rw [ha]
  simp_rw [hr] at hMean
  change _ * _ ≤ _ * _ * ∫ ω, (entranceTubeCount c R g ω : ℝ) ∂iidLaw q hq
  rw [← hGoodMass, ← hMean]
  unfold Adaptive.eventMass Adaptive.FiniteLaw.mean
  simp only [Adaptive.fillingLaw_mass_eq_iid_cylinder, mass] at hreal ⊢
  rw [Finset.sum_mul]
  have hc : ((cap : ℝ≥0∞) + 12).toReal = (cap : ℝ) + 12 := by
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) (by norm_num)]
    simp
  simpa [hc, mul_comm, mul_assoc, mul_left_comm] using hreal

end Lorentz.Geometry
