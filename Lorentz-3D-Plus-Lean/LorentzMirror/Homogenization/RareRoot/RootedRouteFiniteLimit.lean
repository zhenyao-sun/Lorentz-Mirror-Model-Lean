import LorentzMirror.Homogenization.RareRoot.RootedAnchorComparison
import LorentzMirror.Homogenization.RareRoot.DyadicPalmMoment

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- All links of the comparison cube have their actual selected
original route with both chosen anchor heights fitting the window. -/
def rootedDyadicRouteGood (L M K h : ℝ) (scale : ℕ) (z : RootedSignedSample b d) : Prop :=
  let geometry : AnchorGeometrySample b d := (z.1.1,z.1.2.1)
  ∀ a ∈ exclusionCubeEdges (0 : Site d) (2*scale),
    ∃ w m₁ m₂ x y, selectOriginalAnchorRoute (B := B) L M K h geometry a.1 a.2 = some w ∧
      rootedOldAnchor (B := B) L M K h a.1 z = some (m₁,x) ∧
      rootedOldAnchor (B := B) L M K h (a.1 + Port.displacement (a.2,true)) z = some (m₂,y) ∧
      b^(max m₁ m₂) ≤ scale

/-- All selected words whose old ancestor heights fit the dyadic
comparison cube replay simultaneously in the large finite chart,
with a single finite set of original physical intervals. -/
theorem rootedDyadicRouteCertificates_eventually
    (L M K h : ℝ) (scale : ℕ) (z : RootedSignedSample b d)
    (hfit : rootedDyadicRouteGood (B := B) L M K h scale z)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (sampleDigits z.1) n) :
    let S := exclusionCubeEdges (0 : Site d) (2*scale)
    let geometry : AnchorGeometrySample b d := (z.1.1,z.1.2.1)
    ∃ route : ∀ a : S, SelectedRouteComparison (B := B) L M K h geometry a.val,
      (∀ a : S, ∃ m, rootedOldAnchor (B := B) L M K h a.val.1 z = some (m,(route a).start)) ∧
      (∀ a : S, ∃ m, rootedOldAnchor (B := B) L M K h
        (a.val.1 + Port.displacement (a.val.2,true)) z = some (m,(route a).finish)) ∧
      ∃ intervals : Finset (OriginalAxialInterval (fun x => sampleMark z.1 x)),
        (∀ a : S, ((route a).intervalList L M K h).toFinset ⊆ intervals) ∧
        (∀ interval ∈ intervals, ∀ n ≤ interval.gap,
          cellWithin (4*scale) (gridCellIndex B (interval.site n)) 0) ∧
        ∀ᶠ n in atTop, ∀ interval : intervals, Nonempty (AxialIntervalInVolume
          (rootedCurrentVolume (B := B) n z) (sampleMatching z.1) (rootedCurrentCore (B := B) L M K h n z) interval.val) := by
  intro S geometry
  have hroute (a : S) : ∃ P : SelectedRouteComparison (B := B) L M K h geometry a.val,
      (∃ m, rootedOldAnchor (B := B) L M K h a.val.1 z = some (m,P.start)) ∧
      (∃ m, rootedOldAnchor (B := B) L M K h
        (a.val.1 + Port.displacement (a.val.2,true)) z = some (m,P.finish)) ∧
      P.radius ≤ 2*scale := by
    obtain ⟨w,m₁,m₂,x,y,hw,hx,hy,hheight⟩ := hfit a.val a.property
    obtain ⟨s₁,s₂,u,v,hu,hv,hvalid⟩ := ((selectOriginalAnchorRoute_some_iff
      L M K h geometry a.val.1 a.val.2 w).mp hw).1
    change rootedOldAnchor (B := B) L M K h a.val.1 z = some (s₁,u) at hu
    change rootedOldAnchor (B := B) L M K h (a.val.1 + Port.displacement (a.val.2,true)) z =
      some (s₂,v) at hv
    rw [hx] at hu
    rw [hy] at hv
    cases Option.some.inj hu
    cases Option.some.inj hv
    exact ⟨⟨w,hw,2*b^(max m₁ m₂),x,y,hvalid⟩,⟨m₁,hx⟩,⟨m₂,hy⟩,Nat.mul_le_mul_left 2 hheight⟩
  let route (a : S) := (hroute a).choose
  let intervals := (Finset.univ : Finset S).biUnion fun a => ((route a).intervalList L M K h).toFinset
  have hm (a : S) : ((route a).intervalList L M K h).toFinset ⊆ intervals :=
    fun interval hI => Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ a,hI⟩
  have hwindow (interval : OriginalAxialInterval (fun x => sampleMark z.1 x)) (hI : interval ∈ intervals)
      (m : ℕ) (hgap : m ≤ interval.gap) : cellWithin (4*scale) (gridCellIndex B (interval.site m)) 0 := by
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hI
    have hq : cellWithin (2*scale) a.val.1 0 := by
      obtain ⟨e,_,he⟩ := Finset.mem_map.mp a.property
      exact (congrArg Prod.fst he) ▸ exclusionCubeSite_within 0 _ e.2.val
    exact (route a).interval_sites_coarse L M K h scale hq (hroute a).choose_spec.2.2
      interval (List.mem_toFinset.mp ha) m hgap
  refine ⟨route,fun a => (hroute a).choose_spec.1,fun a => (hroute a).choose_spec.2.1,intervals,hm,hwindow,?_⟩
  let Q (interval : OriginalAxialInterval (fun x => sampleMark z.1 x)) (n : ℕ) :=
    Nonempty (AxialIntervalInVolume (rootedCurrentVolume (B := B) n z) (sampleMatching z.1)
      (rootedCurrentCore (B := B) L M K h n z) interval)
  refine ((eventually_all_finite (p := Q) intervals.finite_toSet).mpr ?_).mono
    (fun _ hn interval => hn interval.val interval.property)
  intro interval hinter
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hinter
  obtain ⟨letter,_,he⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Finset.range (letter.val.2.2.1+1),
      letter.val.site (gridCellCorner B a.val.1) m ∈ digitRootBox B (sampleDigits z.1) n :=
    (eventually_all_finite (Finset.range (letter.val.2.2.1+1)).finite_toSet).mpr (fun m _ => hex _)
  filter_upwards [hevent] with n hn
  rw [← he]
  exact originalRouteLetter_cutCertificate_retained (NeZero.pos b) L M K h
    ((route a).valid.2.2 letter.val letter.property) (sampleCut z.1) n fun m hm =>
    hn m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- A concrete finite-box majorant for one dyadic physical variation.
The root gate and window cap are evaluated in the same finite box as
the replays. The right side uses only measurable original-law charges. -/
theorem rootedDyadicVariation_le_liminf_charge
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d) (r : PositiveRootSlot d)
    (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (scale H : ℕ) (z : RootedSignedSample b d)
    (hfit : rootedDyadicRouteGood (B := B) L M K h scale z)
    (hblank : ∀ x, sampleMark z.1 x = false → sampleMatching z.1 x = Matching.straight d)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (sampleDigits z.1) n)
    (hv : ∀ a m x, rootedOldAnchor (B := B) L M K h a z = some (m,x) →
      Tendsto (fun n => groundedChartValue (rootedGroundedFiniteChart (B := B) L M K h rank hr n z)
        f (.inl (x,ref))) atTop
        (𝓝 (chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z) (.inl (x,ref)) f)))
    (hgate : ∀ᶠ n in atTop,
      let V := rootedCurrentVolume (B := B) n z
      let C := rootedCurrentCore (B := B) L M K h n z
      let s := rootedCurrentSigns (B := B) rank hr n z
      let R := groundedComparisonRadius B scale
      finiteDoubleSource V (sampleMatching z.1) C s r ∧
        ((positiveRootSlots V).filter fun a =>
          V.cut a.bond = true ∧ cellWithin (R+R) a.1 r.1).card ≤ H) :
    let R := groundedComparisonRadius B scale
    let corner : Site d := fun _ => -(R : ℤ)
    let S := exclusionCubeEdges 0 (2*scale)
    let N := originalWindowLoadSq (B := B) L M K h corner (2*R+1) S z
    ENNReal.ofReal (exclusionCubeVariation
      (fun q => rootedAnchorWalkValue (B := B) L M K h rank f ref q z) 0 (2*scale)) ≤
      liminf (fun n => (ENNReal.ofReal
        (rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H z)) ^ (1/2 : ℝ) *
          N ^ (1/2 : ℝ)) atTop := by
  intro R corner S N
  let geometry : AnchorGeometrySample b d := (z.1.1,z.1.2.1)
  let u (n : ℕ) (x : Site d) := groundedChartValue
    (rootedGroundedFiniteChart (B := B) L M K h rank hr n z) f (.inl (x,ref))
  let g (x : Site d) := rootedAnchorWalkValue (B := B) L M K h rank f ref x z
  obtain ⟨route,hleft,hright,intervals,hcover,hwindow,hcert⟩ :=
    rootedDyadicRouteCertificates_eventually L M K h scale z hfit hex
  have hstart (J : OriginalAxialInterval (fun x => sampleMark z.1 x)) (hJ : J ∈ intervals) :
      J.start ∈ CutVolume.cellSites corner (2*R+1) := by
    have hc := hwindow J hJ 0 (Nat.zero_le _)
    rw [J.site_zero] at hc
    have h0 : (0 : Site d) ∈ CutVolume.cellSites 0 B := by
      rw [mem_cellSites_iff_coordinates]
      intro i
      simp only [Pi.zero_apply,zero_mul,zero_add]
      exact ⟨le_rfl,by exact_mod_cast NeZero.pos B⟩
    have hp := coarseWindow_inside_groundedComparison (0 : Site d) J.start scale h0 hc
    have hm := (mem_physicalRootWindow (0 : Site d) R (J.start,J.axis)).mpr hp
    simpa only [corner,Pi.zero_apply,zero_sub] using (Finset.mem_product.mp hm).1
  let Lₙ (n : ℕ) := ENNReal.ofReal (∑ a : S, ‖u n (route a).start - u n (route a).finish‖)
  have ht : Tendsto Lₙ atTop (𝓝 (ENNReal.ofReal (exclusionCubeVariation g 0 (2*scale)))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    unfold exclusionCubeVariation
    rw [← Finset.sum_coe_sort S]
    apply tendsto_finsetSum
    intro a _
    obtain ⟨m,hm⟩ := hleft a
    obtain ⟨j,hj⟩ := hright a
    have h₁ := hv a.val.1 m (route a).start hm
    have h₂ := hv (a.val.1 + Port.displacement (a.val.2,true)) j (route a).finish hj
    have hg₁ : g a.val.1 = chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
        (.inl ((route a).start,ref)) f := by simp [g,rootedAnchorWalkValue,hm]
    have hg₂ : g (a.val.1 + Port.displacement (a.val.2,true)) =
        chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
          (.inl ((route a).finish,ref)) f := by simp [g,rootedAnchorWalkValue,hj]
    change Tendsto (fun n => ‖u n (route a).start - u n (route a).finish‖) atTop
      (𝓝 ‖g (a.val.1 + Port.displacement (a.val.2,true)) - g a.val.1‖)
    rw [norm_sub_rev,hg₁,hg₂]
    exact (h₁.sub h₂).norm
  rw [← ht.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (isCoboundedUnder_ge_of_le atTop fun _ => le_top)
  filter_upwards [hgate,hcert] with n hcap hcert'
  let V := rootedCurrentVolume (B := B) n z
  let C := rootedCurrentCore (B := B) L M K h n z
  let s := rootedCurrentSigns (B := B) rank hr n z
  let cert (J : intervals) := Classical.choice (hcert' J)
  have hmarked (x : Site d) (hx : x ∈ C) : sampleMark z.1 x = true := by
    change x ∈ V.retainedCore (sampleMatching z.1) (sampleMark z.1) _ _ at hx
    simp only [CutVolume.retainedCore,Finset.mem_filter] at hx
    exact hx.2.1
  have hwood := selectedRouteFamily_grounded_window_cauchy L M K h S route intervals cert
    hcover hmarked hblank s f hf ref r.1 scale hrCell hwindow corner (2*R+1) hstart
  have hwave : rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H z =
      finiteGroundedWindow V (sampleMatching z.1) C s f r.1 R := by
    unfold rootedFiniteGroundedChargeAt finiteGroundedChargeAt
    exact ite_eq_left hcap
  let energy := rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H z
  let load : ℝ := 4 * ∑ v ∈ originalPortWindow corner (2*R+1),
    (routeUseCount S (selectedOriginalPortUse (B := B) L M K h (v.1,v.2,true)) geometry)^2
  have he : 0 ≤ energy := finiteGroundedChargeAt_nonneg _ _ _ _ _ _ _ _
  have hl : 0 ≤ load := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change Lₙ n ≤ (ENNReal.ofReal energy) ^ (1/2 : ℝ) *(ENNReal.ofReal load) ^ (1/2 : ℝ)
  rw [ENNReal.ofReal_rpow_of_nonneg he (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hl (by norm_num),← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ Real.sqrt (rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H z) * _
  rw [hwave]
  exact hwood

end LorentzMirror.Homogenization
