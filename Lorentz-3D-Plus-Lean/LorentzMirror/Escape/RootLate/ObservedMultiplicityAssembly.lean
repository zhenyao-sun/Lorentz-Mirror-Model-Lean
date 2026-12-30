import LorentzMirror.Escape.RootLate.ActualLevelPathCount
import LorentzMirror.Escape.RootLate.ActualRootCompletion
import LorentzMirror.Escape.RootLate.OriginalRetainedReports
import LorentzMirror.Escape.RootLate.ObservedPathRelease
import LorentzMirror.Escape.RootLate.FixedObservationExhaustion

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Escape.Coefficient
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology

noncomputable def retainedGap (n b : ℕ) : ℝ :=
  ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))

noncomputable def levelPathBudget (n b width j : ℕ) (M α β : ℝ) : ℝ :=
  let gap := retainedGap n b
  let S := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt gap)+1)^2
  (2 * max S 1) * ((8*(100+1280*((n+3 : ℕ):ℝ)^2/α^2)/β) * (M/(width:ℝ)^(n+2))) *
    (gap^j + 1/((b^(n+3)-1 : ℕ):ℝ)^j)

set_option maxHeartbeats 650000 in
/-- On the original environment law, failure to see k+1 paths in
the fixed central level-j cube costs exactly the stated retained
path bound plus the probability that its original report fails the
retained test. -/
theorem centreLevel_originalPathFailure_le {n width : ℕ} [NeZero width]
    (b j above : ℕ) (hb : 3 ≤ b) (ha : 0 < above) (corner : Site (n+3))
    (M loss : ℕ) (h α β : ℝ) (hM : 1 ≤ M) (hα : 0 < α) (hβ : 0 < β)
    (hh : α*(M : ℝ) ≤ h) (hw : β*(width : ℝ)^(n+2) ≤ (width^(n+2)-2*loss : ℕ))
    (hgap : retainedGap n b < 1) (p : ℝ) (k : ℕ) (δ : ℝ≥0∞) :
    let origin := fixedObservationOrigin b j width above corner
    let outer := rootTileSites b (j+above) width origin 0
    let sites := cellSites corner (width*b^j)
    Coefficient.markedEnvironmentLaw (n+3) p
      {η | ¬ retainedCentreAtLevel (width := width) outer origin b j above M loss h η} ≤ δ →
    environmentLaw (n+3) p {ω | ¬ ObservesPaths ω (keptBonds outer ∅)
      (touchingObservation sites) (k+1)} ≤ δ + ENNReal.ofReal (4*levelPathBudget n b width j M α β*k) := by
  intro origin outer sites hret
  let V : CutVolume (n+3) := ⟨outer, fun _ => false⟩
  let reports := retainedCentreReports (width := width) outer origin b j above M loss h
  apply observedPathFailure_le_of_actualFairSlices outer p (touchingObservation sites) (k+1) reports
  · convert hret using 2
    ext η
    exact not_congr (mem_retainedCentreReports_iff outer origin b j above M loss h η)
  · intro u hW J hr slice hslice
    let B := actualFairOrientation u
    let table := readFairReveal outer (fun _ => ∅) u
    let flags := table.1.1
    let known := knownFromFairReveal outer table
    let A := Classical.choice hW
    let z := B.physicalProfile flags known (A,J)
    let ξ := extendMarkedProfile outer z
    let mark := fun y => (ξ y).1
    let ω := B.extendField (B.complete A.val J.val)
    have hω : matchingField ξ = ω := (extendMarkedProfile_matching outer z).trans rfl
    have hr' : rootInactiveReport outer ξ ∈ reports :=
      (inactiveOnlyFairCompletion_rootReport outer u A J).symm ▸ hr
    have hgood := (mem_retainedCentreReports_iff outer origin b j above M loss h ξ).mp hr'
    let base := rootCellGood (width := width) V origin ξ M loss h
    let T := physicalTileFrontier b (j+above) base {0} (j+above)
    have hroot : physicalTileGood b base (j+above) 0 := hgood.1
    let center : ↥(physicalTileFrontier b (j+above) base {0} above) :=
      ⟨fun _ => (b : ℤ)^above/2,hgood.2⟩
    have htests (x : Site (n+3)) (hx : x ∈ T) : base x := by
      have he := physicalTileFrontier_good (by omega) base {0}
        (fun y hy => Finset.mem_singleton.mp hy ▸ hroot) (j+above) le_rfl x hx
      simpa only [Nat.sub_self,physicalTileGood,goodAt] using he
    have hblank (y : Site (n+3)) (hy : (ξ y).1 = false) : matchingField ξ y = Matching.straight (n+3) := by
      by_cases hy' : y ∈ outer
      · have hz : (z ⟨y,hy'⟩).1 = false := by
          simpa only [ξ,extendMarkedProfile,dite_eq_left hy'] using hy
        have hf : flags ⟨y,hy'⟩ = false := hz
        have hm := (B.physicalProfile_respectsMarks flags known (A,J) ⟨y,hy'⟩).2 hf
        simpa only [ξ,matchingField,extendMarkedProfile,dite_eq_left hy'] using hm
      · simp [ξ,matchingField,extendMarkedProfile,hy']
    have hh' : 0 < h := (mul_pos hα (by exact_mod_cast (show 0 < M by omega))).trans_le hh
    have hex : ∃ X : PhysicalCellMeans V ω mark width T,
        X.origin = origin ∧ (X.maxMarks : ℝ)+1 ≤ M ∧ X.HasFaceLoss loss ∧ X.Expands h :=
      hω ▸ exists_physicalMeans_of_rootTests V origin ξ M loss h hM hh' htests hblank
    obtain ⟨X,hOrigin,hcap,hLoss,hExpand⟩ := hex
    have hf : ∀ i : ↥V.sites, flags i = mark i.val := by
      intro i
      change flags i = (extendMarkedProfile outer z i.val).1
      rw [extendMarkedProfile,dite_eq_left i.property]
      rfl
    have hknown : ∀ i v, v ∈ B.portMask i → known i v = none :=
      inactiveOnlyFairReveal_known_active_none outer u
    have hvol : V.sites = rootTileSites b (j+above) width X.origin 0 := by rw [hOrigin]
    have hsites : rootTileSites b j width X.origin center.val = sites := by
      rw [hOrigin]
      exact fixedObservation_eq (by omega) (NeZero.pos width) j above corner
    have hfinite := @PhysicalCellMeans.centreLevel_inactiveSlice_pathCount n width ‹NeZero width›
      b j above hb ha base hroot center rfl V B (fun _ => rfl) mark flags known hW A J
      X hf hknown hvol loss hLoss M h α β (by exact_mod_cast hM) hcap hα hβ hh hw hExpand p hslice k hgap
    simp only [hsites] at hfinite
    haveI : IsProbabilityMeasure (fairProfileLaw outer (∅ : Set (PhysicalBond (n+3))) p) :=
      fairProfileLaw_isProb outer p
    haveI : IsProbabilityMeasure ((fairProfileLaw outer ∅ p)[|slice]) := cond_isProbabilityMeasure hslice
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by
      have hn : 0 ≤ levelPathBudget n b width j M α β := by
        unfold levelPathBudget retainedGap
        positivity
      positivity)).mpr
    exact hfinite

/-- Both terms of the physical level-j budget tend to zero at fixed
elementary width and density. -/
theorem levelPathBudget_tendsto (n b width : ℕ) (hb : 3 ≤ b) (M α β : ℝ)
    (hgap : retainedGap n b < 1) :
    Tendsto (fun j => levelPathBudget n b width j M α β) atTop (𝓝 0) := by
  have he : 0 ≤ retainedGap n b := by unfold retainedGap; positivity
  have hb' : 0 < b := by omega
  have hsize : 3 ≤ b^(n+3) := hb.trans (by
    simpa using Nat.pow_le_pow_right hb' (show 1 ≤ n+3 by omega))
  have hcast : (1:ℝ) < (b^(n+3)-1 : ℕ) := by exact_mod_cast (show 1 < b^(n+3)-1 by omega)
  have hright : Tendsto (fun j : ℕ => 1/((b^(n+3)-1 : ℕ):ℝ)^j) atTop (𝓝 0) := by
    simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ 1/((b^(n+3)-1 : ℕ):ℝ) by positivity) (by
        rw [div_lt_iff₀ (by positivity)]
        simpa only [one_mul] using hcast)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one he hgap).add hright
  rw [add_zero] at hl
  simpa only [levelPathBudget, mul_zero] using hl.const_mul
    ((2 * max ((Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt (retainedGap n b))+1)^2) 1) *
      ((8*(100+1280*((n+3 : ℕ):ℝ)^2/α^2)/β) * (M/(width:ℝ)^(n+2))))

/-- The original law has infinitely many distinct two-sided physical
trajectories once the actual level-j nonretention probability tends
to zero uniformly as each fixed observation is exhausted. -/
theorem ae_infiniteTrajectories_of_centreNonretention {n width : ℕ} [NeZero width]
    (b : ℕ) (hb : 3 ≤ b) (corner : ℕ → Site (n+3))
    (M loss : ℕ) (h α β : ℝ) (hM : 1 ≤ M) (hα : 0 < α) (hβ : 0 < β)
    (hh : α*(M : ℝ) ≤ h) (hw : β*(width : ℝ)^(n+2) ≤ (width^(n+2)-2*loss : ℕ))
    (hgap : retainedGap n b < 1) (p : ℝ) (δ : ℕ → ℝ≥0∞)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hret : ∀ᶠ j in atTop, ∀ᶠ above in atTop,
      let origin := fixedObservationOrigin b j width above (corner j)
      let outer := rootTileSites b (j+above) width origin 0
      Coefficient.markedEnvironmentLaw (n+3) p
        {η | ¬ retainedCentreAtLevel (width := width) outer origin b j above M loss h η} ≤ δ j) :
    ∀ᵐ ω ∂environmentLaw (n+3) p, (infiniteTrajectories ω).Infinite := by
  let outer (j above : ℕ) := rootTileSites b (j+above) width
    (fixedObservationOrigin b j width above (corner j)) 0
  let obs (j : ℕ) := touchingObservation (cellSites (corner j) (width*b^j))
  apply ae_infiniteTrajectories_of_observationwise_bounds (environmentLaw (n+3) p) obs
    (fun j a => keptBonds (outer j a) ∅)
    (fun _ _ => keptBonds_finite _ _) (fun j =>
      eventually_kept_fixedObservationOuter (by omega) (NeZero.pos width) j (corner j))
  intro k ε hε
  have ht := levelPathBudget_tendsto n b width hb M α β hgap
  have herr : Tendsto (fun j => δ j + ENNReal.ofReal (4*levelPathBudget n b width j M α β*k)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun j => 4*levelPathBudget n b width j M α β*k) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (ht.const_mul 4).mul_const (k:ℝ)
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, add_zero] using
      hδ.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₁)
  obtain ⟨j,hj,hsmall⟩ := (hret.and (herr.eventually (gt_mem_nhds hε))).exists
  refine ⟨j,?_⟩
  filter_upwards [hj,eventually_ge_atTop (1:ℕ)] with above hprob habove
  have bound := centreLevel_originalPathFailure_le b j above hb (by omega) (corner j)
    M loss h α β hM hα hβ hh hw hgap p k (δ j) hprob
  have sub : {ω | ¬ ObservesPaths ω (keptBonds (outer j above) ∅) (obs j) k} ⊆
      {ω | ¬ ObservesPaths ω (keptBonds (outer j above) ∅) (obs j) (k+1)} := by
    intro ω hbad hp
    obtain ⟨s,hs,hd⟩ := hp
    exact hbad ⟨s ∘ Fin.castSucc, fun i => hs _, fun _ _ hij =>
      hd (fun he => hij (Fin.ext (congrArg (fun a : Fin (k+1) => a.val) he)))⟩
  exact (measure_mono sub).trans (bound.trans hsmall.le)

end LorentzMirror.Escape.RootLate
