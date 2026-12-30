import LorentzMirror.Affine.OriginalLawAveraging
import LorentzMirror.Affine.UnsignedPosteriorFibre
import LorentzMirror.Moments.ReportGroundedTransfer

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine
open Moments Retention Homogenization

noncomputable section

variable {d : ℕ} {sites : Finset (Site d)} {p : ℝ}
  {selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d)}

abbrev UnsignedGrid (V : CutVolume d) := BoxFlags V × BoxBits V × BoxKnown V

/-- Forget just the outgoing signs of the actual observed grid. The cut
table remains part of the joint report and the invalid tag is preserved. -/
def forgetGridSigns (V : CutVolume d) (r : Option (FiniteObservedGrid V)) :
    Option (UnsignedGrid V) :=
  r.map fun b => (b.1,b.2.1,b.2.2.2)

def observedUnsignedGrid (V : CutVolume d) (core : BoxFlags V → BoxBits V → Finset (Site d))
    (u : FairProfile V.sites V.cuts) : Option (UnsignedGrid V) :=
  forgetGridSigns V (finiteObservedGrid V core u)

theorem observedUnsignedGrid_eq_of_same_matching (V : CutVolume d)
    (core : BoxFlags V → BoxBits V → Finset (Site d)) (w : MarkedProfile V.sites d)
    (s t : HalfSigns (profileEnvironment V.sites w) V.sites V.cuts) :
    observedUnsignedGrid V core ⟨w,s⟩ = observedUnsignedGrid V core ⟨w,t⟩ := by
  have hbits : observedActiveBits V ⟨w,s⟩ = observedActiveBits V ⟨w,t⟩ := by
    funext x a
    rfl
  by_cases hw : ∀ x : V.sites, (w x).1 = false → (w x).2 = Matching.straight d
  · simp only [observedUnsignedGrid, finiteObservedGrid,
      if_pos (show validMarkedProfile V ⟨w,s⟩ from hw),
      if_pos (show validMarkedProfile V ⟨w,t⟩ from hw), forgetGridSigns, Option.map_some]
    rw [hbits]
  · simp only [observedUnsignedGrid, finiteObservedGrid,
      if_neg (show ¬ validMarkedProfile V ⟨w,s⟩ from hw),
      if_neg (show ¬ validMarkedProfile V ⟨w,t⟩ from hw)]

def markedUnsignedGrid (V : CutVolume d) (core : BoxFlags V → BoxBits V → Finset (Site d))
    (w : MarkedProfile V.sites d) : Option (UnsignedGrid V) :=
  observedUnsignedGrid V core ⟨w,V.markedProfileReferenceSigns w⟩

/-- The unsigned report law is the pushforward of the original marked
profile. Auxiliary signs have disappeared from its law. -/
theorem observedUnsignedGrid_law (V : CutVolume d)
    (core : BoxFlags V → BoxBits V → Finset (Site d)) (p : ℝ) :
    letI : MeasurableSpace (Option (UnsignedGrid V)) := ⊤
    (fairProfileLaw V.sites V.cuts p).map (observedUnsignedGrid V core) =
      (markedBoxLaw V.sites p).map (markedUnsignedGrid V core) := by
  letI : MeasurableSpace (Option (UnsignedGrid V)) := ⊤
  have he : observedUnsignedGrid V core = markedUnsignedGrid V core ∘ Sigma.fst := by
    funext u
    exact observedUnsignedGrid_eq_of_same_matching V core u.1 u.2 _
  rw [he, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    fairProfileLaw_map_fst]
  rfl

private theorem activeBits_eq_profileBox (V : CutVolume d) (u : FairProfile V.sites V.cuts) :
    observedActiveBits V u = fun i e => decide ((Raw.profileBox V u).active (i.val,e)) := by
  unfold Raw.profileBox CutVolume.exposureBoxOrientation
  dsimp only
  rw [V.physicalHalfSigns_pathSignsOfHalfSigns]
  rfl

theorem activeBits_eq_iff (V : CutVolume d) (u v : FairProfile V.sites V.cuts) :
    observedActiveBits V u = observedActiveBits V v ↔
      (Raw.profileBox V u).active = (Raw.profileBox V v).active := by
  rw [activeBits_eq_profileBox V u,activeBits_eq_profileBox V v]
  constructor
  · intro h
    funext q
    apply propext
    by_cases hi : q.1 ∈ V.sites
    · exact decide_eq_decide.mp (congrFun (congrFun h ⟨q.1,hi⟩) q.2)
    · exact ⟨fun h => (hi h.1).elim,fun h => (hi h.1).elim⟩
  · intro h
    rw [h]

/-- At a valid report the coarse fibre is exactly the unsigned fibre
used for the physical sign and grounded-dual estimates. The core is
recomputed from the same marks and activity on both sides. -/
theorem observedUnsignedGrid_fibre (V : CutVolume d)
    (core : BoxFlags V → BoxBits V → Finset (Site d))
    (u : FairProfile V.sites V.cuts) (hu : validMarkedProfile V u) :
    let K := core (fun x => (u.1 x).1) (observedActiveBits V u)
    observedUnsignedGrid V core ⁻¹' {observedUnsignedGrid V core u} =
      (Raw.unsignedFibre V K u : Set (FairProfile V.sites V.cuts)) := by
  intro K
  ext v
  change observedUnsignedGrid V core v = observedUnsignedGrid V core u ↔ v ∈ Raw.unsignedFibre V K u
  simp only [Raw.unsignedFibre, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : validMarkedProfile V v
  · simp only [observedUnsignedGrid,finiteObservedGrid,if_pos hu,if_pos hv,
      forgetGridSigns,Option.map_some,Option.some.injEq]
    constructor
    · intro h
      have hf := congrArg (fun r : UnsignedGrid V => r.1) h
      have ha := congrArg (fun r : UnsignedGrid V => r.2.1) h
      have hk := congrArg (fun r : UnsignedGrid V => r.2.2) h
      change (fun x => (v.1 x).1) = (fun x => (u.1 x).1) at hf
      change observedActiveBits V v = observedActiveBits V u at ha
      change V.exposureKnown (profileEnvironment V.sites v.1)
        (core (fun x => (v.1 x).1) (observedActiveBits V v)) =
          V.exposureKnown (profileEnvironment V.sites u.1) K at hk
      rw [hf,ha] at hk
      exact ⟨hv,Prod.ext hf (Prod.ext hk ((activeBits_eq_iff V v u).mp ha))⟩
    · rintro ⟨_,h⟩
      have hf := congrArg Prod.fst h
      have hk := congrArg (fun r => r.2.1) h
      have ha := (activeBits_eq_iff V v u).mpr (congrArg (fun r => r.2.2) h)
      have hflags : (fun x => (v.1 x).1) = fun x => (u.1 x).1 := hf
      refine Prod.ext hflags (Prod.ext ha ?_)
      rw [hflags,ha]
      exact hk
  · simp only [observedUnsignedGrid,finiteObservedGrid,if_pos hu,if_neg hv,
      forgetGridSigns,Option.map_some,Option.map_none,reduceCtorEq,false_iff]
    exact fun h => hv h.1

abbrev UnsignedCutReport (sites : Finset (Site d)) :=
  Σ c : CutSample sites, Option (UnsignedGrid (sampleVolume sites c))

namespace PositiveMomentReport

def unsignedKey (z : Moments.PositiveMomentReport sites p selectCore) : UnsignedCutReport sites :=
  ⟨z.cut,forgetGridSigns z.volume z.report⟩

theorem unsignedKey_eq_sample (z : Moments.PositiveMomentReport sites p selectCore) :
    unsignedKey z = ⟨z.cut,observedUnsignedGrid z.volume (selectCore z.cut) z.sample⟩ := by
  unfold unsignedKey observedUnsignedGrid
  rw [momentReportRepresentative_report]

/-- Weight each positive signed child by the original joint probability and
then add the children of each actual unsigned cut report. -/
def unsignedWeightedSum (rate : I) (f : Moments.PositiveMomentReport sites p selectCore → ℝ) : ℝ :=
  ∑ k : UnsignedCutReport sites,
    ∑ z : Moments.PositiveMomentReport sites p selectCore with unsignedKey z = k, z.mass rate * f z

theorem unsignedWeightedSum_eq (rate : I) (f : Moments.PositiveMomentReport sites p selectCore → ℝ) :
    unsignedWeightedSum rate f = ∑ z, z.mass rate * f z :=
  Finset.sum_fiberwise Finset.univ unsignedKey (fun z => z.mass rate * f z)

theorem terminalAffineEnergy_eq_unsignedReportSum (axis : Fin d) (rate : I) :
    terminalAffineEnergy axis sites p rate =
      unsignedWeightedSum rate (fun z : Moments.PositiveMomentReport sites p selectCore =>
        conditionalEndpointEnergy z axis) / (p * sites.card) := by
  rw [unsignedWeightedSum_eq, terminalAffineEnergy_eq_endpointReportSum]

/-- Any observable of the unsigned cut report has the same annealed
value under the original independent marked-and-cut field. In particular
this identifies the actual mass of every unsigned atom, including zero. -/
theorem unsigned_report_payoff_eq_marked (rate : I) (f : UnsignedCutReport sites → ℝ) :
    (∑ z : Moments.PositiveMomentReport sites p selectCore, z.mass rate * f (unsignedKey z)) =
      ∫ w : MarkedSample sites × CutSample sites,
        f ⟨w.2,markedUnsignedGrid (sampleVolume sites w.2) (selectCore w.2) w.1⟩
        ∂markedFiniteLaw sites p rate := by
  let g (c : CutSample sites) (u : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts) :=
    f ⟨c,observedUnsignedGrid (sampleVolume sites c) (selectCore c) u⟩
  have hconst (c : CutSample sites) (a b : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts)
      (_ : validMarkedProfile (sampleVolume sites c) a) (_ : validMarkedProfile (sampleVolume sites c) b)
      (h : finiteObservedGrid (sampleVolume sites c) (selectCore c) a =
        finiteObservedGrid (sampleVolume sites c) (selectCore c) b) : g c a = g c b := by
    unfold g observedUnsignedGrid
    rw [h]
  simp_rw [unsignedKey_eq_sample]
  change (∑ z : Moments.PositiveMomentReport sites p selectCore, z.mass rate * g z.cut z.sample) = _
  rw [Moments.PositiveMomentReport.annealed_observable_eq_fairProfile sites p rate selectCore g hconst]
  let Q (w : MarkedSample sites × CutSample sites) :=
    f ⟨w.2,markedUnsignedGrid (sampleVolume sites w.2) (selectCore w.2) w.1⟩
  have hi : Integrable Q (markedFiniteLaw sites p rate) := by
    unfold markedFiniteLaw
    exact (SimpleFunc.ofFinite Q).integrable_of_isFiniteMeasure
  change _ = (∫ w, Q w ∂markedFiniteLaw sites p rate)
  rw [markedFiniteLaw,integral_prod_symm Q hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  let V := sampleVolume sites c
  let obs (w : MarkedSample sites) := Q (w,c)
  let proj (u : FairProfile V.sites V.cuts) : MarkedSample sites := u.1
  have hm : (momentReportLaw sites p c).map proj = markedBoxLaw sites p :=
    fairProfileLaw_map_fst sites V.cuts p
  calc
    _ = ∫ u, obs (proj u) ∂momentReportLaw sites p c := by
      apply integral_congr_ae
      filter_upwards with u
      exact congrArg (fun r => f ⟨c,r⟩)
        (observedUnsignedGrid_eq_of_same_matching V (selectCore c) u.1 u.2 _)
    _ = ∫ w, obs w ∂(momentReportLaw sites p c).map proj :=
      (integral_map (measurable_of_countable proj).aemeasurable
        (measurable_of_countable obs).aestronglyMeasurable).symm
    _ = _ := congrArg (fun μ => ∫ w, obs w ∂μ) hm

/-- The entire comparison survives first summing the signed refinements
inside each original unsigned report. -/
theorem annealed_unsigned_trial_comparison (axis : Fin d) (rate : I) (depth : ℕ) (hp : 0 < p)
    (hmarked : ∀ c f a (x : (sampleVolume sites c).sites), x.val ∈ selectCore c f a → f x = true) :
    let T (z : Moments.PositiveMomentReport sites p selectCore) :=
      affineEnergy z.graph (affineIncrement z axis) (trial z.graph (affineIncrement z axis) depth)
    let D (z : Moments.PositiveMomentReport sites p selectCore) :=
      dualEnergy z.graph z.ground (remaining z.graph (affineIncrement z axis) depth)
    |√(terminalAffineEnergy axis sites p rate) -
      √(unsignedWeightedSum rate T / (p * sites.card))| ≤
        2 * √(unsignedWeightedSum rate D / (p * sites.card)) := by
  intro T D
  rw [unsignedWeightedSum_eq, unsignedWeightedSum_eq]
  exact annealed_trial_comparison axis rate depth hp hmarked

/-- The retained complete-line selector meets the marked-core premise
deterministically for every cut configuration and observed table. -/
theorem retainedCell_annealed_trial_comparison {B : ℕ} (axis : Fin d) (rate : I)
    (depth : ℕ) (hp : 0 < p)
    (corners : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
      BoxBits (sampleVolume sites c) → Finset (Site d))
    (hcell : ∀ c f a x, x ∈ corners c f a → CutVolume.cellSites x B ⊆ (sampleVolume sites c).sites) :
    let keep := fun c => (sampleVolume sites c).retainedCellRule (corners c) (hcell c)
    |√(terminalAffineEnergy axis sites p rate) -
      √(annealedTrial (p := p) (selectCore := keep) axis rate depth)| ≤
        2 * √(annealedDual (p := p) (selectCore := keep) axis rate depth) := by
  intro keep
  exact annealed_trial_comparison axis rate depth hp fun c =>
    (sampleVolume sites c).retainedCellRule_isMarked (corners c) (hcell c)

end PositiveMomentReport
end
end LorentzMirror.Affine
