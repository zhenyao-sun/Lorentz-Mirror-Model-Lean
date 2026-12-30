import LorentzMirror.Affine.MarkedSignedExperiment
import LorentzMirror.Affine.PhysicalResidualMoment
import LorentzMirror.Moments.ReportJumpTransfer

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}
variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)

abbrev markedBulkCore (w : MarkedSample sites × CutSample sites) :=
  (sampleVolume sites w.2).retainedCore (profileEnvironment sites w.1) (finiteMarkField w.1)
    (corners w) (inside w)

def actualMarkedBulk (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (p : ℝ) (k : ℕ) (w : MarkedRootSample sites) (u : ℕ → Bool) : ℝ :=
  let V := sampleVolume sites w.1.2
  let ω := profileEnvironment sites w.1.1
  let S := V.signsOfCoins ω (fun j => u (embed w.1.2 j.val.val.val))
  CutVolume.bulkTrialAt V ω (markedBulkCore corners inside w.1) S axis p k w.2

private theorem markedBulkCore_support (w : MarkedSample sites × CutSample sites) (x : sites)
    (hx : x.val ∈ markedBulkCore corners inside w) : (w.1 x).1 = true := by
  classical
  simp only [markedBulkCore, Moments.CutVolume.retainedCore, Finset.mem_filter] at hx
  simpa [finiteMarkField,x.property] using hx.2.1

private theorem actualMarkedBulk_payoff_measurable
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (p : ℝ) (k : ℕ) (w : MarkedRootSample sites) (g : ℝ → ℝ) :
    Measurable (g ∘ actualMarkedBulk corners inside embed axis p k w) := by
  let V := sampleVolume sites w.1.2
  let ω := profileEnvironment sites w.1.1
  let f (c : V.PathRepresentative ω → Bool) :=
    g (CutVolume.bulkTrialAt V ω (markedBulkCore corners inside w.1) (V.signsOfCoins ω c) axis p k w.2)
  exact (measurable_of_countable f).comp (measurable_pi_iff.mpr (fun _ => measurable_pi_apply _))

private theorem actualMarkedBulk_payoff_integrable (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (p : ℝ) (k : ℕ) (w : MarkedRootSample sites) (g : ℝ → ℝ) :
    Integrable (g ∘ actualMarkedBulk corners inside embed axis p k w)
      (Measure.infinitePi (fun _ : ℕ => fairCoin)) := by
  let V := sampleVolume sites w.1.2
  let ω := profileEnvironment sites w.1.1
  let read (u : ℕ → Bool) (x : V.PathRepresentative ω) := u (embed w.1.2 x.val.val.val)
  let f (c : V.PathRepresentative ω → Bool) :=
    g (CutVolume.bulkTrialAt V ω (markedBulkCore corners inside w.1) (V.signsOfCoins ω c) axis p k w.2)
  have hf : MeasurePreserving read (Measure.infinitePi (fun _ : ℕ => fairCoin)) (V.pathCoinLaw ω) :=
    ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _),ambient_physical_coins_law V ω (embed w.1.2)⟩
  exact (hf.integrable_comp (measurable_of_countable f).aestronglyMeasurable).2 Integrable.of_finite

theorem actualMarkedBulk_signed_payoff_integrable
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (p rate : I) (K k : ℕ) (a : sites) (g : ℝ → ℝ) :
    Integrable (fun z : MarkedSignedSection sites a.val K =>
      g (actualMarkedBulk corners inside embed axis (p : ℝ) k
        (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j))))
      (markedSignedSectionLaw sites a.val K p rate) := by
  exact markedSigned_payoff_integrable p rate K a
    (fun w => g ∘ actualMarkedBulk corners inside embed axis (p : ℝ) k w)
    (fun w => actualMarkedBulk_payoff_measurable corners inside embed axis (p : ℝ) k w g)
    (fun w => actualMarkedBulk_payoff_integrable corners inside embed axis (p : ℝ) k w g)

/-- The root average on the very same signed coupling is the original
annealed bulk trial with exact denominator pV. In particular, a failed
coupling is still evaluated by the actual finite graph score. -/
theorem actualMarkedBulk_payoff_from_signedSections [Nonempty sites] (embed : ∀ c : CutSample sites,
    (sampleVolume sites c).Dart ↪ ℕ) (axis : Fin d) (p rate : I) (hp : 0 < (p : ℝ)) (K k : ℕ) (g : ℝ → ℝ) (hg : g 0 = 0) :
    let X := fun w => g ∘ actualMarkedBulk corners inside embed axis (p : ℝ) k w
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    (∑ a : sites, ∫ z : MarkedSignedSection sites a.val K,
        X (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j))
          ∂markedSignedSectionLaw sites a.val K p rate) / sites.card =
      (∫ w, ∑ x : sites, ∫ u, X (w,x) u ∂coins ∂markedFiniteLaw sites p rate) / ((p : ℝ)*sites.card) := by
  intro X coins
  have hs (w : MarkedRootSample sites) (hw : w ∉ finiteRootMarked sites) : X w = 0 := by
    funext u
    change g (actualMarkedBulk corners inside embed axis (p : ℝ) k w u) = 0
    refine (congrArg g ?_).trans hg
    exact finiteRoot_bulkTrial_support sites (markedBulkCore corners inside)
      (markedBulkCore_support corners inside)
      (fun z => (sampleVolume sites z.2).signsOfCoins (profileEnvironment sites z.1)
        (fun q => u (embed z.2 q.val.val.val))) axis (p : ℝ) k w hw
  rw [← integral_markedRoot_from_signedSections p rate hp K X
    (fun w => actualMarkedBulk_payoff_measurable corners inside embed axis (p : ℝ) k w g)
    (fun w => actualMarkedBulk_payoff_integrable corners inside embed axis (p : ℝ) k w g) hs]
  exact integral_conditioned_finiteRoot sites (p : ℝ) rate hp p.property.2 _ (fun w hw => by simp [hs w hw])

theorem actualMarkedBulk_from_signedSections [Nonempty sites] (embed : ∀ c : CutSample sites,
    (sampleVolume sites c).Dart ↪ ℕ) (axis : Fin d) (p rate : I) (hp : 0 < (p : ℝ)) (K k : ℕ) :
    let X := actualMarkedBulk corners inside embed axis (p : ℝ) k
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    (∑ a : sites, ∫ z : MarkedSignedSection sites a.val K,
        X (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j))
          ∂markedSignedSectionLaw sites a.val K p rate) / sites.card =
      (∫ w, ∑ x : sites, ∫ u, X (w,x) u ∂coins ∂markedFiniteLaw sites p rate) / ((p : ℝ)*sites.card) :=
  actualMarkedBulk_payoff_from_signedSections corners inside embed axis p rate hp K k id rfl


/-- The coordinate fourth-moment sum is unchanged by choosing a
different orientation of the very same physical retained graph. -/
theorem coordinateFourth_orientation (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (S R : V.PathSigns ω) (axis : Fin d) (p : ℝ) :
    (∑ e, (CutVolume.increment V ω core S axis p e)^4) =
      ∑ e, (CutVolume.increment V ω core R axis p e)^4 := by
  have hsame : CutVolume.SameUnsignedExposure V ω ω core := ⟨fun _ _ _ => rfl,fun _ => Iff.rfl⟩
  have hsum := hsame.sum_abs_displacement_eq (V.orientationFromSigns ω core S)
      (V.orientationFromSigns ω core R) axis (4 : ℝ)
  simp only [CutVolume.increment, mul_pow, ← Finset.mul_sum]
  congr 1
  have h₄ (x : ℝ) : |x| ^ (4 : ℝ) = x^(4 : ℕ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,
      show (4 : ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]
  simpa only [h₄] using hsum

/-- Coordinate fourth-moment charge on the original volume and cuts.
The jump sum is independent of the ambient path coins, since it only
uses absolute coordinate displacements on the same physical arrows. -/
theorem actualMarkedBulk_squared_le_reference [Nonempty sites]
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) (axis : Fin d)
    (p rate : I) (k : ℕ) :
    let X := actualMarkedBulk corners inside embed axis (p : ℝ) k
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    let ref (w : MarkedSample sites × CutSample sites) :=
      let V := sampleVolume sites w.2
      let ω := profileEnvironment sites w.1
      let c := markedBulkCore corners inside w
      let S := V.pathSignsOfHalfSigns ω (V.markedProfileReferenceSigns w.1)
      ∑ e, (CutVolume.increment V ω c S axis (p : ℝ) e)^4
    (∫ w, ∑ x : sites, ∫ u, (X (w,x) u)^2 ∂coins ∂markedFiniteLaw sites p rate) ≤
      ((d : ℝ)*(8+128*(k : ℝ)^4)) * ∫ w, ref w ∂markedFiniteLaw sites p rate := by
  intro X coins ref
  let C : ℝ := (d : ℝ)*(8+128*(k : ℝ)^4)
  haveI : IsProbabilityMeasure (markedFiniteLaw sites p rate) := by unfold markedFiniteLaw; infer_instance
  rw [← integral_const_mul]
  have hf (w : MarkedSample sites × CutSample sites) (x : sites) :
      Integrable (fun u => (X (w,x) u)^2) coins :=
    actualMarkedBulk_payoff_integrable corners inside embed axis (p : ℝ) k (w,x) (fun v => v^2)
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro w
  change (∑ x : sites, ∫ u, (X (w,x) u)^2 ∂coins) ≤ C * ref w
  rw [← integral_finsetSum _ (fun x _ => hf w x)]
  have hi := integrable_finsetSum (Finset.univ : Finset sites) (fun x _ => hf w x)
  rw [← show (∫ _u : ℕ → Bool, C * ref w ∂coins) = C * ref w by simp [measureReal_def]]
  apply integral_mono hi (integrable_const _)
  intro u
  let V := sampleVolume sites w.2
  let ω := profileEnvironment sites w.1
  let c := markedBulkCore corners inside w
  let S := V.signsOfCoins ω (fun q => u (embed w.2 q.val.val.val))
  let R := V.pathSignsOfHalfSigns ω (V.markedProfileReferenceSigns w.1)
  have hh : (∑ e, (CutVolume.increment V ω c S axis (p : ℝ) e)^4) = ref w :=
    coordinateFourth_orientation V ω c S R axis p
  rw [← hh]
  exact CutVolume.physical_bulkTrialAt_sq_le V ω c S axis (p : ℝ) k

/-- At a successful signed draw, its actual root score equals the
quadratic ideal trial at the same depth on its full independent-padded tree. -/
theorem actualMarkedBulk_signed_match (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ v ∈ cells, x ∈ CutVolume.cellSites v B)
    (a : sites) (cutoff n K : ℕ) (hc : 1 < cutoff) (hn : markedScanLength cutoff d K ≤ n)
    (z : MarkedSignedSection sites a.val K)
    (hgood : (markedSignedBase z,a) ∉ markedReplayFailure corners inside cells cutoff K)
    (axis : Fin d) (p : I) (m : ℕ) (hm : m+1 ≤ K) (k : ℕ) (hk : k ≤ m+1)
    (rank : StagePort (initialMarked a.val K) ↪ ℕ) (fallback : StageScans (initialMarked a.val K)) :
    actualMarkedBulk corners inside embed axis (p : ℝ) k
        (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j)) =
      idealDecoratedEnergy p axis K k (by omega) (markedSignedTree cutoff n rank embed z) := by
  obtain ⟨x, hx, he, _⟩ := markedExperiment_padded_scores corners inside cells hcover cutoff n K hc hn
    (markedSignedBase z,a) hgood z.2.1.1.2.2 axis p m hm k hk rank (embed z.1)
    z.2.1.2 z.2.2 fallback
  have heω : (fun y => (extendMarkedTable (markedExperimentProject (markedSignedBase z,a)).1.1 y).2) =
      profileEnvironment sites (markedExperimentProject (markedSignedBase z,a)).1.1 := by
    funext y
    by_cases hy : y ∈ sites <;> simp [extendMarkedTable, profileEnvironment,hy]
  rw [heω] at he
  exact he

end
end LorentzMirror.Affine.Raw
