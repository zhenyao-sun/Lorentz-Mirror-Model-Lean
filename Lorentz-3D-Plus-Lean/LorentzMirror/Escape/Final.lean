import LorentzMirror.Escape.RootLate.SourceScaleEscape
import LorentzMirror.Escape.Retention.FullBoxWitnessBound

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Retention.ClippedProbeScale
open LorentzMirror.Moments
open MeasureTheory Filter
open scoped Classical ENNReal Topology

private theorem sourceBox_neZero (p : ℝ) : NeZero (box p) :=
  ⟨by obtain ⟨k, hk⟩ := odd_box p; omega⟩

set_option maxHeartbeats 650000 in
/-- Sum the source hierarchy's highest-bad events before passing
from the stronger source tests to the tests of the escape report. -/
private theorem sourceWitness_centreNonretention (n b : ℕ) (hb : 3 ≤ b) (c : ℝ)
    (witness : SourceFullBoxWitnessBound n b c) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ENNReal.ofReal (p^2) ≤ 1/2 ∧ ∀ j above : ℕ, 0 < above →
      let width := box p
      let corner : Site (n+3) := centeredOddCorner (width*b^j)
      let origin := fixedObservationOrigin b j width above corner
      let outer := rootTileSites b (j+above) width origin 0
      letI : NeZero width := sourceBox_neZero p
      Coefficient.markedEnvironmentLaw (n+3) p
        {η | ¬ retainedCentreAtLevel (width := width) outer origin b j above
          (leastOddLineMarkCap p) (leastOddFaceLoss n p) (c*(p*width)) η} ≤
        2*(ENNReal.ofReal (p^2))^(j+1) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num), witness,
    leastOddRetainedCaps_eventually n] with p hp hw ⟨_,_,hmargin⟩
  have hr : ENNReal.ofReal (p^2) ≤ 1/2 := by
    rw [← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)]
  refine ⟨hr,?_⟩
  intro j above ha width corner origin outer
  letI : NeZero (box p) := sourceBox_neZero p
  let V : CutVolume (n+3) := ⟨outer, fun _ => false⟩
  let center : Site (n+3) := fun _ => (b : ℤ)^above/2
  let x (t : ℕ) := (tileParent b)^[t-j] center
  let g (η : Coefficient.MarkedEnvironment (n+3)) (t : ℕ) :=
    physicalTileGood b (sourceWitnessCellGood p c V origin η) t (x t)
  let μ := Coefficient.markedEnvironmentLaw (n+3) p
  have hcenter : (tileParent b)^[above] center = 0 :=
    (centreTile_neighbor_ancestor hb ha (Port.first (by omega : 0 < n+3))).1
  have hchain (t r : ℕ) (ht : j ≤ t) :
      (tileParent b)^[r] (x t) = x (t+r) := by
    unfold x
    rw [show t+r-j = r+(t-j) by omega, Function.iterate_add_apply]
  have hbound (t : ℕ) (ht : t ∈ Finset.Icc j (j+above)) :
      μ {η | ¬g η t ∧ ∀ k ∈ Finset.Icc j (j+above), t < k → g η k} ≤
        (ENNReal.ofReal (p^2))^(2^t) := by
    obtain ⟨htj, htt⟩ := Finset.mem_Icc.mp ht
    let m := j+above-t
    have hsum : t+m = j+above := by dsimp [m]; omega
    have hroot : (tileParent b)^[m] (x t) = 0 := by
      rw [hchain t m htj, hsum]
      simpa only [x, Nat.add_sub_cancel_left] using hcenter
    have sub : {η | ¬g η t ∧ ∀ k ∈ Finset.Icc j (j+above), t < k → g η k} ⊆
        fullBoxHighestBad n b t m p c origin (x t) 0 := by
      rintro η ⟨hbad, habove⟩
      simp only [fullBoxHighestBad, Set.mem_ofPred_eq, hsum]
      refine ⟨hbad,fun r hr0 hrm => ?_⟩
      rw [hchain t r htj]
      exact habove (t+r) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
    exact (measure_mono sub).trans (hw t m origin (x t) 0 hroot)
  have hloss : leastOddFaceLoss n p < (box p)^(n+2) := by
    have hpow : 0 < (box p:ℝ)^(n+2) := pow_pos (Nat.cast_pos.mpr (NeZero.pos (box p))) _
    have hsub : 0 < ((box p)^(n+2)-2*leastOddFaceLoss n p : ℕ) :=
      Nat.cast_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 1/2) hpow).trans_le hmargin)
    omega
  refine (measure_mono ?_).trans (measure_not_retained_le_two_mul_tail μ g hr hbound)
  intro η hη hgood
  apply hη
  apply (retainedCentreAtLevel_iff_ancestors outer origin b j above
    (leastOddLineMarkCap p) (leastOddFaceLoss n p) hb ha (by omega) (c*(p*width)) η).mpr
  intro t ht
  exact goodAt_mono (L := fun _ => Site (n+3)) (fun _ => physicalChildren b)
    (fun y => sourceWitnessCellGood_implies_rootCellGood p c V origin η y hp.1.le hloss)
    t (x t) (hgood t ht)

private theorem escapeAtDimension (n : ℕ) :
    Tendsto (fun p : ℝ => closureProbability (by omega : 0 < n+3) p/p) (𝓝[>] 0)
      (𝓝 (closureConstant (n+3))) ∧
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ᵐ ω ∂environmentLaw (n+3) p, (infiniteTrajectories ω).Infinite := by
  obtain ⟨b,_,hsize,hlarge,c,hc,hw⟩ := exists_odd_sourceFullBoxWitnessBound n
  have hb : 3 ≤ b := calc
    3 ≤ 16*2 := by decide
    _ ≤ 16*(3^(n+3)+2) := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 _)
    _ ≤ b := hsize
  have half : 2 * retainedGap n b < 1 := physical_witness_eta_lt_half b n hlarge
  have hgap : retainedGap n b < 1 := by linarith
  have rates := sourceWitness_centreNonretention n b hb c hw
  constructor
  · apply leastOddClosure_of_rootNonretention n b hb c hc hgap (fun p => 2*p^2)
    · exact Eventually.of_forall fun _ => by positivity
    · have h₀ : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have ht : Tendsto (fun p : ℝ => 2*p) (𝓝[>] 0) (𝓝 0) := by simpa using h₀.const_mul 2
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with p hp
      have he : p ≠ 0 := (show 0 < p from hp).ne'
      field_simp
    · filter_upwards [rates] with p ⟨_,hp⟩
      intro a
      simpa only [centeredOddOuter, pow_zero,Nat.mul_one,Nat.zero_add,pow_one,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
        using hp 0 (a+1) (by omega)
  · apply leastOddMultiplicity_of_observationNonretention n b hb c hc hgap
    filter_upwards [rates] with p ⟨hr,hp⟩
    refine ⟨fun j => 2*(ENNReal.ofReal (p^2))^(j+1),?_,?_⟩
    · have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (hr.trans_lt (by norm_num))
      have hshift := ht.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_apply,mul_zero] using
        ENNReal.Tendsto.const_mul (a := 2) hshift (Or.inr (by norm_num))
    · exact Eventually.of_forall fun j => (eventually_ge_atTop (1:ℕ)).mono fun a ha => hp j a (by omega)

end LorentzMirror.Escape.RootLate

namespace LorentzMirror

/-- The unconditional escape result in every dimension at least three. -/
theorem escape : EscapeStatement := by
  apply Escape.RootLate.escapeStatement_of_coefficient_and_multiplicity
  · intro d hd
    obtain ⟨n,rfl⟩ : ∃ n, d = n+3 := ⟨d-3,by omega⟩
    exact (Escape.RootLate.escapeAtDimension n).1
  · intro d hd
    obtain ⟨n,rfl⟩ : ∃ n, d = n+3 := ⟨d-3,by omega⟩
    exact (Escape.RootLate.escapeAtDimension n).2

end LorentzMirror
