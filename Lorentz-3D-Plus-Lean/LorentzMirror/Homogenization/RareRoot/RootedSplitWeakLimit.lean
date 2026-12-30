import LorentzMirror.Homogenization.RareRoot.RootedSplitDyadic
import LorentzMirror.Homogenization.RareRoot.RootedFrozenTransport
import LorentzMirror.Homogenization.RareRoot.RootedAnchorMeanDecay

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero B] [NeZero b]

/-- The actual signed split incidence and original geometry in one
record, on exactly the decoration used for the harmonic limit. -/
def RootedPhysicalIncidence (B : ℕ) [NeZero B] (L M K h : ℝ)
    (root : State (n+3)) (v : RootedDecorationSpace b (n+3)) : Prop :=
  ∃ z : AnchorGeometrySample b (n+3),
    rootedFrozenProjection v = originalFrozenRecord (B := B) L M K h z ∧
    ∃ P : PlantedChartInput (fun x => (z.2 x).2)
      (zeroCutMarkedGridCore (B := B) L M K h (fun x => (z.2 x).1) (fun x => (z.2 x).2)
        (anchorGeometryDigits z)) root,
      PlantedDecorationIncidence P v

/-- Almost sure vanishing on the physical limiting split graph. The
incidence is a separate cylinder transfer on this exact same law. -/
theorem rootedSplitWeakLimit_zero
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ) (root : State (n+3))
    (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (q : Site (n+3)) top, FullBoxWitnessBound q B b top p L K M h r)
    (hspan : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : State (n+3)) (i : Fin (n+3)) (R : ℕ), 0 < R →
      ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
        {z | (R : ℝ)+1 ≤ |zeroGeometryDisplacement (B := B) L M K h a i z|} ≤ ENNReal.ofReal (C/(R:ℝ)^m))
    (law : ProbabilityMeasure (RootedDecorationSpace b (n+3))) (ref : Port (n+3))
    (hfrozen : law.toMeasure.map rootedFrozenProjection =
      (originalRoutePalm (b := b) p root).map (originalFrozenRecord (B := B) L M K h))
    (hphysical : ∀ᵐ v ∂law.toMeasure, RootedPhysicalIncidence B L M K h root v)
    (hvertex : ∀ᵐ v ∂law.toMeasure,
      (∀ (x : Site (n+3)) (p q : Port (n+3)), v.2.2 (.inl (x,p)) = v.2.2 (.inl (x,q))) ∧
      ∀ (s : Bool) (a : State (n+3)),
        v.2.1 (rootedArrivalFlag (.inr (plantedTerminalName root s)) (.inl a)) = 1 →
          v.2.2 (.inr (plantedTerminalName root s)) = v.2.2 (.inl a))
    (hstars : ∀ᵐ v ∂law.toMeasure,
      ∀ (a : State (n+3)) (S : Finset (Port (n+3))) (head : Port (n+3) → State (n+3)),
        decoratedCoreStar a S head v →
          (∑ q ∈ S, ((v.2.2 (.inl a) : ℂ) - (v.2.2 (.inl (head q)) : ℂ))) = 0)
    (htop : ∀ᵐ v ∂law.toMeasure, (∑' a : State (n+3) × State (n+3),
      (decoratedCoreEdgeCost a v : ℝ≥0∞)) < ⊤)
    (hmeans : Tendsto (fun R : ℕ => ∫⁻ v, decoratedAnchorMeanNorm (0 : Site (n+3)) R ref v
      ∂law.toMeasure) atTop (𝓝 0)) :
    ∀ᵐ v ∂law.toMeasure, ∀ s : Bool, (v.2.2 (.inr (plantedTerminalName root s)) : ℂ) = 0 := by
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt ((b:ℝ)^(2*(n+3))) (by norm_num : (1:ℝ) < 2)
  let Q := q+1
  have hQ : 0 < Q := Nat.succ_pos _
  have hQpow : (b:ℝ)^(2*(n+3)) < (2:ℝ)^Q :=
    hq.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  obtain ⟨C,hC,hCt⟩ := hspan ((3*Q+9)*(n+3)+1)
  have hgeo := originalRoutePalm_ae_splitDyadicGeometry hb L K M h p root hcap hsize hpos r hr w Q C hC hCt
  have hread := ae_of_rootedFrozenProjection_marginal L M K h _ _ hfrozen hgeo
  have hAnchor := rootedDecorated_ae_uniqueAnchors hb L K M h p hcap hsize hpos r hr w root law hfrozen
  have hR : Tendsto (fun j : ℕ => 2*2^(3*(Q*j+3))) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    have hj : j ≤ Q*j := Nat.le_mul_of_pos_left j hQ
    have hx : 3*(Q*j+3) < 2^(3*(Q*j+3)) := Nat.lt_two_pow_self
    exact hj.trans ((by omega : Q*j ≤ 3*(Q*j+3)).trans (hx.le.trans (Nat.le_mul_of_pos_left _ (by decide))))
  have hL1 : Tendsto (fun j : ℕ =>
      eLpNorm (fun v => exclusionCubeMean (decodedAnchorValue ref v) 0 (2*2^(3*(Q*j+3)))) 1 law.toMeasure)
      atTop (𝓝 0) := by
    convert hmeans.comp hR using 1
    funext j
    exact decodedAnchorMean_eLpNorm_eq law hAnchor 0 _ ref
  have hmeasure : TendstoInMeasure law.toMeasure
      (fun j v => exclusionCubeMean (decodedAnchorValue ref v) 0 (2*2^(3*(Q*j+3))))
        atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    simpa only [show (fun _ : RootedDecorationSpace b (n+3) => (0:ℂ)) = 0 from rfl,sub_zero] using hL1
  obtain ⟨t,ht,htmean⟩ := hmeasure.exists_seq_tendsto_ae
  filter_upwards [hread,hphysical,hvertex,hstars,htop,htmean] with v hv hP hV hS hE hM side
  obtain ⟨z,hf,hP⟩ := hP
  have hz := hv z hf
  rw [← zeroSampleCore_eq_of_exhaustion (B := B) L M K h z hz.exhaust] at hP
  obtain ⟨P,hi⟩ := hP
  have hzero := P.zero_of_splitDyadicGeometry hb L M K h hcap hsize hpos Q hQ hQpow z
    hz root v ref hf hi hV.1 hV.2 hS hE.ne t ht.tendsto_atTop hM
  exact congrFun hzero (.inr side)

end LorentzMirror.Homogenization
