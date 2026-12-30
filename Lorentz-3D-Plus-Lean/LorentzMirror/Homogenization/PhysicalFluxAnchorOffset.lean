import LorentzMirror.Homogenization.PositiveNeighborAnchorExpense

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {n b B : ℕ} [NeZero b] [NeZero B]

/-- The actual nearest-neighbor anchor bound extends to each fixed
whole-cell offset, uniformly over the original cell and cut rate.
This permits bounded head choices and fixed-block averaging. -/
theorem exists_positiveAnchorOffset_mean_le (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (v : Site (n+3)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (rate : I) (ε : ℝ), 0 < ε → (rate : ℝ) = ε^2 →
      ∀ (k : Space (n+3)) (rank : State (n+3) → ℕ), Function.Injective rank →
      ∀ (ref : Port (n+3)) (q : Site (n+3)),
      let U := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref
      (∫⁻ z, ENNReal.ofReal ‖U q z - U (q+v) z‖ ∂rootedSignedLaw b (n+3) p rate) ≤
        ENNReal.ofReal ε * C := by
  let d := n+3
  let P (v : Site d) : Prop :=
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (rate : I) (ε : ℝ), 0 < ε → (rate : ℝ) = ε^2 →
      ∀ (k : Space d) (rank : State d → ℕ), Function.Injective rank →
      ∀ (ref : Port d) (q : Site d),
      let U := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref
      (∫⁻ z, ENNReal.ofReal ‖U q z - U (q+v) z‖ ∂rootedSignedLaw b d p rate) ≤ ENNReal.ofReal ε * C
  let H : AddSubgroup (Site d) := {
    carrier := {v | P v}
    zero_mem' := by
      refine ⟨0,by simp,?_⟩
      intro rate ε hε hrate k rank hr ref q
      simp
    add_mem' := by
      intro v w hv hw
      obtain ⟨Cv,hCv,hv⟩ := hv
      obtain ⟨Cw,hCw,hw⟩ := hw
      refine ⟨Cv+Cw,ENNReal.add_lt_top.mpr ⟨hCv,hCw⟩,?_⟩
      intro rate ε hε hrate k rank hr ref q
      intro U
      let μ := rootedSignedLaw b d p rate
      let A z := ENNReal.ofReal ‖U q z - U (q+v) z‖
      let B' z := ENNReal.ofReal ‖U (q+v) z - U ((q+v)+w) z‖
      have hm (x y : Site d) : Measurable (fun z => ENNReal.ofReal ‖U x z - U y z‖) := by
        have hu (x : Site d) : Measurable (U x) :=
          measurable_spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref x
        exact ((hu x).sub (hu y)).norm.ennreal_ofReal
      calc
        _ ≤ ∫⁻ z, A z + B' z ∂μ := by
          apply lintegral_mono
          intro z
          have he := ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub
            (U q z) (U (q+v) z) (U ((q+v)+w) z))
          rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at he
          change ENNReal.ofReal ‖U q z - U (q+(v+w)) z‖ ≤
            ENNReal.ofReal ‖U q z - U (q+v) z‖ + ENNReal.ofReal ‖U (q+v) z - U ((q+v)+w) z‖
          simpa only [add_assoc] using he
        _ ≤ ENNReal.ofReal ε * (Cv+Cw) := by
          rw [lintegral_add_left (hm q (q+v)),mul_add]
          exact add_le_add (hv rate ε hε hrate k rank hr ref q) (hw rate ε hε hrate k rank hr ref (q+v))
    neg_mem' := by
      intro v hv
      obtain ⟨C,hC,hv⟩ := hv
      refine ⟨C,hC,?_⟩
      intro rate ε hε hrate k rank hr ref q
      intro U
      have he := hv rate ε hε hrate k rank hr ref (q-v)
      change (∫⁻ z, ENNReal.ofReal ‖U (q-v) z - U ((q-v)+v) z‖ ∂rootedSignedLaw b d p rate) ≤
        ENNReal.ofReal ε * C at he
      rw [sub_add_cancel] at he
      change (∫⁻ z, ENNReal.ofReal ‖U q z - U (q + -v) z‖ ∂rootedSignedLaw b d p rate) ≤
        ENNReal.ofReal ε * C
      rw [← sub_eq_add_neg]
      exact le_trans (le_of_eq (lintegral_congr fun z => congrArg ENNReal.ofReal (norm_sub_rev _ _))) he
  }
  have hgen (i : Fin d) : Port.displacement (i,true) ∈ H := by
    obtain ⟨C,hC,hh⟩ := exists_positiveNeighborAnchor_mean_le (B := B) hb L K M h p
      hcap hsize hpos r hr hw
    exact ⟨C,hC,fun rate ε hε hrate k rank hr ref q => hh rate ε hε hrate k rank hr ref q i⟩
  have hv : (∑ i, v i • Port.displacement (i,true)) = v := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,Port.displacement]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hmem : v ∈ H := hv ▸ H.sum_mem (fun i _ => H.zsmul_mem (hgen i) (v i))
  exact hmem

end LorentzMirror.Homogenization
