import LorentzMirror.Homogenization.ActualAnchorTranslation
import LorentzMirror.Homogenization.AnchoredCocycleOscillation

open Filter MeasureTheory
open scoped Classical Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

local instance : MeasurableSpace (Option (ℕ × Site d)) := ⊤
local instance : MeasurableSingletonClass (Option (ℕ × Site d)) := ⟨fun _ => trivial⟩

/-- The shared anchor as a site-valued observation. On the absent branch
use the observation cell corner to keep the map total and covariant. -/
noncomputable def zeroObservedAnchorSite (L M K slope : ℝ) (q : Site d)
    (z : RootedZeroSignedSample b d) : Site d :=
  ((zeroCutAnchor (B := B) L M K slope (fun a => (z.1.2 a).1)
    (fun a => (z.1.2 a).2) (fun i k => z.1.1 (i,k)) q).map Prod.snd).getD (gridCellCorner B q)

theorem measurable_zeroObservedAnchorSite (L M K slope : ℝ) (q : Site d) :
    Measurable (zeroObservedAnchorSite (b := b) (B := B) L M K slope q) :=
  (measurable_of_countable (fun a : Option (ℕ × Site d) =>
    (a.map Prod.snd).getD (gridCellCorner B q))).comp
    ((measurable_zeroCutAnchor (b := b) (B := B) L M K slope q).comp measurable_fst)

theorem zeroObservedAnchorSite_translate (L M K slope : ℝ) (q x : Site d)
    (z : RootedZeroSignedSample b d) :
    zeroObservedAnchorSite (B := B) L M K slope (q+x) z =
      cellOffset B q + zeroObservedAnchorSite (B := B) L M K slope x (shiftZeroObserved (B := B) q z) := by
  have hcorner : gridCellCorner B (q+x) = cellOffset B q + gridCellCorner B x := by
    ext i
    simp [gridCellCorner,cellOffset,Pi.add_apply,mul_add]
  have h := zeroCutAnchor_cellTranslate (B := B) L M K slope q x z.1
  unfold zeroObservedAnchorSite
  rw [← h,hcorner]
  simp only [shiftZeroObserved]
  generalize zeroCutAnchor (B := B) L M K slope
    (fun a => ((translateZeroGeometry (B := B) q z.1).2 a).1)
    (fun a => ((translateZeroGeometry (B := B) q z.1).2 a).2)
    (fun i k => (translateZeroGeometry (B := B) q z.1).1 (i,k)) x = a
  cases a <;> rfl

/-- A potential observed between the actual shared anchors. The
integrable degree-weighted within-cell approximation is a separate
physical route estimate. -/
noncomputable def zeroObservedAnchorIncrement (L M K slope : ℝ)
    (F : RootedZeroSignedSample b d → Site d → ℝ) (q : Site d)
    (z : RootedZeroSignedSample b d) : ℝ :=
  F z (zeroObservedAnchorSite (B := B) L M K slope q z) -
    F z (zeroObservedAnchorSite (B := B) L M K slope 0 z)

theorem zeroObservedAnchorIncrement_cocycle (L M K slope : ℝ)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (q x : Site d) (z : RootedZeroSignedSample b d) :
    zeroObservedAnchorIncrement (B := B) L M K slope F (q+x) z =
      zeroObservedAnchorIncrement (B := B) L M K slope F q z +
        zeroObservedAnchorIncrement (B := B) L M K slope F x (shiftZeroObserved (B := B) q z) := by
  have h₁ := zeroObservedAnchorSite_translate (B := B) L M K slope q x z
  have h₀ : zeroObservedAnchorSite (B := B) L M K slope q z =
      cellOffset B q + zeroObservedAnchorSite (B := B) L M K slope 0 (shiftZeroObserved (B := B) q z) := by
    simpa only [add_zero] using zeroObservedAnchorSite_translate (B := B) L M K slope q 0 z
  unfold zeroObservedAnchorIncrement
  rw [← hF q z,← h₀,← h₁]
  abel

/-- The mean anchor difference per unit physical length, with the
neighbor-minus-tail gradient convention. -/
noncomputable def zeroObservedAnchorSlope (L M K slope p : ℝ) (rank : State d → ℕ)
    (F : RootedZeroSignedSample b d → Site d → ℝ) (i : Fin d) : ℝ :=
  (∫ z, zeroObservedAnchorIncrement (B := B) L M K slope F (anchorCellUnit i) z
    ∂zeroObservedLaw b d p rank) / B

set_option maxHeartbeats 800000 in
/-- The signed ergodic input is needed only for the actual centered
anchor increments. The rest of the smoothing step uses their exact
translation identity. -/
theorem zeroObservedAnchorOscillation_tendsto_zero (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (hI : ∀ q, MemLp (zeroObservedAnchorIncrement (B := B) L M K slope F q) 1
      (zeroObservedLaw b d p rank))
    (W : ℕ → Finset (Site d)) (hW : ∀ l, (W l).Nonempty)
    (hmean : ∀ i, Tendsto (fun l => anchorVectorAverage (W l)
      (fun q => zeroObservedL1Shift (B := B) p rank hr q ((hI (anchorCellUnit i)).toLp _)))
      atTop (𝓝 0)) :
    Tendsto (anchorCocycleOscillation (fun q => (hI q).toLp _)) atTop (𝓝 0) := by
  refine anchorCocycleOscillation_tendsto_zero (zeroObservedL1Shift (B := B) p rank hr)
    (fun q => (hI q).toLp _) ?_ W hW hmean
  intro q x
  apply Lp.ext
  let T : RootedZeroSignedSample b d → RootedZeroSignedSample b d := shiftZeroObserved (B := B) q
  have hT := shiftZeroObserved_preserves (B := B) (b := b) p q rank hr
  have hshift := Lp.coeFn_compMeasurePreserving ((hI x).toLp _) hT
  have hxc := hT.quasiMeasurePreserving.ae_eq_comp (hI x).coeFn_toLp
  filter_upwards [(hI (q+x)).coeFn_toLp,(hI q).coeFn_toLp,hshift,hxc,
    Lp.coeFn_add ((hI q).toLp _) (zeroObservedL1Shift (B := B) p rank hr q ((hI x).toLp _))]
    with z hz hq hs hx ha
  simp only [Pi.add_apply] at ha
  rw [hz,ha,hq]
  change _ = _ + Lp.compMeasurePreserving T hT ((hI x).toLp _) z
  rw [hs,hx]
  exact zeroObservedAnchorIncrement_cocycle (B := B) L M K slope F hF q x z

/-- The abstract cocycle oscillation is exactly the expected absolute
oscillation of the physical anchor potential around its spatial mean. -/
theorem zeroObservedAnchorOscillation_eq_integral (L M K slope p : ℝ)
    (rank : State d → ℕ) (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hI : ∀ q, MemLp (zeroObservedAnchorIncrement (B := B) L M K slope F q) 1
      (zeroObservedLaw b d p rank)) (R : ℕ) :
    let A := zeroObservedAnchorIncrement (B := B) L M K slope F
    let D := (Finset.univ : Finset (AmbientCell d (2*R+1)))
    let center z := anchorVectorAverage D (fun q => A (anchorCubeCell R q) z)
    anchorCocycleOscillation (fun q => (hI q).toLp _) R =
      (∑ q ∈ D, ∫ z, |A (anchorCubeCell R q) z-center z| ∂zeroObservedLaw b d p rank) /
        ((D.card : ℝ)*R) := by
  let A := zeroObservedAnchorIncrement (B := B) L M K slope F
  let D := (Finset.univ : Finset (AmbientCell d (2*R+1)))
  let μ := zeroObservedLaw b d p rank
  let G q : Lp ℝ 1 μ := (hI (anchorCubeCell R q)).toLp _
  let center z := anchorVectorAverage D (fun q => A (anchorCubeCell R q) z)
  let C := anchorVectorAverage D G
  have hC : (C : RootedZeroSignedSample b d → ℝ) =ᵐ[μ] center := by
    have hs : ((∑ q ∈ D, G q : Lp ℝ 1 μ) : RootedZeroSignedSample b d → ℝ) =ᵐ[μ]
        fun z => ∑ q ∈ D, A (anchorCubeCell R q) z :=
      (Lp.coeFn_finsetSum D G).trans (by
        have he : (∑ q ∈ D, (G q : RootedZeroSignedSample b d → ℝ)) =ᵐ[μ]
            ∑ q ∈ D, A (anchorCubeCell R q) :=
          eventuallyEq_sum fun q _ => (hI (anchorCubeCell R q)).coeFn_toLp
        exact he.mono fun z hz => by simpa only [Finset.sum_apply] using hz)
    exact (Lp.coeFn_smul _ _).trans (hs.mono fun z hz => by simp only [center,anchorVectorAverage,
      Pi.smul_apply,hz])
  have hnorm q : ‖G q - C‖ = ∫ z, |A (anchorCubeCell R q) z-center z| ∂μ := by
    rw [Lp.norm_def,eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (G q) C,(hI (anchorCubeCell R q)).coeFn_toLp,hC] with z hd hg hc
    change (G q : RootedZeroSignedSample b d → ℝ) z = A (anchorCubeCell R q) z at hg
    simp only [hd,Pi.sub_apply,hg,hc,Real.norm_eq_abs]
  change (∑ q ∈ D, ‖G q - C‖) / ((D.card : ℝ)*R) = _
  simp_rw [hnorm]
  rfl

end LorentzMirror.Homogenization
