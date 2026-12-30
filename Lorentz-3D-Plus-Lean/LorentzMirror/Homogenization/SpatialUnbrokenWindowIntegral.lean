import LorentzMirror.Homogenization.SpatialUnbrokenRouteIntegral
import LorentzMirror.Homogenization.PositiveAnchorWindow

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The physical cut-window event suffices to read every letter of
an eligible comparison as its unbroken named line integral. -/
theorem ae_originalRoute_grounded_scaled_integral_of_no_interruption
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d) (ε : ℝ) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      let g : AnchorGeometrySample b d := (z.1.1,z.1.2.1)
      let A := rootedInfiniteChart (B := B) L M K h rank z
      let u (x : Site d) := chartGroundedWalkMean A f (.inl (x,ref))
      let G (a : State d) := rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a) z / (ε : ℂ)
      ∀ (q x y : Site d) (R : ℕ) (w : OriginalRouteWord d),
        originalRouteEligible (B := B) L M K h g q R x y w →
        z ∉ anchorWindowInterruption B q R →
        (w.map (originalLetterScaledGradient A G (gridCellCorner B q))).sum =
          (u y - u x) / (ε : ℂ) := by
  filter_upwards [ae_originalRoute_grounded_scaled_integral (B := B) L M K h rank hr hb
    p rate hpos f hf ref ε] with z hz
  intro g A u G q x y R w hw hk
  refine hz q x y R w hw (fun a ha m hm => ?_)
  let home := gridCellCorner B q
  have hsite : a.site home m ∈ anchorWindowSites B q R :=
    mem_anchorWindowSites_of_within q _ R ((hw.2.2 a ha).2.2.2.1 m hm.le)
  cases hc : sampleCut z.1 (a.bondAt home m)
  · rfl
  · exact (hk (mem_iUnion.mpr ⟨(⟨_,hsite⟩,a.2.1),hc⟩)).elim

end LorentzMirror.Homogenization
