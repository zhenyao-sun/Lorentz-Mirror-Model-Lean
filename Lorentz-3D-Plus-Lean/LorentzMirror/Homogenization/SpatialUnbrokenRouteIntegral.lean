import LorentzMirror.Homogenization.PositiveAnchorRouteReplay
import LorentzMirror.Homogenization.SpatialSignedAnchorRoute

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Use the actual forward arrival of an unbroken letter, and negate
the reverse traversal. Every term is a named gradient on the original
positive-cut graph. -/
noncomputable def originalLetterScaledGradient
    (A : PortWalkChart d) (G : State d → ℂ) (home : Site d) (a : OriginalRouteLetter d) : ℂ :=
  let s := a.firstPort home
  let t := a.lastPort home
  let v := if s.2 ∈ A.outgoing s.1 ∧ A.jumpEnd s = .inl t then G s else -G t
  if a.2.2.2 then v else -v

set_option maxHeartbeats 400000 in
/-- The exact normalized route identity after taking the infinite
positive-cut law, on the actual event that the named comparison word
is unbroken. No averaging or absolute-value reduction enters this
finite-window identity. -/
theorem ae_originalRoute_grounded_scaled_integral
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
        (∀ a ∈ w, ∀ j < a.2.2.1, sampleCut z.1 (a.bondAt (gridCellCorner B q) j) = false) →
        (w.map (originalLetterScaledGradient A G (gridCellCorner B q))).sum =
          (u y - u x) / (ε : ℂ) := by
  filter_upwards [ae_originalRouteLetter_infinite_orientation (B := B) L M K h p rate hpos hb rank hr,
    ae_zeroCutCore_infinite_live (B := B) L M K h rank hr hb p rate hpos ref] with z ho hLive
  intro g A u G q x y R w hw hcut
  let home := gridCellCorner B q
  change ∀ x ∈ zeroCutMarkedGridCore (B := B) L M K h
    (fun y => (g.2 y).1) (fun y => (g.2 y).2) (anchorGeometryDigits g),
    (A.outgoing x).Nonempty at hLive
  have hread : reportedWalkChart (rootedGraphReport (B := B) L M K h rank z) = A :=
    reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref
  have hstep (s t : State d) (hs : (A.outgoing s.1).Nonempty)
      (ht : (A.outgoing t.1).Nonempty) (he : s.2 ∈ A.outgoing s.1)
      (hj : A.jumpEnd s = .inl t) : G s = (u t.1 - u s.1) / (ε : ℂ) := by
    dsimp only [G,rootedGroundedWalkGradient]
    rw [hread,ite_eq_left he,hj]
    change (chartWalkMean A (.inl t) f - chartWalkMean A (.inl s) f) / (ε : ℂ) =
      (chartWalkMean A (.inl (t.1,ref)) f - chartWalkMean A (.inl (s.1,ref)) f) / (ε : ℂ)
    rw [chartWalkMean_congr_incoming A t.1 t.2 ref f zero_le_one hf ht,
      chartWalkMean_congr_incoming A s.1 s.2 ref f zero_le_one hf hs]
  apply originalRoute_sum_scaledIncrements_eq u (originalLetterScaledGradient A G home) ε home x y w hw.1
  intro a ha
  let s := a.firstPort home
  let t := a.lastPort home
  have hv := hw.2.2 a ha
  have hfirst : (A.outgoing s.1).Nonempty := by
    cases hh : a.2.2.2
    · exact hLive _ (by simpa [s,home,OriginalRouteLetter.entry,OriginalRouteLetter.exit,hh,
        OriginalRouteLetter.firstPort] using hv.2.2.1)
    · exact hLive _ (by simpa [s,home,OriginalRouteLetter.entry,OriginalRouteLetter.firstPort,hh] using hv.2.1)
  have hlast : (A.outgoing t.1).Nonempty := by
    cases hh : a.2.2.2
    · exact hLive _ (by simpa [t,home,OriginalRouteLetter.entry,OriginalRouteLetter.lastPort,hh] using hv.2.1)
    · exact hLive _ (by simpa [t,home,OriginalRouteLetter.exit,OriginalRouteLetter.lastPort,hh] using hv.2.2.1)
  have hc : (if s.2 ∈ A.outgoing s.1 ∧ A.jumpEnd s = .inl t then G s else -G t) =
      (u t.1 - u s.1) / (ε : ℂ) := by
    split
    · rename_i hs
      exact hstep s t hfirst hlast hs.1 hs.2
    · rename_i hs
      obtain ⟨ht,he⟩ := (ho q R a hv (hcut a ha)).resolve_left hs
      rw [hstep t s hlast hfirst ht he,← neg_div,neg_sub]
  change (if a.2.2.2 then (if s.2 ∈ A.outgoing s.1 ∧ A.jumpEnd s = .inl t then G s else -G t)
    else -(if s.2 ∈ A.outgoing s.1 ∧ A.jumpEnd s = .inl t then G s else -G t)) = _
  rw [hc]
  cases hh : a.2.2.2 <;> simp [s,t,OriginalRouteLetter.firstPort,OriginalRouteLetter.lastPort,
    OriginalRouteLetter.entry,OriginalRouteLetter.exit,hh,← neg_div,neg_sub]


end LorentzMirror.Homogenization
