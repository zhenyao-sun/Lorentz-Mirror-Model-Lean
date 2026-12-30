import LorentzMirror.Homogenization.SpatialPrefixExhaustion
import LorentzMirror.Homogenization.SpatialHarmonicSlots
import LorentzMirror.Homogenization.RootedSourceSelection

open MeasureTheory Filter
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ) (rank : State d → ℕ)

/-- Grounded finite-prefix means retain the physical terminal labels, both
of which carry zero in the Dirichlet energy. -/
noncomputable def chartGroundedCesaroMean (A : PortWalkChart d) (f : State d → ℂ)
    (N : ℕ) : PhysicalDart d → ℂ
  | .inl a => chartCesaroMean A f N (.inl a)
  | .inr _ => 0

theorem chartGroundedCesaroMean_tendsto (A : PortWalkChart d) (f : State d → ℂ)
    (a : PhysicalDart d) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    Tendsto (fun N => chartGroundedCesaroMean A f N a) atTop (𝓝 (chartGroundedWalkMean A f a)) := by
  cases a with
  | inl a => exact chartCesaroMean_tendsto A f (.inl a) hR hf
  | inr _ => exact tendsto_const_nhds

/-- The actual outgoing core-port slot of a finite-time energy gradient. -/
noncomputable def chartGroundedCesaroCoreGradient (A : PortWalkChart d) (f : State d → ℂ)
    (N : ℕ) (a : State d) : ℂ :=
  if a.2 ∈ A.outgoing a.1 then
    chartGroundedCesaroMean A f N (A.jumpEnd a) - chartGroundedCesaroMean A f N (.inl a)
  else 0

theorem chartGroundedCesaroCoreGradient_tendsto (f : State d → ℂ) (a : State d)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) (z : RootedSignedSample b d) :
    Tendsto (fun N => chartGroundedCesaroCoreGradient
      (rootedInfiniteChart (B := B) L M K slope rank z) f N a) atTop
      (𝓝 (rootedGroundedWalkGradient (B := B) L M K slope rank f (.inl a) z)) := by
  unfold rootedGroundedWalkGradient
  dsimp only
  rw [reportedWalkChart_eq_rootedInfiniteChart (B := B) L M K slope rank z a.2]
  let A := rootedInfiniteChart (B := B) L M K slope rank z
  change Tendsto (fun N => chartGroundedCesaroCoreGradient A f N a) atTop
    (𝓝 (if a.2 ∈ A.outgoing a.1 then
      chartGroundedWalkMean A f (A.jumpEnd a) - chartGroundedWalkMean A f (.inl a) else 0))
  by_cases h : a.2 ∈ A.outgoing a.1
  · simp only [chartGroundedCesaroCoreGradient,h,ite_true]
    exact (chartGroundedCesaroMean_tendsto A f (A.jumpEnd a) hR hf).sub
      (chartGroundedCesaroMean_tendsto A f (.inl a) hR hf)
  · simp only [chartGroundedCesaroCoreGradient,h,ite_false]
    exact tendsto_const_nhds

/-- Actual named core gradients exhaust at fixed finite time. Both the
outgoing gate and the opposite physical label stabilize before the limit. -/
theorem rootedSpatialCesaroCoreGradient_tendsto_exhaustion_slice (hr : Function.Injective rank)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    ∀ᵐ cut ∂latticeCutLaw d rate,
      let z : RootedSignedSample b d := ((digits,η,cut),bits)
      ∀ (a : State d) (N : ℕ),
        Tendsto (fun n => chartGroundedCesaroCoreGradient
          (rootedSpatialFiniteChart (B := B) L M K slope rank hr n z) f N a) atTop
          (𝓝 (chartGroundedCesaroCoreGradient (rootedInfiniteChart (B := B) L M K slope rank z) f N a)) := by
  let D := fun j k => digits (j,k)
  let boxes := digitRootBox B D
  let ω := fun x => (η x).2
  let mark := fun x => (η x).1
  let Kₙ cut n := finiteMarkedGridCore (B := B) L M K slope mark ω D cut n
  let Kinf cut := infiniteMarkedGridCore (B := B) L M K slope mark ω D cut
  have hCore := markedGridCore_eventually_ae (B := B) L M K slope
    mark ω D (NeZero.pos b) rate hpos hex
  filter_upwards [physicalPortWalkChart_eventually_ae ω rate hpos rank hr bits boxes Kₙ Kinf hex hCore,
    rootedSpatialCesaro_tendsto_exhaustion_slice (B := B) L M K slope rank hr
      digits η bits rate hpos hex f hR hf] with cut hchart htime
  let z : RootedSignedSample b d := ((digits,η,cut),bits)
  let A := rootedInfiniteChart (B := B) L M K slope rank z
  let Aₙ n := rootedSpatialFiniteChart (B := B) L M K slope rank hr n z
  have hA : A = infinitePhysicalPortWalkChart ω cut (Kinf cut) (sharedInfiniteForward ω cut rank bits) :=
    rootedInfiniteChart_eq_shared (B := B) L M K slope rank z hr hex
  have hout (x : Site d) : ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x := by
    rw [hA]
    exact hchart.1 x
  have hend (a : State d) (ha : a.2 ∈ A.outgoing a.1) :
      ∀ᶠ n in atTop, (Aₙ n).jumpEnd a = A.jumpEnd a := by
    rw [hA] at ha ⊢
    exact hchart.2 a.1 a.2 ha
  have ht (a : PhysicalDart d) (N : ℕ) :
      Tendsto (fun n => chartGroundedCesaroMean (Aₙ n) f N a) atTop
        (𝓝 (chartGroundedCesaroMean A f N a)) := by
    cases a with
    | inl a => exact htime (.inl a) (fun _ => .inl a) (Eventually.of_forall fun _ => rfl) N
    | inr _ => exact tendsto_const_nhds
  change ∀ a N, Tendsto (fun n => chartGroundedCesaroCoreGradient (Aₙ n) f N a) atTop
    (𝓝 (chartGroundedCesaroCoreGradient A f N a))
  intro a N
  by_cases ha : a.2 ∈ A.outgoing a.1
  · simp only [chartGroundedCesaroCoreGradient,ha,ite_true]
    apply ((ht (A.jumpEnd a) N).sub (ht (.inl a) N)).congr'
    filter_upwards [hout a.1,hend a ha] with n h₁ h₂
    simp [h₁,h₂,ha]
  · simp only [chartGroundedCesaroCoreGradient,ha,ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [hout a.1] with n hn
    simp [hn,ha]

/-- Finite physical prefix gradient of the named cut-source slot,
computed at the actual finite return head and gated by the true source. -/
noncomputable def rootedSpatialFiniteCesaroCutGradient (hr : Function.Injective rank)
    (n : ℕ) (z : RootedSignedSample b d) (f : State d → ℂ) (N : ℕ) (a : State d) : ℂ :=
  let digits := sampleDigits z.1
  let cut := sampleCut z.1
  let V := CutVolume.mk (digitRootBox B digits n) cut
  let ω := sampleMatching z.1
  let core := finiteMarkedGridCore (B := B) L M K slope (sampleMark z.1) ω digits cut n
  let signs := sharedPhysicalPathSigns V ω rank hr z.2
  let head := ((namedReturn ω (finiteBoxCut V) (core : Set (Site d)) (.inr a)).map Prod.snd).getD (.inr a)
  if rootedFiniteSourceAt V ω signs a then
    chartGroundedCesaroMean (rootedSpatialFiniteChart (B := B) L M K slope rank hr n z) f N head
  else 0

noncomputable def rootedSpatialInfiniteCesaroCutGradient
    (z : RootedSignedSample b d) (f : State d → ℂ) (N : ℕ) (a : State d) : ℂ :=
  if rootedOutgoingCutSource rank a z then
    chartGroundedCesaroMean (rootedInfiniteChart (B := B) L M K slope rank z) f N
      (reportedSourceHead (rootedGraphReport (B := B) L M K slope rank z) a)
  else 0

theorem rootedSpatialInfiniteCesaroCutGradient_tendsto
    (z : RootedSignedSample b d) (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x, ‖f x‖ ≤ R) (a : State d) :
    Tendsto (fun N => rootedSpatialInfiniteCesaroCutGradient (B := B) L M K slope rank z f N a)
      atTop (𝓝 (rootedGroundedWalkGradient (B := B) L M K slope rank f (.inr a) z)) := by
  by_cases hs : rootedOutgoingCutSource rank a z
  · simpa only [rootedSpatialInfiniteCesaroCutGradient,rootedGroundedWalkGradient,hs,ite_true,
      reportedWalkChart_eq_rootedInfiniteChart (B := B) L M K slope rank z a.2] using
      chartGroundedCesaroMean_tendsto (rootedInfiniteChart (B := B) L M K slope rank z) f
        (reportedSourceHead (rootedGraphReport (B := B) L M K slope rank z) a) hR hf
  · simp only [rootedSpatialInfiniteCesaroCutGradient,rootedGroundedWalkGradient,hs,ite_false]
    exact tendsto_const_nhds

/-- A genuine cut-source gradient exhausts with its named arrival.
Artificial finite-boundary sources disappear at any fixed physical slot. -/
theorem rootedSpatialCesaroCutGradient_tendsto_exhaustion_slice (hr : Function.Injective rank)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    ∀ᵐ cut ∂latticeCutLaw d rate,
      let z : RootedSignedSample b d := ((digits,η,cut),bits)
      ∀ (a : State d) (N : ℕ),
        Tendsto (fun n => rootedSpatialFiniteCesaroCutGradient (B := B) L M K slope rank hr n z f N a)
          atTop (𝓝 (rootedSpatialInfiniteCesaroCutGradient (B := B) L M K slope rank z f N a)) := by
  let D := fun j k => digits (j,k)
  let boxes := digitRootBox B D
  let ω := fun x => (η x).2
  let mark := fun x => (η x).1
  let Kₙ cut n := finiteMarkedGridCore (B := B) L M K slope mark ω D cut n
  let Kinf cut := infiniteMarkedGridCore (B := B) L M K slope mark ω D cut
  have hCore := markedGridCore_eventually_ae (B := B) L M K slope
    mark ω D (NeZero.pos b) rate hpos hex
  filter_upwards [hCore, all_active_namedAssignedReturns_ae ω rate hpos,
    rootedFiniteSourceAt_eventually_eq (B := B) L M K slope rank hr digits η bits rate hpos hex,
    rootedSpatialCesaro_tendsto_exhaustion_slice (B := B) L M K slope rank hr
      digits η bits rate hpos hex f hR hf] with cut hcore hreturn hgate htime
  let z : RootedSignedSample b d := ((digits,η,cut),bits)
  let V n := CutVolume.mk (boxes n) cut
  let S n := sharedPhysicalPathSigns (V n) ω rank hr bits
  let A := rootedInfiniteChart (B := B) L M K slope rank z
  let Aₙ n := rootedSpatialFiniteChart (B := B) L M K slope rank hr n z
  change ∀ a N, _
  intro a N
  let head := reportedSourceHead (rootedGraphReport (B := B) L M K slope rank z) a
  let headₙ n := ((namedReturn ω (finiteBoxCut (V n)) (Kₙ cut n : Set (Site d))
    (.inr a)).map Prod.snd).getD (.inr a)
  change Tendsto (fun n => if rootedFiniteSourceAt (V n) ω (S n) a then
      chartGroundedCesaroMean (Aₙ n) f N (headₙ n) else 0) atTop
    (𝓝 (if rootedOutgoingCutSource rank a z then chartGroundedCesaroMean A f N head else 0))
  have hgate' : ∀ᶠ n in atTop, rootedFiniteSourceAt (V n) ω (S n) a ↔ rootedOutgoingCutSource rank a z :=
    hgate a
  by_cases hs : rootedOutgoingCutSource rank a z
  · rw [if_pos hs]
    have ha : cut (physicalBond a) = true := hs.1
    have hhead : ∀ᶠ n in atTop, headₙ n = head :=
      (namedReturn_boxMatching_eventually_eq ω cut (Kinf cut) boxes (Kₙ cut) (fun _ => ω)
        (fun _ _ _ => rfl) hex hcore (.inr a) ha rfl (hreturn (.inr a) ha _)).mono
          fun n hn => by
            rw [show head = _ from reportedSourceHead_eq_rootedSourceHead (B := B) L M K slope rank z a]
            exact congrArg (fun r : Option (ℕ × PhysicalDart d) => (r.map Prod.snd).getD (.inr a)) hn
    have ht : Tendsto (fun n => chartGroundedCesaroMean (Aₙ n) f N head) atTop
        (𝓝 (chartGroundedCesaroMean A f N head)) := by
      cases head with
      | inl v => exact htime (.inl v) (fun _ => .inl v) (Eventually.of_forall fun _ => rfl) N
      | inr _ => exact tendsto_const_nhds
    apply ht.congr'
    filter_upwards [hhead,hgate'] with n hn hg
    simp [hg, hs, hn]
  · rw [if_neg hs]
    apply tendsto_const_nhds.congr'
    filter_upwards [hgate'] with n hn
    simp [hn,hs]

end LorentzMirror.Homogenization
