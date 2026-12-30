import LorentzMirror.Homogenization.RootedPhysicalCurrentLimit

open Filter MeasureTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

private theorem map_current_endpoint_eq {d : ℕ} (a : PhysicalDart d)
    (endₙ endpoint : Option (PhysicalDart d)) (uₙ u : Site d → ℝ)
    (he : endₙ = endpoint) (ha : uₙ (physicalDartSite a) = u (physicalDartSite a))
    (h : ∀ q ∈ endpoint, uₙ (physicalDartSite q) = u (physicalDartSite q)) :
    endₙ.map (fun q => rootedGroundedPotential uₙ q - rootedGroundedPotential uₙ a) =
      endpoint.map (fun q => rootedGroundedPotential u q - rootedGroundedPotential u a) := by
  subst endₙ
  cases endpoint with
  | none => rfl
  | some q =>
    have hq := h q (by simp)
    cases q <;> cases a <;> simp_all [rootedGroundedPotential,physicalDartSite]

set_option maxHeartbeats 850000 in
/-- At fixed positive cut rate, a retained active rooted incidence and
its actual finite named polynomial current stabilize together. The
current is read in the supplied incidence direction. -/
theorem finiteNamedPolynomialCurrent_eventually_ae
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ (x : Site d) (p : Port d) (i : Fin d) (N : ℕ)
      (coeff : ℕ → ℝ),
      let z : RootedSignedSample b d := ((digits,η,cut),bits)
      let g := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank z
      p ∈ reportedActiveCorePorts g x →
      ∀ᶠ n in atTop,
      let V := CutVolume.mk (digitRootBox B (sampleDigits z.1) n) cut
      let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) cut n
      finiteNamedPolynomialCurrent V (sampleMatching z.1)
        (sharedPhysicalPathSigns V (sampleMatching z.1) rank hr bits) K i N coeff (.inl (x,p)) =
      (reportedCurrentEndpoint g (.inl (x,p))).map (reportedPolynomialCurrent g
        (fun a => (g a).2.2.2.1) i N coeff (.inl (x,p))) := by
  let D := fun j k => digits (j,k)
  let boxes := digitRootBox B D
  let ω := fun x => (η x).2
  let mark := fun x => (η x).1
  let Kₙ cut n := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut n
  let K cut := infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut
  filter_upwards [markedGridCore_eventually_ae (B := B) lineCap trailCap incompleteCap expansion
    mark ω D (Nat.pos_of_ne_zero (NeZero.ne b)) rate hpos hex,
    all_active_namedAssignedReturns_ae ω rate hpos,
    finiteNamedPolynomialPotential_eventually_ae (B := B) lineCap trailCap incompleteCap expansion
      rank hr digits η bits rate hpos hex] with cut hK hReturn hPotential
  let z : RootedSignedSample b d := ((digits,η,cut),bits)
  let V n := CutVolume.mk (boxes n) cut
  let signs n := sharedPhysicalPathSigns (V n) ω rank hr bits
  let g := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank z
  intro x p i N coeff z' g' hp
  change p ∈ reportedActiveCorePorts g x at hp
  have hk := (Finset.mem_filter.mp hp).2.1
  have ha := (Finset.mem_filter.mp hp).2.2
  have hk' : x ∈ K cut := by
    rwa [reportedCore_eq_rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion rank z p] at hk
  have ha' : NamedPathActive ω cut (.inl (x,p)) := by
    change decide (Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) (x,p)) = true at ha
    exact decide_eq_true_eq.mp ha
  have hs : namedTurn ω (K cut) (.inl (x,p)) = .inl (x,p) := by simp [namedTurn,hk']
  have h := namedReturn_boxMatching_eventually_eq ω cut (K cut) boxes (Kₙ cut) (fun _ => ω)
    (fun _ _ _ => rfl) hex hK (.inl (x,p)) ha' hs (hReturn (.inl (x,p)) ha' (K cut))
  have hEnd : ∀ᶠ n in atTop, finiteCurrentEndpoint (V n) ω (Kₙ cut n) (.inl (x,p)) =
      reportedCurrentEndpoint g (.inl (x,p)) :=
    h.mono fun n hn => congrArg (Option.map Prod.snd)
      (hn.trans (namedReturn_eq_report (B := B) lineCap trailCap incompleteCap expansion rank
        z p (.inl (x,p))).symm)
  change ∀ᶠ n in atTop, finiteNamedPolynomialCurrent (V n) ω (signs n) (Kₙ cut n) i N coeff
    (.inl (x,p)) = (reportedCurrentEndpoint g (.inl (x,p))).map
      (reportedPolynomialCurrent g (fun a => (g a).2.2.2.1) i N coeff (.inl (x,p)))
  have hu (y : Site d) : ∀ᶠ n in atTop,
      finiteNamedPolynomialPotential (V n) ω (signs n) (Kₙ cut n) i N coeff y =
        reportedPolynomialPotential g (fun a => (g a).2.2.2.1) i N coeff y :=
    hPotential y i N coeff
  cases he : reportedCurrentEndpoint g (.inl (x,p)) with
  | none =>
    filter_upwards [hEnd,hu x] with n hn hx
    exact map_current_endpoint_eq _ _ _ _ _ (hn.trans he) hx (by simp)
  | some q =>
    filter_upwards [hEnd,hu x,hu (physicalDartSite q)] with n hn hx hy
    exact map_current_endpoint_eq _ _ _ _ _ (hn.trans he) hx (fun y hyq => by
      have hyq' : q = y := by simpa using hyq
      subst y
      exact hy)

end LorentzMirror.Homogenization
