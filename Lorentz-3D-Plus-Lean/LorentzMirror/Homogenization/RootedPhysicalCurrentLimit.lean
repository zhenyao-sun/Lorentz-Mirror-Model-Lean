import LorentzMirror.Homogenization.RootedCurrentStencil
import LorentzMirror.Homogenization.RootedGraphStability
import LorentzMirror.Homogenization.CanonicalReturnLimit

open Filter MeasureTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The finite current inputs use the actual finite graph, including
boundary killing and the labelled half-port at each terminal. -/
noncomputable def finiteCurrentPorts (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (K : Finset (Site d)) (x : Site d) : Finset (Port d) :=
  Finset.univ.filter fun p => x ∈ K ∧ (V.exposureBoxOrientation ω s).active (x,p)

noncomputable def finiteCurrentEndpoint (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (a : PhysicalDart d) : Option (PhysicalDart d) :=
  (namedReturn ω (finiteBoxCut V) (K : Set (Site d)) a).map Prod.snd

noncomputable def finiteNamedGroundedOperator (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (K : Finset (Site d)) (u : Site d → ℝ) (x : Site d) : ℝ :=
  ∑ p ∈ finiteCurrentPorts V ω s K x,
    ((finiteCurrentEndpoint V ω K (.inl (x,p))).map
      (fun y => u x - rootedGroundedPotential u y)).getD 0

noncomputable def finiteNamedCoordinateForce (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (K : Finset (Site d)) (i : Fin d) (x : Site d) : ℝ :=
  ∑ p ∈ finiteCurrentPorts V ω s K x,
    ((finiteCurrentEndpoint V ω K (.inl (x,p))).map (fun y =>
      let displacement := (rootedDartPosition y) i - (realSite x) i
      if (V.exposureBoxOrientation ω s).outward (x,p) then displacement else -displacement)).getD 0

noncomputable def finiteNamedPolynomialPotential (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (K : Finset (Site d)) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (x : Site d) :
    ℝ :=
  ∑ k ∈ Finset.range N, coeff k *
    (((finiteNamedGroundedOperator V ω s K)^[k] (finiteNamedCoordinateForce V ω s K i)) x)

theorem finiteCurrentEndpoint_eq_physicalArrowEnd (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (O : V.Orientation ω K) (a : V.Arrow ω K O) :
    finiteCurrentEndpoint V ω K (physicalArrowName V ω K O a) =
      some (physicalArrowEnd V ω K O a) := by
  unfold finiteCurrentEndpoint
  have h := namedReturn_finiteBoxCut V ω K a.val
  change namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (physicalArrowName V ω K O a) =
    some (_,physicalArrowEnd V ω K O a) at h
  rw [h]
  rfl

set_option maxHeartbeats 850000 in
/-- At fixed positive cut rate, the actual finite physical coordinate
force and every fixed polynomial potential stabilize at all named
rooted sites under the joint cut and common-sign coupling. -/
theorem finiteNamedPolynomialPotential_eventually_ae
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ (x : Site d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ),
      ∀ᶠ n in atTop,
      let z : RootedSignedSample b d := ((digits,η,cut),bits)
      let V := CutVolume.mk (digitRootBox B (sampleDigits z.1) n) cut
      let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) cut n
      let g := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank z
      finiteNamedPolynomialPotential V (sampleMatching z.1)
        (sharedPhysicalPathSigns V (sampleMatching z.1) rank hr bits) K i N coeff x =
      reportedPolynomialPotential g (fun a => (g a).2.2.2.1) i N coeff x := by
  let D := fun j k => digits (j,k)
  let boxes := digitRootBox B D
  let ω := fun x => (η x).2
  let mark := fun x => (η x).1
  let Kₙ cut n := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut n
  let K cut := infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut
  filter_upwards [markedGridCore_eventually_ae (B := B) lineCap trailCap incompleteCap expansion
    mark ω D (Nat.pos_of_ne_zero (NeZero.ne b)) rate hpos hex,
    finiteRootedGraphAt_eventually_eq (B := B) lineCap trailCap incompleteCap expansion rank hr
      digits η bits rate hpos hex,
    all_active_namedAssignedReturns_ae ω rate hpos] with cut hK hReport hReturn
  let z : RootedSignedSample b d := ((digits,η,cut),bits)
  let V n := CutVolume.mk (boxes n) cut
  let signs n := sharedPhysicalPathSigns (V n) ω rank hr bits
  let g := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank z
  let stepₙ n := finiteNamedGroundedOperator (V n) ω (signs n) (Kₙ cut n)
  let forceₙ n := finiteNamedCoordinateForce (V n) ω (signs n) (Kₙ cut n)
  let step := reportedGroundedOperator g
  let force := reportedCoordinateForce g (fun a => (g a).2.2.2.1)
  have hP (x : Site d) :
      ∀ᶠ n in atTop, finiteCurrentPorts (V n) ω (signs n) (Kₙ cut n) x =
        reportedActiveCorePorts g x := by
    have hp (p : Port d) := hReport (x,p)
    filter_upwards [hex x,hK x,eventually_all.mpr hp] with n hx hk h
    ext p
    have he := congrArg (fun r : RootedGraphReadout d => r.2.2.1) (h p)
    change (finiteRootedGraphAt (V n) ω (signs n) (Kₙ cut n) mark (x,p)).2.2.1 =
      (g (x,p)).2.2.1 at he
    have hk' : x ∈ Kₙ cut n ↔ x ∈ reportedCore g :=
      hk.trans (by rw [reportedCore_eq_rootedInfiniteCore (B := B) lineCap trailCap
        incompleteCap expansion rank z p]; rfl)
    have hx' : x ∈ (V n).sites := hx
    simp only [finiteRootedGraphAt,dite_eq_left hx'] at he
    simp only [finiteCurrentPorts,reportedActiveCorePorts,Finset.mem_filter,Finset.mem_univ,true_and,hk',← he,
      decide_eq_true_eq]
  have hEnd (x : Site d) (p : Port d) (hp : p ∈ reportedActiveCorePorts g x) :
      ∀ᶠ n in atTop, finiteCurrentEndpoint (V n) ω (Kₙ cut n) (.inl (x,p)) =
        reportedCurrentEndpoint g (.inl (x,p)) := by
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
    exact h.mono fun n hn => congrArg (Option.map Prod.snd)
      (hn.trans (namedReturn_eq_report (B := B) lineCap trailCap incompleteCap expansion rank
        z p (.inl (x,p))).symm)
  have hStep (uₙ : ℕ → Site d → ℝ) (u : Site d → ℝ)
      (hu : ∀ x, ∀ᶠ n in atTop, uₙ n x = u x) (x : Site d) :
      ∀ᶠ n in atTop, stepₙ n (uₙ n) x = step u x := by
    have hTerm (p : {p // p ∈ reportedActiveCorePorts g x}) :
        ∀ᶠ n in atTop, ((finiteCurrentEndpoint (V n) ω (Kₙ cut n) (.inl (x,p.val))).map
          (fun y => uₙ n x - rootedGroundedPotential (uₙ n) y)).getD 0 =
        ((reportedCurrentEndpoint g (.inl (x,p.val))).map
          (fun y => u x - rootedGroundedPotential u y)).getD 0 := by
      cases he : reportedCurrentEndpoint g (.inl (x,p.val)) with
      | none =>
        filter_upwards [hEnd x p.val p.property] with n hn
        rw [hn,he]
        rfl
      | some q =>
        filter_upwards [hEnd x p.val p.property,hu x,hu (physicalDartSite q)] with n hn hx hq
        rw [hn,he,hx]
        cases q <;> simpa [rootedGroundedPotential,physicalDartSite] using hq
    filter_upwards [hP x,eventually_all.mpr hTerm] with n hp hh
    change (∑ p ∈ finiteCurrentPorts (V n) ω (signs n) (Kₙ cut n) x, _) =
      ∑ p ∈ reportedActiveCorePorts g x, _
    rw [hp]
    exact Finset.sum_congr rfl fun p hm => hh ⟨p,hm⟩
  have hForce (i : Fin d) (x : Site d) : ∀ᶠ n in atTop, forceₙ n i x = force i x := by
    have hp (p : {p // p ∈ reportedActiveCorePorts g x}) :
        ∀ᶠ n in atTop, finiteCurrentEndpoint (V n) ω (Kₙ cut n) (.inl (x,p.val)) =
            reportedCurrentEndpoint g (.inl (x,p.val)) ∧
          ((V n).exposureBoxOrientation ω (signs n)).outward (x,p.val) =
            ((g (x,p.val)).2.2.2.1 = true) := by
      filter_upwards [hEnd x p.val p.property,hex x,hReport (x,p.val)] with n he hx hr
      have hd := congrArg (fun r : RootedGraphReadout d => r.2.2.2.1) hr
      change (finiteRootedGraphAt (V n) ω (signs n) (Kₙ cut n) mark (x,p.val)).2.2.2.1 =
        (g (x,p.val)).2.2.2.1 at hd
      have hx' : x ∈ (V n).sites := hx
      simp only [finiteRootedGraphAt,dite_eq_left hx'] at hd
      exact ⟨he,propext (by rw [← hd,decide_eq_true_eq])⟩
    filter_upwards [hP x,eventually_all.mpr hp] with n hs hh
    change (∑ p ∈ finiteCurrentPorts (V n) ω (signs n) (Kₙ cut n) x, _) =
      ∑ p ∈ reportedActiveCorePorts g x, _
    rw [hs]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨he,hd⟩ := hh ⟨p,hp⟩
    change ((finiteCurrentEndpoint (V n) ω (Kₙ cut n) (.inl (x,p))).map _).getD 0 = _
    rw [he]
    simp only [hd]
  have hIter (i : Fin d) (k : ℕ) (x : Site d) :
      ∀ᶠ n in atTop, ((stepₙ n)^[k] (forceₙ n i)) x = (step^[k] (force i)) x := by
    induction k generalizing x with
    | zero => exact hForce i x
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact hStep _ _ ih x
  intro x i N coeff
  have hAll (k : {k // k ∈ Finset.range N}) := hIter i k x
  filter_upwards [eventually_all.mpr hAll] with n hn
  change (∑ k ∈ Finset.range N, coeff k * ((stepₙ n)^[k] (forceₙ n i)) x) =
    ∑ k ∈ Finset.range N, coeff k * (step^[k] (force i)) x
  exact Finset.sum_congr rfl fun k hk => congrArg (coeff k * ·) (hn ⟨k,hk⟩)

/-- The finite current written on its actual named outgoing arrow.
The arrow orientation fixes its given tail; the first-return endpoint
may itself be a terminal. -/
noncomputable def finiteNamedPolynomialCurrent (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (K : Finset (Site d)) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ)
    (a : PhysicalDart d) : Option ℝ :=
  (finiteCurrentEndpoint V ω K a).map (fun y =>
    rootedGroundedPotential (finiteNamedPolynomialPotential V ω s K i N coeff) y -
      rootedGroundedPotential (finiteNamedPolynomialPotential V ω s K i N coeff) a)

end LorentzMirror.Homogenization
