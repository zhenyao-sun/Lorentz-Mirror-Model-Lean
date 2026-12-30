import LorentzMirror.Homogenization.ZeroObservedStationarity
import LorentzMirror.Homogenization.RootedActivity
import LorentzMirror.Homogenization.NamedReturnReversal

open Filter MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The original local matching interchanges the two physical
directions of a through path at any observed site. -/
theorem zeroPathForward_matching_flip (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (ω : Environment d) (x : Site d) (p : Port d) :
    zeroPathForward rank bits ω (x,ω x p) = !zeroPathForward rank bits ω (x,p) := by
  have he : step ω (reverseState (x,p)) = (x,ω x p) := by
    simp [step,reverseState,sub_eq_add_neg,← add_assoc]
  rw [← he]
  exact (zeroPathForward_shift rank hr bits ω (reverseState (x,p)) 1).trans
    (zeroPathForward_reverse rank hr bits ω (x,p))

theorem zeroPath_nonreturning_matching_iff (ω : Environment d) (x : Site d) (p : Port d) :
    Nonreturning ω (x,ω x p) ↔ Nonreturning ω (x,p) := by
  have he : step ω (reverseState (x,p)) = (x,ω x p) := by
    simp [step,reverseState,sub_eq_add_neg,← add_assoc]
  rw [← he,nonreturning_step_iff,nonreturning_reverse_iff]

/-- The physical retained star is balanced on the original sign
tape, including the absence of closed trajectories. -/
theorem zeroCurrentPorts_balance (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (ω : Environment d) (K : Set (Site d)) (x : Site d) :
    ((zeroCurrentPorts ω K x).filter (fun p => zeroPathForward rank bits ω (x,p) = true)).card =
      ((zeroCurrentPorts ω K x).filter (fun p => zeroPathForward rank bits ω (x,p) = false)).card := by
  apply Finset.card_bij' (fun p _ => ω x p) (fun p _ => ω x p)
  · intro p hp
    simp only [Finset.mem_filter,zeroCurrentPorts,Finset.mem_univ,true_and] at hp ⊢
    rw [zeroPath_nonreturning_matching_iff,zeroPathForward_matching_flip rank hr]
    simp [hp]
  · intro p hp
    simp only [Finset.mem_filter,zeroCurrentPorts,Finset.mem_univ,true_and] at hp ⊢
    rw [zeroPath_nonreturning_matching_iff,zeroPathForward_matching_flip rank hr]
    simp [hp]
  · intro p _
    exact Matching.apply_apply _ _
  · intro p _
    exact Matching.apply_apply _ _

private theorem measurableSet_observedStarPreference (L M K slope : ℝ)
    (x : Site d) (p : Port d) (out : Bool) :
    MeasurableSet {z : RootedZeroSignedSample b d |
      p ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K slope z.1) x ∧
        z.2 (x,p) = out} := by
  have hω : Measurable (fun z : RootedZeroSignedSample b d => fun y => (z.1.2 y).2) :=
    measurable_pi_iff.mpr fun y => measurable_snd.comp
      ((measurable_pi_apply y).comp (measurable_snd.comp measurable_fst))
  simp only [zeroCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ((measurable_fst (measurableSet_zeroSampleCore (B := B) L M K slope x)).inter
    (hω (measurableSet_nonreturning (x,p)))).inter
      (measurableSet_eq_fun ((measurable_pi_apply (x,p)).comp measurable_snd) measurable_const)

/-- Under the stationary observed law the full named star is
balanced almost surely, simultaneously at every physical site. -/
theorem ae_zeroObservedStar_balance (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (p : ℝ) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ x : Site d,
      let star := zeroCurrentPorts (fun y => (z.1.2 y).2)
        (zeroSampleCore (B := B) L M K slope z.1) x
      (star.filter (fun q => z.2 (x,q) = true)).card =
        (star.filter (fun q => z.2 (x,q) = false)).card := by
  let c (x : Site d) (out : Bool) (z : RootedZeroSignedSample b d) :=
    ((zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K slope z.1) x).filter
      fun q => z.2 (x,q) = out).card
  have hc x out : Measurable (c x out) := by
    simp only [c,zeroCurrentPorts,Finset.filter_filter,Finset.card_filter]
    apply Finset.measurable_sum (Finset.univ : Finset (Port d))
    intro q _
    have hq := measurableSet_observedStarPreference (B := B) (b := b) L M K slope x q out
    simp only [zeroCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and] at hq
    exact measurable_const.ite hq measurable_const
  change ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ x, c x true z = c x false z
  apply ae_all_iff.mpr
  intro x
  rw [zeroObservedLaw,ae_map_iff (measurable_observeZeroSigns rank hr).aemeasurable
    (measurableSet_eq_fun (hc x true) (hc x false))]
  exact Eventually.of_forall fun z =>
    zeroCurrentPorts_balance rank hr z.2 (fun y => (z.1.2 y).2)
      (zeroSampleCore (B := B) L M K slope z.1) x


noncomputable def observedZeroEndpoint (L M K slope : ℝ)
    (a : State d) (z : RootedZeroSignedSample b d) : Option (PhysicalDart d) :=
  zeroCurrentEndpoint (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K slope z.1) a

local instance : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance : MeasurableSpace (PhysicalDart d) := ⊤

theorem measurable_observedZeroEndpoint (L M K slope : ℝ) (a : State d) :
    Measurable (observedZeroEndpoint (B := B) (b := b) L M K slope a) := by
  have hω : Measurable (fun z : RootedZeroSignedSample b d => fun y => (z.1.2 y).2) :=
    measurable_pi_iff.mpr fun y => measurable_snd.comp
      ((measurable_pi_apply y).comp (measurable_snd.comp measurable_fst))
  have hm := measurable_namedReturn hω (cut := fun _ _ => false) measurable_const
    (fun x => measurable_fst (measurableSet_zeroSampleCore (B := B) (b := b) L M K slope x))
    (a := fun _ => (.inl a : PhysicalDart d)) measurable_const
  exact (measurable_of_countable (Option.map Prod.snd)).comp hm

theorem measurableSet_zeroStarMem (L M K slope : ℝ) (a : State d) :
    MeasurableSet {z : RootedZeroSignedSample b d |
      a.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K slope z.1) a.1} := by
  have hω : Measurable (fun z : RootedZeroSignedSample b d => fun y => (z.1.2 y).2) :=
    measurable_pi_iff.mpr fun y => measurable_snd.comp
      ((measurable_pi_apply y).comp (measurable_snd.comp measurable_fst))
  simp only [zeroCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (measurable_fst (measurableSet_zeroSampleCore (B := B) (b := b) L M K slope a.1)).inter
    (hω (measurableSet_nonreturning a))

/-- A port on an actual retained infinite path has a unique opposite
end of its first-return route. That end is again a retained active
port, and the joint orientation chooses exactly one departure. -/
theorem ae_zeroObservedEnd_reciprocal (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (p : ℝ) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ a : State d,
      let ω : Environment d := fun y => (z.1.2 y).2
      let core := zeroSampleCore (B := B) L M K slope z.1
      a.2 ∈ zeroCurrentPorts ω core a.1 →
        ∃ t : State d, t.2 ∈ zeroCurrentPorts ω core t.1 ∧
          observedZeroEndpoint (B := B) L M K slope a z = some (.inl t) ∧
          observedZeroEndpoint (B := B) L M K slope t z = some (.inl a) ∧
          z.2 t = !z.2 a := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let ξ := rootedZeroSignedLaw b d p
  let obs := observeZeroSigns (b := b) rank
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hF : MeasurePreserving (Prod.fst : RootedZeroSignedSample b d → RootedZeroCutSample b d) ξ μ :=
    measurePreserving_fst
  have hfirst := hF.quasiMeasurePreserving.ae
    (ae_zeroCore_firstHit_of_miss_null (B := B) L M K slope p hmiss)
  have hbox := hF.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
      (ν := markedEnvironmentLaw d p)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)))
  apply ae_all_iff.mpr
  intro a
  rw [zeroObservedLaw,ae_map_iff (measurable_observeZeroSigns rank hr).aemeasurable]
  · filter_upwards [hfirst,hbox] with z hz hboxZ
    let ω : Environment d := fun y => (z.1.2 y).2
    let core := zeroSampleCore (B := B) L M K slope z.1
    dsimp only
    intro ha
    change a.2 ∈ (Finset.univ : Finset (Port d)).filter
      (fun q => a.1 ∈ core ∧ Nonreturning ω (a.1,q)) at ha
    obtain ⟨ha₁,ha₂⟩ : a.1 ∈ core ∧ Nonreturning ω a := (Finset.mem_filter.mp ha).2
    obtain ⟨m,hm,hmPrev⟩ := hz a ha₂
    let t := reverseState (stateAt ω a m)
    have hcore : core = zeroCutMarkedGridCore (B := B) L M K slope
        (fun y => (z.1.2 y).1) ω (fun j k => z.1.1 (j,k)) :=
      zeroSampleCore_eq_of_exhaustion (B := B) L M K slope z.1 hboxZ
    have hhit : (stateAt ω a (m+1)).1 ∈ core := by
      rw [hcore]
      exact hm
    have hprev : ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉ core := by
      rw [hcore]
      exact hmPrev
    have hrt : namedReturn ω (fun _ => false) core (.inl a) = some (m+1,.inl t) :=
      namedReturn_of_frozen_firstHit ω _ core a m (fun _ _ => rfl) hprev hhit
    have hback : namedReturn ω (fun _ => false) core (.inl t) = some (m+1,.inl a) :=
      namedReturn_reverse ω _ core _ _ _ (by simp) (by simp [namedTurn,ha₁]) hrt
    have ht₁ : t.1 ∈ core := by
      change (step ω (stateAt ω a m)).1 ∈ core
      rwa [← stateAt_succ]
    have ht₂ : Nonreturning ω t :=
      (nonreturning_reverse_iff ω _).mpr ((nonreturning_stateAt_iff ω a m).mpr ha₂)
    refine ⟨t,by simp [zeroCurrentPorts,observeZeroSigns,ω,core,ht₁,ht₂],?_,?_,?_⟩
    · change (namedReturn ω (fun _ => false) core (.inl a)).map Prod.snd = _
      simp [hrt]
    · change (namedReturn ω (fun _ => false) core (.inl t)).map Prod.snd = _
      simp [hback]
    · change zeroPathForward rank z.2 ω (reverseState (stateAt ω a m)) = _
      rw [zeroPathForward_reverse rank hr]
      exact congrArg Bool.not (zeroPathForward_shift rank hr z.2 ω a (m : ℤ))
  · let E (t : State d) := {z : RootedZeroSignedSample b d |
      t.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2)
          (zeroSampleCore (B := B) L M K slope z.1) t.1 ∧
      observedZeroEndpoint (B := B) L M K slope a z = some (.inl t) ∧
      observedZeroEndpoint (B := B) L M K slope t z = some (.inl a) ∧ z.2 t = !z.2 a}
    have hE t : MeasurableSet (E t) :=
      (measurableSet_zeroStarMem (B := B) L M K slope t).inter
        ((measurableSet_eq_fun (measurable_observedZeroEndpoint (B := B) L M K slope a) measurable_const).inter
        ((measurableSet_eq_fun (measurable_observedZeroEndpoint (B := B) L M K slope t) measurable_const).inter
        (measurableSet_eq_fun ((measurable_pi_apply t).comp measurable_snd)
          ((measurable_of_countable Bool.not).comp ((measurable_pi_apply a).comp measurable_snd)))))
    have hun : {z | ∃ t, z ∈ E t} = ⋃ t, E t := by ext z; simp
    apply MeasurableSet.imp (measurableSet_zeroStarMem (B := B) (b := b) L M K slope a)
    change MeasurableSet {z | ∃ t, z ∈ E t}
    rw [hun]
    exact MeasurableSet.iUnion hE

end LorentzMirror.Homogenization
