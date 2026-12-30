import LorentzMirror.Homogenization.SignedPhysicalOrientations
import LorentzMirror.Homogenization.SpatialSlotEnergyTransport

open MeasureTheory
open LorentzMirror.Moments LorentzMirror.Retention
open scoped Classical InnerProductSpace unitInterval

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Pull back a wave vector by the linear part of the physical cell symmetry. -/
noncomputable def signedWaveVector (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (k : Space d) : Space d :=
  WithLp.toLp 2 (fun i => if flip (e i) then -k (e i) else k (e i))

theorem signedCellState_reverse (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (a : State d) :
    reverseState (signedCellState B e flip a) = signedCellState B e flip (reverseState a) := by
  obtain ⟨x,v⟩ := a
  let g := signedLatticeSymmetry e flip
  let t := signedCellOffset B flip
  change ((t + g.site x) + (g.port v).displacement,(g.port v).opposite) =
    (t + g.site (x + v.displacement),g.port v.opposite)
  rw [map_add,g.displacement,g.opposite,add_assoc]

theorem bondMidpoint_signedCellState_apply (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (a : State d) (i : Fin d) :
    bondMidpoint (signedCellState B e flip a) i =
      (signedCellOffset B flip i : ℝ) +
        (if flip i then -bondMidpoint a (e.symm i) else bondMidpoint a (e.symm i)) := by
  unfold bondMidpoint
  rw [signedCellState_reverse]
  change (1 / 2 : ℝ) *
      ((signedCellOffset B flip i + signedCellName e flip a.1 i : ℤ) +
        (signedCellOffset B flip i + signedCellName e flip (reverseState a).1 i : ℤ)) =
    (signedCellOffset B flip i : ℝ) + _
  simp only [signedCellName]
  cases flip i <;> simp [realSite] <;> ring

/-- The affine phase is the same for every actual bond midpoint. -/
theorem midpointFourierPayoff_signedCellState (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (k : Space d) (ε : ℝ) (a : State d) :
    midpointFourierPayoff k ε (signedCellState B e flip a) =
      Complex.exp (Complex.I * ((ε * ∑ i, k i * (signedCellOffset B flip i : ℝ) : ℝ) : ℂ)) *
        midpointFourierPayoff (signedWaveVector e flip k) ε a := by
  have hinner : ⟪k,bondMidpoint (signedCellState B e flip a)⟫_ℝ =
      (∑ i, k i * (signedCellOffset B flip i : ℝ)) +
        ⟪signedWaveVector e flip k,bondMidpoint a⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, bondMidpoint_signedCellState_apply, add_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => mul_comm (↑(signedCellOffset B flip i) : ℝ) (k i))]
    congr 1
    rw [← Equiv.sum_comp e (fun i =>
      (if flip i then -bondMidpoint a (e.symm i) else bondMidpoint a (e.symm i)) * k i)]
    apply Finset.sum_congr rfl
    intro j _
    cases h : flip (e j) <;> simp [signedWaveVector,h]
  unfold midpointFourierPayoff
  rw [hinner,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The midpoint payoff changes by at most the affine phase error
after pulling back the wave vector. -/
theorem norm_midpointFourierPayoff_signedCellState_sub_le (B : ℕ)
    (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) (k : Space d) (ε : ℝ)
    (a : State d) (hB : 0 < B) :
    ‖midpointFourierPayoff k ε (signedCellState B e flip a) -
      midpointFourierPayoff (signedWaveVector e flip k) ε a‖ ≤
      |ε| * ((B : ℝ) * ∑ i, |k i|) := by
  rw [midpointFourierPayoff_signedCellState,← sub_one_mul,norm_mul,norm_midpointFourierPayoff,mul_one]
  exact signedCellOffset_phase_le B flip (fun i => k i) ε hB

/-- The positive-rate transformation acts on all original coordinates,
including unordered cut bonds and the independent ordered sign keys. -/
def signedPositiveSample {b : ℕ} (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (z : RootedSignedSample b d) : RootedSignedSample b d :=
  ((signedGridDigits e flip z.1.1,
    (signedMarkedEnvironment B e flip z.1.2.1,signedCutField B e flip z.1.2.2)),
    z.2 ∘ (signedCellState B e flip).symm)

theorem signedPositiveSample_preserves {b : ℕ} [NeZero b] (B : ℕ)
    (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) (p : ℝ) (rate : I) :
    MeasurePreserving (signedPositiveSample (b := b) B e flip)
      (rootedSignedLaw b d p rate) (rootedSignedLaw b d p rate) := by
  let S := signedCellState B e flip
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have ht : MeasurePreserving (fun bits : State d → Bool => bits ∘ S.symm)
      (commonSignLaw d) (commonSignLaw d) := by
    simpa [Function.comp_def] using (commonSignLaw_reindex_flip_preserves S.symm (fun _ => false))
  exact (signedOriginalGeometry_preserves B e flip p rate).prod ht

def signedCellDart (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    PhysicalDart d ≃ PhysicalDart d :=
  (signedCellState B e flip).sumCongr (signedCellState B e flip)

theorem namedCross_signedCellDart (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (cut : PhysicalBond d → Bool) :
    Function.Semiconj (signedCellDart B e flip) (namedCross cut)
      (namedCross (signedCutField B e flip cut)) := by
  intro a
  cases a with
  | inr a => rfl
  | inl a =>
    have hc : signedCutField B e flip cut (physicalBond (signedCellState B e flip a)) =
        cut (physicalBond a) := by
      rw [signedCellState_bond]
      exact congrArg cut ((signedCellBondEquiv B e flip).symm_apply_apply _)
    cases h : cut (physicalBond a) <;>
      simp [namedCross,signedCellDart,h,hc,signedCellState_reverse]

theorem namedTurn_signedCellDart (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (C : Set (Site d)) :
    Function.Semiconj (signedCellDart B e flip) (namedTurn (fun x => (f x).2) C)
      (namedTurn (fun x => (signedMarkedEnvironment B e flip f x).2)
        (signedCellSiteEquiv B e flip '' C)) := by
  intro a
  cases a with
  | inr a => rfl
  | inl a =>
    let P := signedCellSiteEquiv B e flip
    let g := signedLatticeSymmetry e flip
    obtain ⟨x,v⟩ := a
    have hx : P x ∈ P '' C ↔ x ∈ C := by
      constructor
      · rintro ⟨y,hy,he⟩
        simpa only [P.injective he] using hy
      · exact fun h => ⟨x,h,rfl⟩
    by_cases h : x ∈ C
    · have h' := hx.mpr h
      change signedCellDart B e flip (if x ∈ C then .inl (x,v) else .inl (x,(f x).2 v)) =
        (if P x ∈ P '' C then (Sum.inl (P x,g.port v) : PhysicalDart d)
          else .inl (P x,(signedMarkedEnvironment B e flip f (P x)).2 (g.port v)))
      rw [ite_eq_left h,ite_eq_left h']
      rfl
    · have h' : P x ∉ P '' C := mt hx.mp h
      change signedCellDart B e flip (if x ∈ C then .inl (x,v) else .inl (x,(f x).2 v)) =
        (if P x ∈ P '' C then (Sum.inl (P x,g.port v) : PhysicalDart d)
          else .inl (P x,(signedMarkedEnvironment B e flip f (P x)).2 (g.port v)))
      rw [ite_eq_right h,ite_eq_right h']
      change Sum.inl (P x,g.port ((f x).2 v)) =
        Sum.inl (P x,g.matching (f (P.symm (P x))).2 (g.port v))
      rw [P.symm_apply_apply,g.matching_apply_port]

/-- The transformed walk traverses the exact same retained or cut
darts in signed-permuted coordinates. -/
theorem namedStep_signedCellDart (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (cut : PhysicalBond d → Bool) (C : Set (Site d)) :
    Function.Semiconj (signedCellDart B e flip) (namedStep (fun x => (f x).2) cut C)
      (namedStep (fun x => (signedMarkedEnvironment B e flip f x).2)
        (signedCutField B e flip cut) (signedCellSiteEquiv B e flip '' C)) :=
  (namedTurn_signedCellDart B e flip f C).comp_right (namedCross_signedCellDart B e flip cut)

/-- The complete positive-rate orientation witness, including the
first and last cuts and the absence of an earlier terminal, is
transported with its actual common bit. -/
theorem hasOutgoingPathWitness_signedPositiveSample {b : ℕ} (B : ℕ)
    (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) (rank : State d → ℕ)
    (z : RootedSignedSample b d) (a : State d) :
    hasOutgoingPathWitness (rank ∘ (signedCellState B e flip).symm)
      (signedCellState B e flip a) (signedPositiveSample B e flip z) ↔
      hasOutgoingPathWitness rank a z := by
  let S := signedCellState B e flip
  let J := signedCellDart B e flip
  let f := z.1.2.1
  let ω := fun x => (f x).2
  let ω' := fun x => (signedMarkedEnvironment B e flip f x).2
  let c := sampleCut z.1
  let c' := signedCutField B e flip c
  let A := namedStep ω c ∅
  let A' := namedStep ω' c' ∅
  have hturn : Function.Semiconj J (namedTurn ω ∅) (namedTurn ω' ∅) := by
    simpa only [Set.image_empty] using namedTurn_signedCellDart B e flip f ∅
  have hstep : Function.Semiconj J A A' := by
    simpa only [Set.image_empty] using namedStep_signedCellDart B e flip f c ∅
  have hcut (a : State d) : c' (physicalBond (S a)) = c (physicalBond a) := by
    change c' (physicalBond (signedCellState B e flip a)) = _
    rw [signedCellState_bond]
    exact congrArg c ((signedCellBondEquiv B e flip).symm_apply_apply _)
  have hgo (m : ℕ) (s : State d) :
      J ((A^[m]) (.inr s)) = (A'^[m]) (.inr (S s)) := hstep.iterate_right m (.inr s)
  change (∃ w : FullNamedPathWitness ω' c' (S a),
    sharedPathForward (rank ∘ S.symm) (z.2 ∘ S.symm) w.first w.last = true) ↔
    ∃ w : FullNamedPathWitness ω c a, sharedPathForward rank z.2 w.first w.last = true
  constructor
  · rintro ⟨w,hw⟩
    let s := S.symm w.first
    let t := S.symm w.last
    have hs : S s = w.first := S.apply_symm_apply _
    have ht : S t = w.last := S.apply_symm_apply _
    refine ⟨⟨s,t,?_,?_,w.length,w.index,w.positive,w.onPath,?_,?_,?_⟩,hw⟩
    · rw [← hcut,hs]
      exact w.firstCut
    · rw [← hcut,ht]
      exact w.lastCut
    · apply J.injective
      rw [hgo,hs,w.visit]
      rfl
    · apply J.injective
      rw [hgo,hs,w.finish]
      change Sum.inr w.last = Sum.inr (S t)
      rw [ht]
    · intro m hm hm' he
      apply w.noEarlier m hm hm'
      have h := congrArg J he
      rw [hturn, hgo,hs] at h
      exact h
  · rintro ⟨w,hw⟩
    refine ⟨⟨S w.first,S w.last,?_,?_,w.length,w.index,w.positive,w.onPath,?_,?_,?_⟩,?_⟩
    · rw [hcut]
      exact w.firstCut
    · rw [hcut]
      exact w.lastCut
    · rw [← hgo,w.visit]
      rfl
    · rw [← hgo,w.finish]
      rfl
    · intro m hm hm' he
      apply w.noEarlier m hm hm'
      apply J.injective
      rw [hturn,hgo]
      exact he
    · simpa only [sharedPathForward,Function.comp_apply,Equiv.symm_apply_apply] using hw

end LorentzMirror.Homogenization
