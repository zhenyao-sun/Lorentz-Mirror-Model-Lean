import LorentzMirror.Homogenization.FiniteIncidenceError
import LorentzMirror.Homogenization.RootedResolventMeasurable
import LorentzMirror.Homogenization.CutFootprintSigns

open Filter
open scoped Classical BigOperators Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ} (V W : CutVolume d) (ω η : Environment d) (K : Finset (Site d))
    (s : V.PathSigns ω) (t : W.PathSigns η)

/-- Exact equality of the named endpoint, active-port and outward
tables identifies the finite incidence error. The resolvent part is
read from the same polynomial limits on both finite charts. -/
theorem finiteIncidenceCurrentError_congr_named
    (hports : ∀ x, finiteCurrentPorts V ω s K x = finiteCurrentPorts W η t K x)
    (hout : ∀ x p, p ∈ finiteCurrentPorts V ω s K x →
      ((V.exposureBoxOrientation ω s).outward (x,p) ↔ (W.exposureBoxOrientation η t).outward (x,p)))
    (hend : ∀ x p, p ∈ finiteCurrentPorts V ω s K x →
      finiteCurrentEndpoint V ω K (.inl (x,p)) = finiteCurrentEndpoint W η K (.inl (x,p)))
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) :
    finiteIncidenceCurrentError V ω K s a i N coeff M =
      finiteIncidenceCurrentError W η K t a i N coeff M := by
  have hL (f : Site d → ℝ) :
      finiteNamedGroundedOperator V ω s K f = finiteNamedGroundedOperator W η t K f := by
    funext x
    unfold finiteNamedGroundedOperator
    rw [← hports]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hend x p hp]
  have hF : finiteNamedCoordinateForce V ω s K i = finiteNamedCoordinateForce W η t K i := by
    funext x
    unfold finiteNamedCoordinateForce
    rw [← hports]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hend x p hp,propext (hout x p hp)]
  have hOp : finiteNamedGroundedOperator V ω s K = finiteNamedGroundedOperator W η t K :=
    funext hL
  have hP (k : ℕ) (c : ℕ → ℝ) :
      finiteNamedPolynomialPotential V ω s K i k c =
        finiteNamedPolynomialPotential W η t K i k c := by
    funext x
    unfold finiteNamedPolynomialPotential
    rw [hOp,hF]
  have hport : a.2 ∈ finiteCurrentPorts V ω s K a.1 ↔
      a.2 ∈ finiteCurrentPorts W η t K a.1 := by rw [hports]
  unfold finiteIncidenceCurrentError
  by_cases ha : a.2 ∈ finiteCurrentPorts V ω s K a.1
  · rw [if_pos ha,if_pos (hport.mp ha)]
    have hcurrent (k : ℕ) (c : ℕ → ℝ) :
        finiteNamedPolynomialCurrent V ω s K i k c (.inl a) =
          finiteNamedPolynomialCurrent W η t K i k c (.inl a) := by
      unfold finiteNamedPolynomialCurrent
      rw [hP,hend a.1 a.2 ha]
    rw [hcurrent]
    obtain ⟨order,htend⟩ := finiteNamedResolvent_polynomial_tendsto d
    have h1 := htend V ω K s i a ha
    have h2 := htend W η K t i a (hport.mp ha)
    simp_rw [hcurrent] at h1
    rw [tendsto_nhds_unique h1 h2]
  · rw [if_neg ha,if_neg (fun h => ha (hport.mpr h))]

/-- Reconstructing the matching field from its readings on the box
preserves the actual labeled incidence error. -/
theorem finiteIncidenceCurrentError_boxMatching_congr {d : ℕ} (V : CutVolume d)
    (ω η : Environment d) (K : Finset (Site d)) (he : ∀ x ∈ V.sites, ω x = η x)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) :
    finiteIncidenceCurrentError V ω K (sharedPhysicalPathSigns V ω rank hr bits) a i N coeff M =
      finiteIncidenceCurrentError V η K (sharedPhysicalPathSigns V η rank hr bits) a i N coeff M := by
  let s := sharedPhysicalPathSigns V ω rank hr bits
  let t := sharedPhysicalPathSigns V η rank hr bits
  refine finiteIncidenceCurrentError_congr_named V V ω η K s t ?_ ?_ ?_ a i N coeff M
  · intro x
    ext q
    simp only [finiteCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and]
    apply and_congr_right
    intro hx
    have ha := finiteRootedGraphAt_boxMatching_congr V ω η he K (fun _ => false) rank hr bits (x,q)
    by_cases hs : x ∈ V.sites
    · have h := congrArg (fun r : RootedGraphReadout d => r.2.2.1) ha
      simp only [finiteRootedGraphAt,dite_eq_left hs] at h
      exact decide_eq_decide.mp h
    · exact ⟨fun h => (hs h.1).elim,fun h => (hs h.1).elim⟩
  · intro x q hp
    have hs := (Finset.mem_filter.mp hp).2.2.1
    have ha := finiteRootedGraphAt_boxMatching_congr V ω η he K (fun _ => false) rank hr bits (x,q)
    have h := congrArg (fun r : RootedGraphReadout d => r.2.2.2.1) ha
    simp only [finiteRootedGraphAt,dite_eq_left hs] at h
    exact decide_eq_decide.mp h
  · intro x q hp
    unfold finiteCurrentEndpoint
    rw [namedReturn_boxCut_congr V ω η he _ _ (by
      exact (Finset.mem_filter.mp hp).2.2.1)]

/-- Reading only internal cuts leaves the named finite incidence
error identical, whatever values are assigned to exterior cut flags. -/
theorem finiteIncidenceCurrentError_extendCutFootprint {d : ℕ} (box : Finset (Site d))
    (Q : Finset (PhysicalBond d)) (hQ : internalBonds box ⊆ Q)
    (cut : PhysicalBond d → Bool) (ω : Environment d) (K : Finset (Site d))
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) :
    let V := CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))
    let W := CutVolume.mk box cut
    finiteIncidenceCurrentError V ω K (sharedPhysicalPathSigns V ω rank hr bits) a i N coeff M =
      finiteIncidenceCurrentError W ω K (sharedPhysicalPathSigns W ω rank hr bits) a i N coeff M := by
  intro V W
  let s := sharedPhysicalPathSigns V ω rank hr bits
  let t := sharedPhysicalPathSigns W ω rank hr bits
  have hA (a : State d) : (V.exposureBoxOrientation ω s).active a ↔
      (W.exposureBoxOrientation ω t).active a := by
    change (a.1 ∈ box ∧ Active ω (keptBonds box (cutSet (extendCutFootprint Q (Q.restrict cut)))) a) ↔
      (a.1 ∈ box ∧ Active ω (keptBonds box (cutSet cut)) a)
    rw [keptBonds_extendCutFootprint box Q hQ cut]
  refine finiteIncidenceCurrentError_congr_named V W ω ω K s t ?_ ?_ ?_ a i N coeff M
  · intro x
    ext q
    simp only [finiteCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and,hA]
  · intro x q _
    let a : State d := (x,q)
    have hf (h₁ : (V.exposureBoxOrientation ω s).active a)
        (h₂ : (W.exposureBoxOrientation ω t).active a) :
        (V.orientationFromSigns ω box s).forward
          (V.elementaryJump ω (V.activeHalfDart ω ⟨a,h₁⟩)) =
        (W.orientationFromSigns ω box t).forward
          (W.elementaryJump ω (W.activeHalfDart ω ⟨a,h₂⟩)) :=
      sharedPhysicalForward_extendCutFootprint box Q hQ cut ω box rank hr bits _ _ rfl
    constructor
    · rintro ⟨h,hh⟩
      exact ⟨(hA a).mp h,(hf h ((hA a).mp h)).symm.trans hh⟩
    · rintro ⟨h,hh⟩
      exact ⟨(hA a).mpr h,(hf ((hA a).mpr h) h).trans hh⟩
  · intro x q _
    unfold finiteCurrentEndpoint
    rw [namedReturn_extendCutFootprint box Q hQ cut ω]

end LorentzMirror.Homogenization
