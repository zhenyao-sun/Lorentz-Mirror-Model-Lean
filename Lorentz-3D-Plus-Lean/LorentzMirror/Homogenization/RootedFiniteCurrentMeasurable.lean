import LorentzMirror.Homogenization.CanonicalFiniteGeometry
import LorentzMirror.Homogenization.RootedPolynomialCurrentLimit

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance finiteCurrentDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance finiteCurrentOptionalDartSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance finiteCurrentReturnSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance finiteCurrentReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤

variable (lineCap trailCap incompleteCap expansion : ℝ)
  (rank : State d → ℕ) (hr : Function.Injective rank)

def rootedCurrentVolume (n : ℕ) (z : RootedSignedSample b d) : CutVolume d :=
  ⟨digitRootBox B (sampleDigits z.1) n,sampleCut z.1⟩

noncomputable def rootedCurrentCore (n : ℕ) (z : RootedSignedSample b d) : Finset (Site d) :=
  finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
    (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) (sampleCut z.1) n

noncomputable def rootedCurrentSigns (n : ℕ) (z : RootedSignedSample b d) :
    (rootedCurrentVolume (B := B) n z).PathSigns (sampleMatching z.1) :=
  sharedPhysicalPathSigns _ _ rank hr z.2

local notation "V[" n "," z "]" => rootedCurrentVolume (B := B) n z
local notation "K[" n "," z "]" =>
  rootedCurrentCore (B := B) lineCap trailCap incompleteCap expansion n z
local notation "ω[" z "]" => sampleMatching z.1
local notation "S[" n "," z "]" => rootedCurrentSigns (B := B) rank hr n z

/-- The actual finite polynomial read on a named active incidence.
Absent incidences have zero cost. Current is read in the named
direction, including when that direction opposes the arrow. -/
noncomputable def rootedFinitePolynomialAt (n : ℕ) (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (z : RootedSignedSample b d) : ℝ :=
  if a.2 ∈ finiteCurrentPorts (V[n,z]) ω[z] (S[n,z]) (K[n,z]) a.1 then
    (finiteNamedPolynomialCurrent (V[n,z]) ω[z] (S[n,z]) (K[n,z]) i N coeff (.inl a)).getD 0
  else 0

private def currentAtom (n : ℕ) (Q : Finset (PhysicalBond d))
    (z : RootedSignedSample b d) : FiniteScoreAtom b d n Q :=
  (readDigitPrefix n z.1.1,Q.restrict z.1.2.2)

private theorem measurable_currentAtom (n : ℕ) (Q : Finset (PhysicalBond d)) :
    Measurable (currentAtom (b := b) n Q) := by
  apply Measurable.prodMk
  · have h : Measurable (readDigitPrefix (b := b) (d := d) n) :=
      measurable_pi_iff.mpr fun i : Fin d × Fin n => measurable_pi_apply (i.1,i.2.val)
    exact h.comp (measurable_fst.comp measurable_fst)
  · exact Q.measurable_restrict.comp (measurable_sampleCut.comp measurable_fst)

private noncomputable def currentMarkSigns (z : RootedSignedSample b d) :
    (Site d → Bool × Matching d) × (State d → Bool) := (z.1.2.1,z.2)

private theorem measurable_currentMarkSigns : Measurable (currentMarkSigns (b := b) (d := d)) :=
  (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd

private noncomputable def basicPortAt (n : ℕ) (a : State d) (z : RootedSignedSample b d) :
    RootedGraphReadout d :=
  finiteRootedGraphAt (V[n,z]) ω[z] (S[n,z]) ∅ (fun _ => false) a

private noncomputable def basicPortAtom (n : ℕ) (a : State d) (Q : Finset (PhysicalBond d))
    (atom : FiniteScoreAtom b d n Q)
    (w : FairProfile (volumeOnAtom (B := B) n Q atom).sites
      (volumeOnAtom (B := B) n Q atom).cuts) : RootedGraphReadout d :=
  let V := volumeOnAtom (B := B) n Q atom
  let ω := profileEnvironment V.sites w.1
  finiteRootedGraphAt V ω (V.pathSignsOfHalfSigns ω w.2) ∅ (fun _ => false) a

private theorem basicPortAtom_eq (n : ℕ) (a : State d) (z : RootedSignedSample b d) :
    let Q := jointScoreFootprint (B := B) (b := b) n a a
    let atom := currentAtom n Q z
    basicPortAtom (B := B) n a Q atom
      (sharedFairProfile (volumeOnAtom (B := B) n Q atom) rank hr (currentMarkSigns z)) =
      basicPortAt (B := B) rank hr n a z := by
  intro Q atom
  let V := volumeOnAtom (B := B) n Q atom
  let w := sharedFairProfile V rank hr (currentMarkSigns z)
  change basicPortAtom (B := B) n a Q atom w = _
  let ω₀ := profileEnvironment V.sites w.1
  change finiteRootedGraphAt V ω₀ (V.pathSignsOfHalfSigns ω₀ w.2) ∅ (fun _ => false) a = _
  rw [sharedFairProfile_pathSigns V rank hr (currentMarkSigns z)]
  rw [finiteRootedGraphAt_boxMatching_congr V _ ω[z]
    (fun x hx => sharedFairProfile_matching V rank hr (currentMarkSigns z) x hx)]
  have hV : V = CutVolume.mk (digitRootBox B (sampleDigits z.1) n)
      (extendCutFootprint Q (Q.restrict (sampleCut z.1))) := by
    exact congrArg (fun box => CutVolume.mk box (extendCutFootprint Q (Q.restrict (sampleCut z.1))))
      (digitRootBox_extendDigitPrefix n z.1.1)
  rw [hV]
  have hQ : internalBonds (digitRootBox B (sampleDigits z.1) n) ⊆ Q := by
    change internalBonds (digitRootBox B (fun j k => z.1.1 (j,k)) n) ⊆ Q
    rw [← digitRootBox_extendDigitPrefix n z.1.1]
    exact internalBonds_subset_jointScoreFootprint n a a (readDigitPrefix n z.1.1)
  exact finiteRootedGraphAt_extendCutFootprint _ Q hQ _ _ _ _ rank hr z.2 a
    (Finset.mem_insert_self _ _)

private theorem measurable_basicPortAt (n : ℕ) (a : State d) :
    Measurable (basicPortAt (B := B) (b := b) rank hr n a) := by
  let Q := jointScoreFootprint (B := B) (b := b) n a a
  let F (atom : FiniteScoreAtom b d n Q)
      (w : (Site d → Bool × Matching d) × (State d → Bool)) :=
    basicPortAtom (B := B) n a Q atom (sharedFairProfile (volumeOnAtom (B := B) n Q atom) rank hr w)
  have hF : Measurable (Function.uncurry F) :=
    measurable_from_prod_countable_right fun atom =>
      (measurable_of_countable (basicPortAtom (B := B) n a Q atom)).comp
        (measurable_sharedFairProfile _ rank hr)
  have h := hF.comp ((measurable_currentAtom n Q).prodMk measurable_currentMarkSigns)
  exact (show Function.uncurry F ∘ (fun z => (currentAtom n Q z,currentMarkSigns z)) =
    basicPortAt (B := B) rank hr n a from funext (basicPortAtom_eq (B := B) rank hr n a)) ▸ h

theorem measurableSet_rootedFiniteCurrentPort (n : ℕ) (a : State d) :
    MeasurableSet {z : RootedSignedSample b d | a.2 ∈
      finiteCurrentPorts (V[n,z]) ω[z] (S[n,z]) (K[n,z]) a.1} := by
  have hK := (measurable_fst : Measurable (Prod.fst : RootedSignedSample b d → _))
    (measurableSet_finiteMarkedGridCore (B := B) (b := b)
    lineCap trailCap incompleteCap expansion n a.1)
  have hA := ((measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.1)).comp
    (measurable_basicPortAt (B := B) (b := b) rank hr n a)) (measurableSet_singleton true)
  convert hK.inter hA using 1
  ext z
  change a.2 ∈ finiteCurrentPorts (V[n,z]) ω[z] (S[n,z]) (K[n,z]) a.1 ↔
    a.1 ∈ K[n,z] ∧ (basicPortAt (B := B) rank hr n a z).2.2.1 = true
  by_cases ha : a.1 ∈ (V[n,z]).sites
  · simp only [basicPortAt,finiteRootedGraphAt,dite_eq_left ha, decide_eq_true_eq,
      finiteCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and]
  · simp only [basicPortAt,finiteRootedGraphAt,dite_eq_right ha,finiteCurrentPorts,
      Finset.mem_filter,Finset.mem_univ,true_and,Bool.false_eq_true,and_false]
    exact iff_false_intro (fun h => ha h.2.1)

theorem measurableSet_rootedFiniteOutward (n : ℕ) (a : State d) :
    MeasurableSet {z : RootedSignedSample b d | ((V[n,z]).exposureBoxOrientation ω[z] (S[n,z])).outward a} := by
  have hA := ((measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.2.1)).comp
    (measurable_basicPortAt (B := B) (b := b) rank hr n a)) (measurableSet_singleton true)
  convert hA using 1
  ext z
  change ((V[n,z]).exposureBoxOrientation ω[z] (S[n,z])).outward a ↔
    (basicPortAt (B := B) rank hr n a z).2.2.2.1 = true
  by_cases ha : a.1 ∈ (V[n,z]).sites
  · simp only [basicPortAt,finiteRootedGraphAt,dite_eq_left ha]
    exact Iff.of_eq (@decide_eq_true_eq (((V[n,z]).exposureBoxOrientation ω[z] (S[n,z])).outward a) _).symm
  · simp only [basicPortAt,finiteRootedGraphAt,dite_eq_right ha,Bool.false_eq_true]
    exact iff_false_intro (fun h => ha h.1.1)

theorem measurable_rootedFiniteEndpoint (n : ℕ) (a : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d =>
      finiteCurrentEndpoint (V[n,z]) ω[z] (K[n,z]) a) := by
  have hcut : Measurable (fun z : RootedSignedSample b d => finiteBoxCut (V[n,z])) := by
    apply measurable_pi_iff.mpr
    intro e
    have hS : MeasurableSet {z : RootedSignedSample b d | ∀ x ∈ e, x ∈ (V[n,z]).sites} :=
      measurable_fst (measurableSet_sampleBox_containsBond (B := B) n e)
    exact (((measurable_pi_apply e).comp measurable_sampleCut).comp measurable_fst).ite hS measurable_const
  exact (measurable_of_countable (Option.map Prod.snd)).comp
    (measurable_namedReturn (measurable_sampleMatching.comp measurable_fst) hcut
      (fun x => measurable_fst (measurableSet_finiteMarkedGridCore (B := B) (b := b)
        lineCap trailCap incompleteCap expansion n x)) measurable_const)

private theorem measurable_rootedEndpointMap (n : ℕ) (a : PhysicalDart d)
    (f : RootedSignedSample b d → PhysicalDart d → ℝ) (hf : ∀ q, Measurable (fun z => f z q)) :
    Measurable (fun z => ((finiteCurrentEndpoint (V[n,z]) ω[z] (K[n,z]) a).map (f z)).getD 0) := by
  have hm : Measurable (fun v : RootedSignedSample b d × Option (PhysicalDart d) =>
      (v.2.map (f v.1)).getD 0) :=
    measurable_from_prod_countable_left (fun q => by
      cases q with
      | none => exact measurable_const
      | some q => exact hf q)
  exact hm.comp (measurable_id.prodMk (measurable_rootedFiniteEndpoint (B := B)
    lineCap trailCap incompleteCap expansion n a))

private theorem measurable_rootedFiniteGrounded (n : ℕ) (u : RootedSignedSample b d → Site d → ℝ)
    (hu : ∀ x, Measurable (fun z => u z x)) (x : Site d) :
    Measurable (fun z => finiteNamedGroundedOperator (V[n,z]) ω[z] (S[n,z]) (K[n,z]) (u z) x) := by
  simp only [finiteNamedGroundedOperator,finiteCurrentPorts,Finset.sum_filter]
  apply Finset.measurable_sum
  intro p _
  have hp := measurableSet_rootedFiniteCurrentPort (B := B) (b := b) lineCap trailCap incompleteCap expansion
    rank hr n (x,p)
  simp only [finiteCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  apply Measurable.ite hp _ measurable_const
  apply measurable_rootedEndpointMap (B := B)
  intro a
  apply (hu x).sub
  cases a with
  | inl q => exact hu q.1
  | inr _ => exact measurable_const

private theorem measurable_rootedFiniteForce (n : ℕ) (i : Fin d) (x : Site d) :
    Measurable (fun z : RootedSignedSample b d =>
      finiteNamedCoordinateForce (V[n,z]) ω[z] (S[n,z]) (K[n,z]) i x) := by
  simp only [finiteNamedCoordinateForce,finiteCurrentPorts,Finset.sum_filter]
  apply Finset.measurable_sum
  intro p _
  have hp := measurableSet_rootedFiniteCurrentPort (B := B) (b := b) lineCap trailCap incompleteCap expansion
    rank hr n (x,p)
  simp only [finiteCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  apply Measurable.ite hp _ measurable_const
  apply measurable_rootedEndpointMap (B := B)
  intro a
  exact measurable_const.ite
    (measurableSet_rootedFiniteOutward (B := B) (b := b) rank hr n (x,p)) measurable_const

theorem measurable_rootedFinitePotential (n : ℕ) (i : Fin d) (N : ℕ)
    (coeff : ℕ → ℝ) (x : Site d) :
    Measurable (fun z : RootedSignedSample b d =>
      finiteNamedPolynomialPotential (V[n,z]) ω[z] (S[n,z]) (K[n,z]) i N coeff x) := by
  have h (k : ℕ) (x : Site d) :
      Measurable (fun z : RootedSignedSample b d =>
        ((finiteNamedGroundedOperator (V[n,z]) ω[z] (S[n,z]) (K[n,z]))^[k]
          (finiteNamedCoordinateForce (V[n,z]) ω[z] (S[n,z]) (K[n,z]) i)) x) := by
    induction k generalizing x with
    | zero => exact measurable_rootedFiniteForce (B := B) lineCap trailCap incompleteCap expansion rank hr n i x
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using
        measurable_rootedFiniteGrounded (B := B) lineCap trailCap incompleteCap expansion rank hr n _ ih x
  unfold finiteNamedPolynomialPotential
  exact Finset.measurable_sum _ (fun k _ => measurable_const.mul (h k x))

theorem measurable_rootedFinitePolynomialAt (n : ℕ) (a : State d) (i : Fin d) (N : ℕ)
    (coeff : ℕ → ℝ) :
    Measurable (rootedFinitePolynomialAt (B := B) (b := b) lineCap trailCap incompleteCap expansion
      rank hr n a i N coeff) := by
  unfold rootedFinitePolynomialAt
  apply Measurable.ite (measurableSet_rootedFiniteCurrentPort _ _ _ _ _ _ _ _) _ measurable_const
  unfold finiteNamedPolynomialCurrent
  apply measurable_rootedEndpointMap (B := B)
  intro q
  have h := measurable_rootedFinitePotential (B := B) (b := b) lineCap trailCap incompleteCap expansion
    rank hr n i N coeff
  cases q with
  | inl q => exact (h q.1).sub (h a.1)
  | inr _ => exact measurable_const.sub (h a.1)

end LorentzMirror.Homogenization
