import LorentzMirror.Homogenization.AnnealedFiniteGridScore
import LorentzMirror.Homogenization.RootedInfiniteScore
import LorentzMirror.Homogenization.RootedScoreDisintegration
import LorentzMirror.Homogenization.BoxRestriction

open MeasureTheory Filter Set
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b B : ℕ} [NeZero B] [NeZero b]

abbrev GridDigitPrefix (b d n : ℕ) := Fin d × Fin n → Fin b

def extendDigitPrefix (n : ℕ) (digits : GridDigitPrefix b d n)
    (j : Fin d) (k : ℕ) : Fin b :=
  if hk : k < n then digits (j,⟨k,hk⟩) else ⟨0,Nat.pos_of_ne_zero (NeZero.ne b)⟩

def readDigitPrefix (n : ℕ) (digits : Fin d × ℕ → Fin b) : GridDigitPrefix b d n :=
  fun a => digits (a.1,a.2.val)

theorem digitAmbientRoot_extendDigitPrefix (n : ℕ) (digits : Fin d × ℕ → Fin b)
    (m : ℕ) (hm : m ≤ n) :
    digitAmbientRoot (extendDigitPrefix n (readDigitPrefix n digits)) m =
      digitAmbientRoot (fun j k => digits (j,k)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext j
    apply Fin.ext
    rw [digitAmbientRoot_succ,digitAmbientRoot_succ,ih (by omega)]
    simp [extendDigitPrefix,readDigitPrefix,show m < n by omega]

theorem digitRootBox_extendDigitPrefix (n : ℕ) (digits : Fin d × ℕ → Fin b) :
    digitRootBox B (extendDigitPrefix n (readDigitPrefix n digits)) n =
      digitRootBox B (fun j k => digits (j,k)) n := by
  unfold digitRootBox
  rw [digitAmbientRoot_extendDigitPrefix n digits n le_rfl]

theorem rootedCorner_extendDigitPrefix (n : ℕ) (digits : Fin d × ℕ → Fin b) (q : Site d) :
    rootedCorner (B := B) (extendDigitPrefix n (readDigitPrefix n digits)) n q =
      rootedCorner (B := B) (fun j k => digits (j,k)) n q := by
  unfold rootedCorner tileOrigin
  rw [digitAmbientRoot_extendDigitPrefix n digits n le_rfl]

/-- The finite cylinder reads the same named graph coordinates
as the infinite cylinder. Ports outside the current box get the
empty default report. -/
noncomputable def finiteGraphCylinder (V : CutVolume d)
    (ports : List (State d)) (o : FiniteObservedGrid V) : List (RootedGraphReadout d) :=
  ports.map fun a =>
    if h : a.1 ∈ V.sites then
      let x : V.sites := ⟨a.1,h⟩
      (V.cut (physicalBond a),o.1 x,o.2.1 x a.2,o.2.2.1 x a.2,o.2.2.2 x a.2)
    else (V.cut (physicalBond a),false,false,false,none)

/-- Restore physical cut flags on a finite footprint. All internal
physical edges can be retained in this finite cut input. -/
def extendCutFootprint (Q : Finset (PhysicalBond d)) (flags : Q → Bool)
    (a : PhysicalBond d) : Bool :=
  if ha : a ∈ Q then flags ⟨a,ha⟩ else false

abbrev FiniteScoreAtom (b d n : ℕ) (Q : Finset (PhysicalBond d)) :=
  GridDigitPrefix b d n × (Q → Bool)


/-- The cut footprint includes all internal bonds of every rooted box,
and the two named source bonds whose genuine-cut flags are tested. -/
noncomputable def jointScoreFootprint (n : ℕ) (a other : State d) : Finset (PhysicalBond d) :=
  insert (physicalBond a) (insert (physicalBond other)
    (Finset.univ.biUnion fun c : GridDigitPrefix b d n =>
      internalBonds (digitRootBox B (extendDigitPrefix n c) n)))

/-- The finite cylinder also reads cut flags on its listed ports,
even when those bonds are exterior to this particular rooted box. -/
noncomputable def jointCylinderScoreFootprint (n : ℕ) (ports : List (State d))
    (a other : State d) : Finset (PhysicalBond d) :=
  jointScoreFootprint (b := b) (B := B) n a other ∪
    (ports.toFinset.image physicalBond)

theorem physicalBond_mem_jointCylinderScoreFootprint (n : ℕ) (ports : List (State d))
    (a other q : State d) (hq : q ∈ ports) :
    physicalBond q ∈ jointCylinderScoreFootprint (b := b) (B := B) n ports a other :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,List.mem_toFinset.mpr hq,rfl⟩)

theorem extendCutFootprint_agrees (Q : Finset (PhysicalBond d))
    (cut : PhysicalBond d → Bool) {e : PhysicalBond d} (he : e ∈ Q) :
    extendCutFootprint Q (Q.restrict cut) e = cut e := by
  simp [extendCutFootprint,he]

/-- Cutting the boundary erases all dependence of physical crosses
on flags outside a footprint that contains the internal bonds. -/
theorem namedCross_finiteBoxCut_extendCutFootprint (box : Finset (Site d))
    (Q : Finset (PhysicalBond d)) (hQ : internalBonds box ⊆ Q) (cut : PhysicalBond d → Bool) :
    namedCross (finiteBoxCut (CutVolume.mk box (extendCutFootprint Q (Q.restrict cut)))) =
      namedCross (finiteBoxCut (CutVolume.mk box cut)) := by
  funext a
  cases a with
  | inr a => rfl
  | inl a =>
    have he :
        finiteBoxCut (CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))) (physicalBond a) =
          finiteBoxCut (CutVolume.mk box cut) (physicalBond a) := by
      change (if ∀ x ∈ physicalBond a, x ∈ box then
        extendCutFootprint Q (Q.restrict cut) (physicalBond a) else true) =
          (if ∀ x ∈ physicalBond a, x ∈ box then cut (physicalBond a) else true)
      by_cases h : ∀ x ∈ physicalBond a, x ∈ box
      · simp only [if_pos h]
        exact extendCutFootprint_agrees Q cut (hQ ((physicalBond_mem_internalBonds box a).mpr
          ⟨h _ (Sym2.mem_mk_left _ _),h _ (Sym2.mem_mk_right _ _)⟩))
      · simp [h]
    simp only [namedCross,he]

/-- Corresponding darts have identical full named traces after cut
localization, for every fixed finite retained core. -/
theorem finiteTrace_extendCutFootprint (box : Finset (Site d)) (Q : Finset (PhysicalBond d))
    (hQ : internalBonds box ⊆ Q) (cut : PhysicalBond d → Bool) (ω : Environment d)
    (core : Finset (Site d)) (n : ℕ)
    (x : (CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))).ActiveDart ω)
    (y : (CutVolume.mk box cut).ActiveDart ω)
    (hxy : finiteDartName _ x.val = finiteDartName _ y.val) :
    finiteDartName _ ((((CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))).alternating ω
      core).step^[n]) x).val =
    finiteDartName _ ((((CutVolume.mk box cut).alternating ω core).step^[n]) y).val := by
  rw [finiteDartName_iterate_boxCut,finiteDartName_iterate_boxCut,
    hxy]
  unfold namedStep
  rw [namedCross_finiteBoxCut_extendCutFootprint box Q hQ cut]

theorem keptBonds_extendCutFootprint (box : Finset (Site d)) (Q : Finset (PhysicalBond d))
    (hQ : internalBonds box ⊆ Q) (cut : PhysicalBond d → Bool) :
    keptBonds box (cutSet (extendCutFootprint Q (Q.restrict cut))) = keptBonds box (cutSet cut) := by
  ext e
  constructor <;> rintro ⟨⟨a,rfl⟩,hcut,hsite⟩
  · refine ⟨⟨a,rfl⟩,?_,hsite⟩
    have he := hQ ((physicalBond_mem_internalBonds box a).mpr
      ⟨hsite _ (Sym2.mem_mk_left _ _),hsite _ (Sym2.mem_mk_right _ _)⟩)
    simpa only [cutSet,mem_ofPred_eq,extendCutFootprint_agrees Q cut he] using hcut
  · refine ⟨⟨a,rfl⟩,?_,hsite⟩
    have he := hQ ((physicalBond_mem_internalBonds box a).mpr
      ⟨hsite _ (Sym2.mem_mk_left _ _),hsite _ (Sym2.mem_mk_right _ _)⟩)
    simpa only [cutSet,mem_ofPred_eq,extendCutFootprint_agrees Q cut he] using hcut

theorem internalBonds_subset_jointScoreFootprint (n : ℕ) (a other : State d)
    (c : GridDigitPrefix b d n) :
    internalBonds (digitRootBox B (extendDigitPrefix n c) n) ⊆
      jointScoreFootprint (b := b) (B := B) n a other := by
  intro e he
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,he⟩))


/-- Restricting the cut field to the score's finite footprint preserves
the actual retained mask. Both the frontier and complete-line tests use
exactly the same kept bonds. -/
theorem finiteMarkedGridCore_extendCutFootprint
    (lineCap trailCap incompleteCap expansion : ℝ) (mark : Site d → Bool) (ω : Environment d)
    (digits : Fin d → ℕ → Fin b) (n : ℕ) (Q : Finset (PhysicalBond d))
    (hQ : internalBonds (digitRootBox B digits n) ⊆ Q) (cut : PhysicalBond d → Bool) :
    finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
      (extendCutFootprint Q (Q.restrict cut)) n =
    finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n := by
  let c := extendCutFootprint Q (Q.restrict cut)
  let box := digitRootBox B digits n
  let V₁ : CutVolume d := ⟨box,c⟩
  let V₂ : CutVolume d := ⟨box,cut⟩
  have hK : keptBonds V₁.sites V₁.cuts = keptBonds V₂.sites V₂.cuts :=
    keptBonds_extendCutFootprint box Q hQ cut
  let base (u : PhysicalBond d → Bool) :=
    finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits u n
  have hbase : base c = base cut := by
    funext q
    unfold base finiteMarkedGridBase
    change MarkedCellGood _ _ _ _ _ _ _ _ (Active ω (keptBonds V₁.sites V₁.cuts)) =
      MarkedCellGood _ _ _ _ _ _ _ _ (Active ω (keptBonds V₂.sites V₂.cuts))
    rw [hK]
  let corners (u : PhysicalBond d → Bool) := rootedRetainedGridCorners (B := B) digits n (base u)
  let hc (u : PhysicalBond d → Bool) := rootedRetainedGridCorners_subset (B := B) digits n (base u)
  ext x
  change x ∈ V₁.retainedCore ω mark (corners c) (hc c) ↔ x ∈ V₂.retainedCore ω mark (corners cut) (hc cut)
  rw [mem_retainedCore_of_uniqueCell V₁ ω mark _ (hc c) _ x
    (rootedRetainedGridCorners_unique (B := B) digits n (base c) x),
    mem_retainedCore_of_uniqueCell V₂ ω mark _ (hc cut) _ x
      (rootedRetainedGridCorners_unique (B := B) digits n (base cut) x),hK]
  rw [hbase]

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
  (hr : Function.Injective rank)
  (ports : List (State d)) (C : Set (List (RootedGraphReadout d)))
  (a other : State d) (hne : a ≠ other) (f : State d → ℂ)
  (depth : ℕ)
  (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)


def volumeOnAtom (n : ℕ) (Q : Finset (PhysicalBond d))
    (atom : FiniteScoreAtom b d n Q) : CutVolume d :=
  CutVolume.mk (digitRootBox B (extendDigitPrefix n atom.1) n) (extendCutFootprint Q atom.2)

private noncomputable def scoreAtFiniteProfile (n : ℕ) (Q : Finset (PhysicalBond d))
    (atom : FiniteScoreAtom b d n Q)
    (profile : FairProfile (volumeOnAtom (B := B) n Q atom).sites
      (volumeOnAtom (B := B) n Q atom).cuts) : ℝ :=
  let digits := extendDigitPrefix n atom.1
  let cut := extendCutFootprint Q atom.2
  let V := volumeOnAtom (B := B) n Q atom
  let K := retainedGridReportCore (B := B) digits n lineCap trailCap incompleteCap expansion cut
  let L (o : FiniteObservedGrid V) := finiteGraphCylinder V ports o ∈ C ∧
    cut (physicalBond a) = true ∧ cut (physicalBond other) = true
  let test (o : Option (FiniteObservedGrid V)) (path : List (Option (PhysicalDart d))) :=
    g ((o.map (finiteGraphCylinder V ports)).getD []) (some (.inr a) :: path)
  finiteGridVarianceScore (namedFiniteVariancePlan (selectCore := K) L a other hne f depth test)
    profile

/-- The actual physical finite score conditioned on a finite digit and
cut atom, with localization and test readouts on the given named
graph cylinder. -/
noncomputable def finiteScoreOnAtom (n : ℕ) (Q : Finset (PhysicalBond d))
    (atom : FiniteScoreAtom b d n Q)
    (z : (Site d → Bool × Matching d) × (State d → Bool)) : ℝ :=
  scoreAtFiniteProfile (B := B) lineCap trailCap incompleteCap expansion ports C a other
    hne f depth g n Q atom (sharedFairProfile (volumeOnAtom (B := B) n Q atom) rank hr z)

theorem finiteScoreOnAtom_integral_le (n : ℕ) (Q : Finset (PhysicalBond d))
    (atom : FiniteScoreAtom b d n Q) (p : ℝ) :
    (∫ z, finiteScoreOnAtom (B := B) lineCap trailCap incompleteCap expansion rank hr
      ports C a other hne f depth g n Q atom z ∂(markedEnvironmentLaw d p).prod (commonSignLaw d)) ≤ 0 := by
  unfold finiteScoreOnAtom scoreAtFiniteProfile volumeOnAtom
  exact retainedGrid_namedLocalizedScore_le (B := B) (extendDigitPrefix n atom.1)
    n lineCap trailCap incompleteCap expansion (extendCutFootprint Q atom.2) p rank hr a other hne f depth _ _

private theorem measurable_readDigitPrefix (n : ℕ) :
    Measurable (readDigitPrefix (b := b) (d := d) n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i.1,i.2.val)

def restrictScoreAtoms (n : ℕ) (Q : Finset (PhysicalBond d))
    (z : ScoreRootCut b d) : FiniteScoreAtom b d n Q :=
  (readDigitPrefix n z.1, Q.restrict z.2)

private theorem measurable_restrictScoreAtoms (n : ℕ) (Q : Finset (PhysicalBond d)) :
    Measurable (restrictScoreAtoms (b := b) n Q) :=
  ((measurable_readDigitPrefix n).comp measurable_fst).prodMk
    ((show Measurable (fun z : PhysicalBond d → Bool => Q.restrict z) by fun_prop).comp measurable_snd)

/-- The finite scalar with its prescribed cylinder is jointly measurable
in the actual digit, marked field, finite cut observations and signs. -/
theorem measurable_finiteScoreOnAtom_joint (n : ℕ) (Q : Finset (PhysicalBond d)) :
    Measurable (fun z : FiniteScoreAtom b d n Q ×
      ((Site d → Bool × Matching d) × (State d → Bool)) =>
      finiteScoreOnAtom (B := B) lineCap trailCap incompleteCap expansion rank hr
        ports C a other hne f depth g n Q z.1 z.2) := by
  apply measurable_from_prod_countable_right
  intro atom
  exact (measurable_of_countable (scoreAtFiniteProfile (B := B) lineCap trailCap incompleteCap
    expansion ports C a other hne f depth g n Q atom)).comp
      (measurable_sharedFairProfile (volumeOnAtom (B := B) n Q atom) rank hr)

set_option maxHeartbeats 1000000 in
/-- The physical finite localized inequality remains valid after the
joint averaging over rooted digits and cut flags on the finite
footprint, as well as the marked field and signs. -/
theorem jointFiniteScore_integral_le (n : ℕ) (Q : Finset (PhysicalBond d)) (p : ℝ) (rate : I) :
    let μ := (gridDigitLaw b d).prod (latticeCutLaw d rate)
    let ν := (markedEnvironmentLaw d p).prod (commonSignLaw d)
    (∫ z, finiteScoreOnAtom (B := B) lineCap trailCap incompleteCap expansion rank hr
      ports C a other hne f depth g n Q (restrictScoreAtoms n Q z.1) z.2 ∂μ.prod ν) ≤ 0 := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  intro μ ν
  let M := ((Site d → Bool × Matching d) × (State d → Bool))
  let φ (w : ScoreRootCut b d × M) : FiniteScoreAtom b d n Q × M :=
    (restrictScoreAtoms n Q w.1,w.2)
  let G (z : FiniteScoreAtom b d n Q × M) :=
    finiteScoreOnAtom (B := B) lineCap trailCap incompleteCap expansion rank hr
      ports C a other hne f depth g n Q z.1 z.2
  let F := G ∘ φ
  have hkey : Measurable φ :=
    ((measurable_restrictScoreAtoms (b := b) n Q).comp measurable_fst).prodMk measurable_snd
  have hG : Measurable G :=
    measurable_finiteScoreOnAtom_joint (B := B) (b := b) lineCap trailCap
      incompleteCap expansion rank hr ports C a other hne f depth g n Q
  have hF : Measurable F := hG.comp hkey
  let T := Σ atom : FiniteScoreAtom b d n Q, FairProfile (volumeOnAtom (B := B) n Q atom).sites
    (volumeOnAtom (B := B) n Q atom).cuts
  let K (t : T) := ‖scoreAtFiniteProfile (B := B) lineCap trailCap incompleteCap expansion
    ports C a other hne f depth g n Q t.1 t.2‖
  have hfinite : (Set.range K).Finite := Set.finite_range K
  obtain ⟨R,hR⟩ := hfinite.bddAbove
  have hBound (z : ScoreRootCut b d × ((Site d → Bool × Matching d) × (State d → Bool))) : ‖F z‖ ≤ R :=
    hR ⟨⟨restrictScoreAtoms n Q z.1,
      sharedFairProfile (volumeOnAtom (B := B) n Q (restrictScoreAtoms n Q z.1)) rank hr z.2⟩,rfl⟩
  have hI : Integrable F (μ.prod ν) :=
    Integrable.mono' (integrable_const R) hF.aestronglyMeasurable (ae_of_all _ hBound)
  change (∫ z, F z ∂μ.prod ν) ≤ 0
  rw [integral_prod F hI]
  exact integral_nonpos fun rootCut =>
    finiteScoreOnAtom_integral_le (B := B) lineCap trailCap incompleteCap expansion rank hr
      ports C a other hne f depth g n Q (restrictScoreAtoms n Q rootCut) p


noncomputable def finiteCanonicalScoreAtProfile
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (n : ℕ) (Q : Finset (PhysicalBond d)) (atom : FiniteScoreAtom b d n Q)
    (w : FairProfile (volumeOnAtom (B := B) n Q atom).sites
      (volumeOnAtom (B := B) n Q atom).cuts)
    (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d)) : ℝ :=
  let digits := extendDigitPrefix n atom.1
  let cut := extendCutFootprint Q atom.2
  let V := volumeOnAtom (B := B) n Q atom
  let K := retainedGridReportCore (B := B) digits n lineCap trailCap incompleteCap expansion cut
  let L (o : FiniteObservedGrid V) := finiteGraphCylinder V ports o ∈ C ∧
    cut (physicalBond a) = true ∧ cut (physicalBond other) = true
  let test (o : Option (FiniteObservedGrid V)) (path : List (Option (PhysicalDart d))) :=
    g ((o.map (finiteGraphCylinder V ports)).getD []) (some (.inr a) :: path)
  finiteCanonicalScoreWith (selectCore := K) readout L a other f depth test w coins

/-- The physical scalar in a finite root/cut atom, evaluated on the
actual marked field, signs and independent walk tapes. -/
noncomputable def finiteCanonicalScoreOnAtom
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (n : ℕ) (Q : Finset (PhysicalBond d)) (atom : FiniteScoreAtom b d n Q)
    (z : ScoreMarksSignsTape d) : ℝ :=
  finiteCanonicalScoreAtProfile (B := B) lineCap trailCap incompleteCap expansion ports C a other f depth g
    readout n Q atom (sharedFairProfile (volumeOnAtom (B := B) n Q atom) rank hr z.1) z.2

theorem finiteScoreOnAtom_ae_eq_canonical
    (n : ℕ) (Q : Finset (PhysicalBond d)) (atom : FiniteScoreAtom b d n Q) (p : ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    ∀ᵐ z ∂(markedEnvironmentLaw d p).prod (commonSignLaw d),
      finiteScoreOnAtom (B := B) lineCap trailCap incompleteCap expansion rank hr
        ports C a other hne f depth g n Q atom z =
      ∫ tapes, finiteCanonicalScoreOnAtom (B := B) lineCap trailCap incompleteCap expansion
        rank hr ports C a other f depth g chartExitPayoff n Q atom (z,tapes)
        ∂(walkCoinLaw d).prod (walkCoinLaw d) := by
  let V := volumeOnAtom (B := B) n Q atom
  have hAtom : ∀ᵐ w ∂fairProfileLaw V.sites V.cuts p, fairProfileLaw V.sites V.cuts p {w} ≠ 0 :=
    ae_iff_of_countable.mpr fun _ hw => hw
  rw [← sharedFairProfile_map V rank hr p] at hAtom
  filter_upwards [ae_of_ae_map (measurable_sharedFairProfile V rank hr).aemeasurable hAtom] with z hz
  have hz' : fairProfileLaw V.sites V.cuts p {sharedFairProfile V rank hr z} ≠ 0 := by
    rwa [sharedFairProfile_map V rank hr p] at hz
  unfold finiteScoreOnAtom scoreAtFiniteProfile finiteCanonicalScoreOnAtom finiteCanonicalScoreAtProfile
  exact namedFiniteVariancePlan_eq_canonicalScore_of_atom (V := V) _ _ _ hne f depth _
    (fun w x hx => retainedGridReportCore_marked _ _ _ _ _ _ _ _ _ x hx)
    (sharedFairProfile V rank hr z) p hz' hR hf

set_option maxHeartbeats 350000 in
private theorem measurable_finiteCanonicalScoreOnAtom_joint
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (hread : ∀ A a f, Measurable (readout A a f)) (n : ℕ) (Q : Finset (PhysicalBond d)) :
    Measurable (fun z : FiniteScoreAtom b d n Q × ScoreMarksSignsTape d =>
      finiteCanonicalScoreOnAtom (B := B) lineCap trailCap incompleteCap expansion rank hr
        ports C a other f depth g readout n Q z.1 z.2) := by
  apply measurable_from_prod_countable_right
  intro atom
  let V := volumeOnAtom (B := B) n Q atom
  let G := finiteCanonicalScoreAtProfile (B := B) lineCap trailCap incompleteCap
    expansion ports C a other f depth g readout n Q atom
  have hG (w : FairProfile V.sites V.cuts) : Measurable (G w) := by
    unfold G finiteCanonicalScoreAtProfile
    exact measurable_finiteCanonicalScoreWith_coins readout hread _ _ _ _ _ _ w
  have hF : Measurable (Function.uncurry G) :=
    measurable_from_prod_countable_right hG
  unfold finiteCanonicalScoreOnAtom
  exact hF.comp (((measurable_sharedFairProfile V rank hr).comp measurable_fst).prodMk measurable_snd)

def jointFiniteScoreInput (n : ℕ) (Q : Finset (PhysicalBond d))
    (z : JointScoreSample b d) : FiniteScoreAtom b d n Q × ScoreMarksSignsTape d :=
  (restrictScoreAtoms n Q (z.1.1,z.1.2.2),((z.1.2.1,z.2.1),z.2.2))

private theorem measurable_jointFiniteScoreInput (n : ℕ) (Q : Finset (PhysicalBond d)) :
    Measurable (jointFiniteScoreInput (b := b) n Q) := by
  unfold jointFiniteScoreInput
  exact (((measurable_restrictScoreAtoms n Q).comp
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
    (((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))

/-- The physical two-tape scalar under the rooted common law uses the
finite digit and cut atom on the same sample. -/
noncomputable def jointFiniteCanonicalScore
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (n : ℕ) (Q : Finset (PhysicalBond d)) : JointScoreSample b d → ℝ :=
  Function.uncurry (finiteCanonicalScoreOnAtom (B := B) lineCap trailCap incompleteCap expansion
    rank hr ports C a other f depth g readout n Q) ∘ jointFiniteScoreInput n Q

set_option maxHeartbeats 350000 in
theorem measurable_jointFiniteCanonicalScore
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (hread : ∀ A a f, Measurable (readout A a f)) (n : ℕ) (Q : Finset (PhysicalBond d)) :
    Measurable (jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap
      expansion rank hr ports C a other f depth g readout n Q) := by
  unfold jointFiniteCanonicalScore
  exact (measurable_finiteCanonicalScoreOnAtom_joint (B := B) (b := b) lineCap trailCap
    incompleteCap expansion rank hr ports C a other f depth g readout hread n Q).comp
      (measurable_jointFiniteScoreInput n Q)

theorem abs_jointFiniteCanonicalScore_le
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) (hg : ∀ c p, ‖g c p‖ ≤ R)
    (hread : ∀ A a coins, ‖readout A a f coins‖ ≤ R)
    (n : ℕ) (Q : Finset (PhysicalBond d)) (z : JointScoreSample b d) :
    |jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion
      rank hr ports C a other f depth g readout n Q z| ≤ 7 * R^2 := by
  unfold jointFiniteCanonicalScore Function.comp Function.uncurry
    finiteCanonicalScoreOnAtom finiteCanonicalScoreAtProfile
  exact abs_finiteCanonicalScoreWith_le readout _ a other f depth _ hR hf
    (fun _ _ => hg _ _) hread _ _

set_option maxHeartbeats 420000 in
include hne in
/-- The untruncated canonical two-walk score obeys the actual finite
annealed inequality in its full rooted common product law. -/
theorem jointFiniteCanonicalScore_integral_on_digits_le (D : Set (Fin d × ℕ → Fin b))
    (hD : MeasurableSet D) (n : ℕ) (Q : Finset (PhysicalBond d))
    (p : ℝ) (rate : I) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x, ‖f x‖ ≤ R) (hg : ∀ c p, ‖g c p‖ ≤ R) :
    (∫ z in {z : JointScoreSample b d | z.1.1 ∈ D}, jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap
      expansion rank hr ports C a other f depth g chartExitPayoff n Q z
      ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) ≤ 0 := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (scoreCoinLaw d) := by unfold scoreCoinLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let F := jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap
    expansion rank hr ports C a other f depth g chartExitPayoff n Q
  have hF : Measurable F := measurable_jointFiniteCanonicalScore (B := B)
    lineCap trailCap incompleteCap expansion rank hr ports C a other f depth g chartExitPayoff
    measurable_chartExitPayoff n Q
  have hInt : Integrable F (((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod
      (scoreCoinLaw d)) := Integrable.of_bound hF.aestronglyMeasurable _
    (ae_of_all _ fun z => abs_jointFiniteCanonicalScore_le (B := B)
      lineCap trailCap incompleteCap expansion rank hr ports C a other f depth g chartExitPayoff
      hR hf hg (fun A a coins => chartExitPayoff_norm_le A a f hR hf coins) n Q z)
  let A : Set (JointScoreSample b d) := {z | z.1.1 ∈ D}
  have hA : MeasurableSet A := (measurable_fst.comp measurable_fst) hD
  change (∫ z in A, F z ∂_) ≤ 0
  rw [← integral_indicator hA, integral_jointScoreSample p rate (A.indicator F)
    (hInt.indicator hA)]
  apply integral_nonpos
  intro rootCut
  by_cases hd : rootCut.1 ∈ D
  · have he (zs : ScoreMarksSignsTape d) :
        A.indicator F (joinScoreSample (rootCut,zs)) =
          F (joinScoreSample (rootCut,zs)) :=
      Set.indicator_of_mem (show joinScoreSample (rootCut,zs) ∈ A from hd) _
    simp_rw [he]
    calc
      _ = ∫ z, finiteScoreOnAtom (B := B) lineCap trailCap incompleteCap expansion rank hr
        ports C a other hne f depth g n Q (restrictScoreAtoms n Q rootCut) z
        ∂(markedEnvironmentLaw d p).prod (commonSignLaw d) := by
          apply integral_congr_ae
          filter_upwards [finiteScoreOnAtom_ae_eq_canonical (B := B) lineCap trailCap incompleteCap expansion
            rank hr ports C a other hne f depth g n Q (restrictScoreAtoms n Q rootCut) p hR hf] with z hz
          exact hz.symm
      _ ≤ 0 := finiteScoreOnAtom_integral_le (B := B) lineCap trailCap incompleteCap expansion
        rank hr ports C a other hne f depth g n Q (restrictScoreAtoms n Q rootCut) p

  · have he (zs : ScoreMarksSignsTape d) :
        A.indicator F (joinScoreSample (rootCut,zs)) = 0 :=
      Set.indicator_of_notMem (show joinScoreSample (rootCut,zs) ∉ A from hd) _
    simp_rw [he, integral_zero]
    exact le_rfl

set_option maxHeartbeats 420000 in
include hne in
/-- The untruncated canonical two-walk score obeys the actual finite
annealed inequality in its full rooted common product law. -/
theorem jointFiniteCanonicalScore_integral_le (n : ℕ) (Q : Finset (PhysicalBond d))
    (p : ℝ) (rate : I) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x, ‖f x‖ ≤ R) (hg : ∀ c p, ‖g c p‖ ≤ R) :
    (∫ z, jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap
      expansion rank hr ports C a other f depth g chartExitPayoff n Q z
      ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) ≤ 0 := by
  simpa using jointFiniteCanonicalScore_integral_on_digits_le (B := B) lineCap trailCap
    incompleteCap expansion rank hr ports C a other hne f depth g Set.univ
    MeasurableSet.univ n Q p rate hR hf hg

end LorentzMirror.Homogenization
