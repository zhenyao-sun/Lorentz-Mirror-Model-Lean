import LorentzMirror.Homogenization.ZeroCutWitnessClasses

open Filter MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

private theorem fullPathRepresentatives_pattern {R : Type*} [Fintype R]
    (V : CutVolume d) (ω : Environment d) (rank : State d → ℕ)
    (hr : Function.Injective rank) (e : R → V.Jump ω ∅)
    (h : ∀ i j, i ≠ j → e i ≠ e j ∧ e i ≠ V.reverseJump ω ∅ (e j))
    (v : R → Bool) :
    commonSignLaw d {bits | ∀ i, (sharedPhysicalPathSigns V ω rank hr bits).forward (e i) = v i} =
      ((2 : ℝ≥0∞)⁻¹)^Fintype.card R := by
  let r (i : R) := V.reverseJump ω ∅ (e i)
  let f (i : R) := rank (fullJumpTerminalName V ω (e i)) < rank (fullJumpTerminalName V ω (r i))
  let pick (i : R) := if f i then e i else r i
  have hp : Function.Injective pick := by
    intro i j he
    by_contra hn
    obtain ⟨hne,hor⟩ := h i j hn
    have hrev : r i ≠ e j := by
      intro hh
      apply hor
      rw [← hh]
      exact (V.reverseJump_reverseJump ω ∅ (e i)).symm
    have hdiff : r i ≠ r j := fun hh => hne
      ((Function.Involutive.injective (V.reverseJump_reverseJump ω ∅)) hh)
    by_cases hi : f i <;> by_cases hj : f j <;> simp only [pick,hi,hj,ite_true,ite_false] at he
    · exact hne he
    · exact hor he
    · exact hrev he
    · exact hdiff he
  let key : R ↪ State d := ⟨fun i => fullJumpTerminalName V ω (pick i),
    (fullJumpTerminalName_injective V ω).comp hp⟩
  let w (i : R) := if f i then v i else !v i
  have he : {bits | ∀ i, (sharedPhysicalPathSigns V ω rank hr bits).forward (e i) = v i} =
      {bits | ∀ i, bits (key i) = w i} := by
    ext bits
    apply forall_congr'
    intro i
    change (if f i then bits (fullJumpTerminalName V ω (e i))
      else !bits (fullJumpTerminalName V ω (r i))) = v i ↔ bits (key i) = w i
    by_cases hi : f i
    · simp [key,pick,w,hi]
    · simp only [key,Function.Embedding.coeFn_mk,pick,w,ite_eq_right hi]
      cases bits (fullJumpTerminalName V ω (r i)) <;> cases v i <;> decide
  rw [he,commonSignLaw_injective_pattern]

/-- Orientations at any finite collection of observed physical
departures have the exact finite-box and uncut joint pattern law
once the finite directed witnesses separating their path classes fit.
Repeated labels and opposite directions impose their true shared-bit
constraints. The comparison holds for every choice of retained core
and is conditional on the given matching and cut fields. -/
theorem eventually_zeroCut_jointSignPattern {R I : Type*} [Fintype R] [Finite I]
    (ω : Environment d) (boxes : ℕ → Finset (Site d)) (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (rep : R → State d) (hrep : Function.Injective (trajectoryBonds ω ∘ rep))
    (a : I → State d) (which : I → R) (time : I → ℤ) (opposed : I → Bool)
    (ha : ∀ i, a i = if opposed i then
      reverseState (stateAtInt ω (rep (which i)) (time i))
      else stateAtInt ω (rep (which i)) (time i)) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (boxes n) (cuts n)
      ∀ (K : Finset (Site d)) (r : R → V.ActiveDart ω) (j : I → V.Jump ω K),
        (∀ t, finiteDartName V (r t).val = .inl (rep t)) →
        (∀ i, finiteDartName V (j i).val.val = .inl (a i)) →
        ∀ v : I → Bool,
          commonSignLaw d {bits | ∀ i, (V.orientationFromSigns ω K
            (sharedPhysicalPathSigns V ω rank hr bits)).forward (j i) = v i} =
          commonSignLaw d {bits | ∀ i, zeroPathForward rank bits ω (a i) = v i} := by
  let u i := stateAtInt ω (rep (which i)) (time i)
  have hpath (i : I) := eventually_pathEntry_shift ω boxes cuts hex hcuts (rep (which i)) (time i)
  have hrev (i : I) := eventually_pathEntry_reverse ω boxes cuts hex hcuts (u i)
  have hlocal (i : I) := eventual_finiteBoxCut_eq_false boxes cuts hex hcuts (u i)
  filter_upwards [eventually_all.mpr hpath, eventually_all.mpr hrev, eventually_all.mpr hlocal]
    with n hshift hreverse hlocal
  dsimp only
  intro K r j hname hport v
  let V := CutVolume.mk (boxes n) (cuts n)
  let e (t : R) := V.pathEntry ω (r t)
  have hreps (x y : R) (hxy : x ≠ y) : e x ≠ e y ∧ e x ≠ V.reverseJump ω ∅ (e y) := by
    apply pathEntry_distinct_of_trajectory_ne V ω
    rw [hname x,hname y]
    exact fun h => hxy (hrep h)
  have hrel (i : I) : V.pathEntry ω (j i).val =
      if opposed i then V.reverseJump ω ∅ (e (which i)) else e (which i) := by
    cases hi : opposed i with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      have hh := ha i
      simp only [hi,Bool.false_eq_true,ite_false] at hh
      exact hshift i (r (which i)) (j i).val (hname _) (hh ▸ hport i)
    | true =>
      simp only [ite_true]
      have hh := ha i
      simp only [hi,ite_true] at hh
      have hcut : finiteBoxCut V (physicalBond (reverseState (u i))) = false := by
        rw [physicalBond_reverseState]
        exact hlocal i
      let b := (V.alternating ω ∅).cross (j i).val
      have hb : finiteDartName V b.val = .inl (u i) := by
        change finiteDartName V (V.cross (j i).val.val) = _
        rw [finiteDartName_cross_boxCut, hport i, hh]
        change namedCross (finiteBoxCut V) (.inl (reverseState (u i))) = .inl (u i)
        simp only [namedCross,hcut,Bool.false_eq_true,ite_false,reverseState_reverseState]
      rw [hreverse i b (j i).val hb (hh ▸ hport i), hshift i (r (which i)) b (hname _) hb]
  let pattern (w : R → Bool) := fun i : I => if opposed i then !w (which i) else w (which i)
  let finiteBits (bits : State d → Bool) := fun t =>
    (sharedPhysicalPathSigns V ω rank hr bits).forward (e t)
  let uncutBits (bits : State d → Bool) := fun t => zeroPathForward rank bits ω (rep t)
  have hf (bits : State d → Bool) (i : I) :
      (V.orientationFromSigns ω K (sharedPhysicalPathSigns V ω rank hr bits)).forward (j i) =
        pattern (finiteBits bits) i := by
    change (sharedPhysicalPathSigns V ω rank hr bits).forward (V.pathEntry ω (j i).val) = _
    rw [hrel]
    unfold pattern finiteBits
    by_cases hi : opposed i = true
    · simp only [ite_eq_left hi]
      exact (sharedPhysicalPathSigns V ω rank hr bits).opposite_forward _
    · simp only [ite_eq_right hi]
  have hu (bits : State d → Bool) (i : I) :
      zeroPathForward rank bits ω (a i) = pattern (uncutBits bits) i := by
    rw [ha]
    unfold pattern uncutBits
    split
    · rw [zeroPathForward_reverse rank hr,zeroPathForward_shift rank hr]
    · exact zeroPathForward_shift rank hr bits ω _ _
  have hmF : Measurable finiteBits := measurable_pi_iff.mpr fun t => by
    change Measurable (fun bits : State d → Bool => sharedPathForward rank bits
      (fullJumpTerminalName V ω (e t)) (fullJumpTerminalName V ω (V.reverseJump ω ∅ (e t))))
    unfold sharedPathForward
    split
    · exact measurable_pi_apply _
    · exact (measurable_of_countable Bool.not).comp (measurable_pi_apply _)
  have hmU : Measurable uncutBits := measurable_pi_iff.mpr fun t => by
    exact (measurable_zeroPathForward rank hr (rep t)).comp (measurable_const.prodMk measurable_id)
  have hmap : (commonSignLaw d).map finiteBits = (commonSignLaw d).map uncutBits := by
    apply Measure.ext_of_singleton
    intro w
    rw [Measure.map_apply hmF (measurableSet_singleton _),
      Measure.map_apply hmU (measurableSet_singleton _)]
    have hF : finiteBits ⁻¹' {w} = {bits | ∀ t, finiteBits bits t = w t} := by ext b; simp [funext_iff]
    have hU : uncutBits ⁻¹' {w} = {bits | ∀ t, uncutBits bits t = w t} := by ext b; simp [funext_iff]
    rw [hF,hU]
    exact (fullPathRepresentatives_pattern V ω rank hr e hreps w).trans
      (zeroPathForward_pattern rank hr ω rep hrep w).symm
  have hF : {bits | ∀ i, (V.orientationFromSigns ω K
      (sharedPhysicalPathSigns V ω rank hr bits)).forward (j i) = v i} =
      finiteBits ⁻¹' {w | ∀ i, pattern w i = v i} := by ext b; simp [hf]
  have hU : {bits | ∀ i, zeroPathForward rank bits ω (a i) = v i} =
      uncutBits ⁻¹' {w | ∀ i, pattern w i = v i} := by ext b; simp [hu]
  rw [hF,hU,← Measure.map_apply hmF (Set.to_countable _).measurableSet,
    ← Measure.map_apply hmU (Set.to_countable _).measurableSet,hmap]

/-- For the actual zero-cut marked hierarchy, the retained nonreturning
departures have finite-box jump representatives and their joint signs
are exactly the uncut class law in every sufficiently large box. -/
theorem eventually_zeroCutMarkedCore_jointSigns {B b : ℕ} [NeZero B]
    {R I : Type*} [Fintype R] [Finite I]
    (hb : 0 < b) (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (rep : R → State d) (hrep : Function.Injective (trajectoryBonds ω ∘ rep))
    (hray : ∀ t, Nonreturning ω (rep t))
    (a : I → State d) (which : I → R) (time : I → ℤ) (opposed : I → Bool)
    (ha : ∀ i, a i = if opposed i then reverseState (stateAtInt ω (rep (which i)) (time i))
      else stateAtInt ω (rep (which i)) (time i))
    (haRay : ∀ i, Nonreturning ω (a i))
    (haCore : ∀ i, (a i).1 ∈
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (digitRootBox B digits n) (cuts n)
      let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
        (cuts n) n
      ∃ j : I → V.Jump ω K,
        (∀ i, finiteDartName V (j i).val.val = .inl (a i)) ∧
        ∀ v : I → Bool,
          commonSignLaw d {bits | ∀ i, (V.orientationFromSigns ω K
            (sharedPhysicalPathSigns V ω rank hr bits)).forward (j i) = v i} =
          commonSignLaw d {bits | ∀ i, zeroPathForward rank bits ω (a i) = v i} := by
  let box := digitRootBox B digits
  let core n := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
    (cuts n) n
  have hs := eventually_zeroCut_jointSignPattern ω box cuts hex hcuts rank hr rep hrep
    a which time opposed ha
  have hrBox (t : R) := hex (rep t).1
  have haBox (i : I) := hex (a i).1
  have haRet (i : I) : ∀ᶠ n in atTop, (a i).1 ∈ core n :=
    (zeroCutMarkedGridCore_eventually lineCap trailCap incompleteCap expansion mark ω hb digits cuts
      hex hcuts (a i).1).mono fun _ h => h.mpr (haCore i)
  filter_upwards [hs, eventually_all.mpr hrBox, eventually_all.mpr haBox,
    eventually_all.mpr haRet] with n hs hrB haB haK
  let V := CutVolume.mk (box n) (cuts n)
  have active (s : State d) (hs : Nonreturning ω s) :
      Active ω (keptBonds V.sites V.cuts) s :=
    active_of_nonreturning ω (keptBonds_finite _ _) hs
  let r (t : R) : V.ActiveDart ω :=
    let p : V.PortAt := (⟨(rep t).1,hrB t⟩,(rep t).2)
    ⟨.inl p, (V.active_iff_retention ω p).mpr (active (rep t) (hray t))⟩
  have hj (i : I) : ∃ j : V.Jump ω (core n), finiteDartName V j.val.val = .inl (a i) :=
    active_siteJump_name V ω (core n) (a i) (haB i) (haK i) (active (a i) (haRay i))
  choose j hj using hj
  exact ⟨j,hj,hs (core n) r j (fun _ => rfl) hj⟩

/-- No prescribed class representatives are needed to compare a
finite window. They and their directed orbit witnesses are obtained
from its actual uncut trajectories. -/
theorem eventually_zeroCutMarkedCore_allPatterns {B b : ℕ} [NeZero B]
    {I : Type*} [Finite I]
    (hb : 0 < b) (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : I → State d)
    (haRay : ∀ i, Nonreturning ω (a i))
    (haCore : ∀ i, (a i).1 ∈
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (digitRootBox B digits n) (cuts n)
      let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
        (cuts n) n
      ∃ j : I → V.Jump ω K,
        (∀ i, finiteDartName V (j i).val.val = .inl (a i)) ∧
        ∀ v : I → Bool,
          commonSignLaw d {bits | ∀ i, (V.orientationFromSigns ω K
            (sharedPhysicalPathSigns V ω rank hr bits)).forward (j i) = v i} =
          commonSignLaw d {bits | ∀ i, zeroPathForward rank bits ω (a i) = v i} := by
  let f := trajectoryBonds ω ∘ a
  let R := Set.range f
  letI : Fintype R := (Set.finite_range f).fintype
  let which (i : I) : R := ⟨f i, i, rfl⟩
  let represent (t : R) : I := t.property.choose
  let rep (t : R) := a (represent t)
  have hf (t : R) : trajectoryBonds ω (rep t) = t.val := t.property.choose_spec
  have hrp : Function.Injective (trajectoryBonds ω ∘ rep) := by
    intro r s h
    apply Subtype.ext
    exact (hf r).symm.trans (h.trans (hf s))
  have hshift (i : I) : ∃ (n : ℤ) (b : Bool), a i =
      if b then reverseState (stateAtInt ω (rep (which i)) n)
      else stateAtInt ω (rep (which i)) n := by
    have he : trajectoryBonds ω (rep (which i)) = trajectoryBonds ω (a i) := hf _
    obtain ⟨n,hn⟩ := (trajectoryBonds_eq_iff_mem ω _ _).mp he
    rcases physicalBond_eq_iff.mp hn with hh | hh
    · exact ⟨n,false,hh⟩
    · exact ⟨n,true,hh⟩
  choose m b hw using hshift
  exact eventually_zeroCutMarkedCore_jointSigns hb lineCap trailCap incompleteCap expansion
    mark ω digits cuts hex hcuts rank hr rep hrp (fun t => haRay (represent t)) a which m b hw
    haRay haCore

end LorentzMirror.Homogenization
