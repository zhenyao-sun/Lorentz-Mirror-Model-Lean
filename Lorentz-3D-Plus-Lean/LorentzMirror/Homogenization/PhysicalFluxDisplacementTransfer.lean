import LorentzMirror.Homogenization.RootedPhysicalFluxIdentity
import LorentzMirror.Homogenization.PhysicalCurrentIncidence
import LorentzMirror.Moments.PhysicalJumpDisplacement
import LorentzMirror.Homogenization.CellRootNormalization

open MeasureTheory Filter LorentzMirror.Retention
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Actual finite signed arrows stabilize at their exact infinite
midpoint displacement, on both the source and core departure slots. -/
theorem ae_rootedFlux_displacement_eventually (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∀ (P : RootedFluxPairing (B := B) L M K h rank z)
        (a : RootedFluxArrow (B := B) L M K h rank z),
        ∀ᶠ n : ℕ in atTop,
          let V := rootedCurrentVolume (B := B) n z
          let ω := sampleMatching z.1
          let C := rootedCurrentCore (B := B) L M K h n z
          let O := V.orientationFromSigns ω C (rootedCurrentSigns (B := B) rank hr n z)
          ∃ e : V.Arrow ω C O, finiteDartName V e.val.val.val = a.val.val ∧
            ∀ i, V.displacement ω C O i e = P.displacement i a := by
  haveI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hprod : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)) :=
    measurePreserving_fst
  filter_upwards [ae_rootedFluxDart_finite_iff (B := B) L M K h rank hr hb p rate hpos,
    hprod.quasiMeasurePreserving.ae (rootedNamedReturn_eventually_joint_ae (B := B) L M K h hb p rate hpos)]
    with z hfin hret
  intro P a
  have hvalid : NamedPathActive (sampleMatching z.1) (sampleCut z.1) (a.val.val) := by
    cases he : a.val.val with
    | inl t =>
      have ha := a.val.property
      rw [he] at ha
      exact ha.2
    | inr t =>
      have ha := a.val.property
      rw [he] at ha
      exact ha
  have hstop : namedTurn (sampleMatching z.1)
      (rootedInfiniteCore (B := B) L M K h z) (a.val.val) = a.val.val :=
    (P.namedArrow a).property.2.2.1
  filter_upwards [hfin (a.val.val),hret (a.val.val) hvalid hstop] with n hn he
  let V := rootedCurrentVolume (B := B) n z
  let ω := sampleMatching z.1
  let C := rootedCurrentCore (B := B) L M K h n z
  let O := V.orientationFromSigns ω C (rootedCurrentSigns (B := B) rank hr n z)
  obtain ⟨e,ha⟩ := hn.1.mpr a.val.property
  let e' : V.Arrow ω C O := ⟨e,(hn.2 e ha).mpr a.property⟩
  have hrev : finiteDartName V (V.reverseJump ω C e).val.val = P.inDart a := by
    have hEnd := namedCurrentEndpoint_of_jump V ω C e
    change (rootedFiniteNamedReturn (B := B) L M K h n (finiteDartName V e.val.val) z.1).map Prod.snd = _ at hEnd
    rw [ha,he,P.ret a.val] at hEnd
    exact (Option.some.inj hEnd).symm
  refine ⟨e',ha,?_⟩
  intro i
  rw [finiteDisplacement_eq_named]
  change rootedDartPosition (finiteDartName V (V.reverseJump ω C e).val.val) i -
    rootedDartPosition (finiteDartName V e.val.val) i = _
  rw [ha,hrev]
  unfold RootedFluxPairing.displacement
  change _ = RootedFluxPairing.vertexPosition (namedCurrentVertex (P.inDart a)) i -
    RootedFluxPairing.vertexPosition (namedCurrentVertex (a.val.val)) i
  simp only [RootedFluxPairing.vertexPosition_namedCurrentVertex]


/-- Original finite arrow moment restricted to one named slot. An
absent slot contributes zero. -/
noncomputable def finiteFluxSlotMoment (V : CutVolume d) (ω : Environment d) (C : Finset (Site d))
    (O : V.Orientation ω C) (a : PhysicalDart d) (i : Fin d) (r : ℕ) : ℝ :=
  ∑ e : V.Arrow ω C O, if finiteDartName V e.val.val.val = a
    then |V.displacement ω C O i e|^r else 0

/-- Sampling one translated name per cell costs at most the sum of
the actual finite moments before the volume normalization. -/
theorem finiteFluxSlotMoment_sum_le {Q : Type*} [Fintype Q]
    (V : CutVolume d) (ω : Environment d) (C : Finset (Site d)) (O : V.Orientation ω C)
    (name : Q → PhysicalDart d) (hn : Function.Injective name) (i : Fin d) (r : ℕ) :
    (∑ q, finiteFluxSlotMoment V ω C O (name q) i r) ≤
      2^r * ∑ e : V.Arrow ω C O, ((V.jumpSiteDiameter ω C e.val + 1 : ℕ) : ℝ)^r := by
  unfold finiteFluxSlotMoment
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun e _ => ?_).trans (V.sum_displacement_pow_le_jumpMoment ω C O i r)
  by_cases he : ∃ q, finiteDartName V e.val.val.val = name q
  · obtain ⟨q,hq⟩ := he
    rw [Finset.sum_eq_single q]
    · simp [hq]
    · intro q' _ hne
      exact if_neg fun h => hne (hn (h.symm.trans hq))
    · simp
  · have hh (q : Q) : finiteDartName V e.val.val.val ≠ name q := fun h => he ⟨q,h⟩
    simp only [hh,if_false,Finset.sum_const_zero]
    positivity



theorem finiteFluxSlotMoment_at_arrow (V : CutVolume d) (ω : Environment d) (C : Finset (Site d))
    (O : V.Orientation ω C) (e : V.Arrow ω C O) (i : Fin d) (r : ℕ) :
    finiteFluxSlotMoment V ω C O (finiteDartName V e.val.val.val) i r =
      |V.displacement ω C O i e|^r := by
  unfold finiteFluxSlotMoment
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hne
    apply if_neg
    intro h
    exact hne (Subtype.ext (Subtype.ext (Subtype.ext (finiteDartName_injective V h))))
  · simp

/-- The sampled finite slot moment stabilizes to the exact power of
the infinite displacement on every genuine named arrow. -/
theorem ae_rootedFlux_slotMoment_eventually (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∀ (P : RootedFluxPairing (B := B) L M K h rank z)
        (a : RootedFluxArrow (B := B) L M K h rank z),
        ∀ᶠ n : ℕ in atTop,
          let V := rootedCurrentVolume (B := B) n z
          let ω := sampleMatching z.1
          let C := rootedCurrentCore (B := B) L M K h n z
          let O := V.orientationFromSigns ω C (rootedCurrentSigns (B := B) rank hr n z)
          ∀ i r, finiteFluxSlotMoment V ω C O a.val.val i r = |P.displacement i a|^r := by
  filter_upwards [ae_rootedFlux_displacement_eventually (B := B) L M K h rank hr hb p rate hpos]
    with z hz
  intro P a
  filter_upwards [hz P a] with n ⟨e,hname,hdisp⟩
  dsimp only
  intro i r
  rw [← hname,finiteFluxSlotMoment_at_arrow,hdisp]

/-- Exact base-cell normalization of the finite displacement moment
bound. This includes labelled terminal half-slots at a fixed offset. -/
theorem finiteFluxSlotMoment_ambient_average_le {m : ℕ} (hB : 0 < B) (hm : 0 < m)
    (V : CutVolume d) (hV : V.sites = cube d (B*m))
    (ω : Environment d) (C : Finset (Site d)) (O : V.Orientation ω C)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) :
    (∑ c : AmbientCell d m, finiteFluxSlotMoment V ω C O (shiftPhysicalDart (ambientCellCorner B c) a) i r) /
      Fintype.card (AmbientCell d m) ≤
      ((B : ℝ)^d * 2^r) *
        ((∑ e : V.Arrow ω C O, ((V.jumpSiteDiameter ω C e.val + 1 : ℕ) : ℝ)^r) / V.sites.card) := by
  let name (c : AmbientCell d m) := shiftPhysicalDart (ambientCellCorner B c) a
  have hn : Function.Injective name := by
    intro c c' he
    cases a with
    | inl t =>
      have h := congrArg Prod.fst (Sum.inl.inj he)
      exact ambientCellOffset_injective hB t.1 h
    | inr t =>
      have h := congrArg Prod.fst (Sum.inr.inj he)
      exact ambientCellOffset_injective hB t.1 h
  have hcard : (Fintype.card (AmbientCell d m) : ℝ) ≠ 0 := by
    have hc : Fintype.card (AmbientCell d m) = m^d := by simp [AmbientCell]
    rw [hc]
    positivity
  have hratio : ((V.sites.card : ℕ) : ℝ) /
      Fintype.card (AmbientCell d m) = (B : ℝ)^d := by
    rw [hV]
    exact ambientCell_volume_ratio B m hm
  have hvol : (V.sites.card : ℝ) ≠ 0 := by
    have hmul := (div_eq_iff hcard).mp hratio
    rw [hmul]
    positivity
  refine (div_le_div_of_nonneg_right (finiteFluxSlotMoment_sum_le V ω C O name hn i r)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [← hratio]
  field_simp

end LorentzMirror.Homogenization
