import LorentzMirror.Homogenization.SpatialAnchorRouteExclusive
import LorentzMirror.Homogenization.SpatialCappedAnchorIntegral
import LorentzMirror.Homogenization.ObservedDeparturePartition

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- For a letter of a prescribed capped word, read its geometry event
and the outgoing flag at its first physical end. This is one of the
same departure partitions used to test the shared gradient field. -/
noncomputable def cappedAnchorLetterPartition (L M K h : ℝ) (q : Site d) (i : Fin d)
    (J : ℕ) (word : OriginalRouteWord d) (a : OriginalRouteLetter d) :
    DeparturePartition b d Unit (Bool × Bool) where
  probe := fun _ => a.firstPort (gridCellCorner B q)
  read := fun z flags => (decide (cappedOriginalAnchorWord (B := B) L M K h q i J z = some word),flags ())
  measurable_read := by
    let E : Set (AnchorGeometrySample b d) :=
      {z | cappedOriginalAnchorWord (B := B) L M K h q i J z = some word}
    have hE : MeasurableSet E :=
      measurableSet_cappedOriginalAnchorWord_some (B := B) L M K h q i J word
    have hm : Measurable (fun z : AnchorGeometrySample b d =>
        decide (cappedOriginalAnchorWord (B := B) L M K h q i J z = some word)) := by
      have he : (fun z => decide (cappedOriginalAnchorWord (B := B) L M K h q i J z = some word)) =
          fun z => if z ∈ E then true else false := by
        funext z
        by_cases hz : z ∈ E
        · have he' : cappedOriginalAnchorWord (B := B) L M K h q i J z = some word := hz
          simp only [if_pos hz,decide_eq_true he']
        · have he' : cappedOriginalAnchorWord (B := B) L M K h q i J z ≠ some word := hz
          simp only [if_neg hz,decide_eq_false he']
      rw [he]
      exact measurable_const.ite hE measurable_const
    exact (hm.comp measurable_fst).prodMk ((measurable_pi_apply ()).comp measurable_snd)

/-- Original traversal sign for a capped word letter. -/
def cappedAnchorLetterSign (a : OriginalRouteLetter d) : ℂ := if a.2.2.2 then 1 else -1

/-- The signed first-end and last-end coefficients, attached to the
same physical finite observation. -/
def cappedAnchorFirstCoefficient (a : OriginalRouteLetter d) (x : Bool × Bool) : ℂ :=
  if x.1 ∧ x.2 then cappedAnchorLetterSign a else 0

def cappedAnchorLastCoefficient (a : OriginalRouteLetter d) (x : Bool × Bool) : ℂ :=
  if x.1 ∧ !x.2 then -cappedAnchorLetterSign a else 0

set_option maxHeartbeats 450000 in
/-- In a good finite comparison window the stopped anchor read is
exactly a sum of the two finite cylinder coefficients per letter of the
actual selected word. The readout uses only departure flags and
frozen geometry; it need not inspect the full positive head field. -/
theorem ae_stoppedCappedAnchorIntegral_eq_departureCoefficients
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (f : State d → ℂ) (ε : ℝ) (q : Site d) (i : Fin d) (J : ℕ) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∀ word, cappedOriginalAnchorWord (B := B) L M K h q i J (forgetRootedCuts z) = some word →
      z ∉ anchorWindowInterruption B q (2*b^J) →
      stoppedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z =
        (word.map fun a =>
          let D := cappedAnchorLetterPartition (B := B) L M K h q i J word a
          let read := D.positive (B := B) L M K h (observePositiveSigns rank z)
          let G (a : State d) := rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a) z / (ε : ℂ)
          cappedAnchorFirstCoefficient a read * G (a.firstPort (gridCellCorner B q)) +
          cappedAnchorLastCoefficient a read * G (a.lastPort (gridCellCorner B q))).sum := by
  filter_upwards [ae_originalRouteLetter_infinite_exclusive (B := B) L M K h p rate hpos hb rank hr]
    with z hor
  intro word hw hz
  obtain ⟨x,y,hx,hy,he⟩ := cappedOriginalAnchorWord_some_eligible (B := B)
    L M K h q i J (forgetRootedCuts z) word hw
  let home := gridCellCorner B q
  let A := rootedInfiniteChart (B := B) L M K h rank z
  let G (a : State d) := rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a) z / (ε : ℂ)
  have hchart := reportedWalkChart_eq_rootedInfiniteChart (B := B) L M K h rank z
  have hbit (a : State d) :
      positiveObservedOutgoing (B := B) L M K h a (observePositiveSigns rank z) =
        decide (a.2 ∈ A.outgoing a.1) := by
    rw [positiveObservedOutgoing_eq_chart,positiveObservedReport_pullback,hchart a.2]
  have hgeom : forgetRootedCuts (observePositiveSigns rank z) = forgetRootedCuts z := rfl
  rw [stoppedCappedAnchorIntegral,if_neg hz,hw]
  dsimp only
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have hcut (t : ℕ) (ht : t < a.2.2.1) :
      sampleCut z.1 (a.bondAt home t) = false := by
    have hs := mem_anchorWindowSites_of_within (B := B) q _ (2*b^J) ((he.2.2 a ha).2.2.2.1 t ht.le)
    cases h : sampleCut z.1 (a.bondAt home t)
    · rfl
    · exact (hz (mem_iUnion.mpr ⟨(⟨_,hs⟩,a.2.1),h⟩)).elim
  let s := a.firstPort home
  let t := a.lastPort home
  change originalLetterScaledGradient A G home a =
    cappedAnchorFirstCoefficient a ((cappedAnchorLetterPartition (B := B) L M K h q i J word a).positive
      (B := B) L M K h (observePositiveSigns rank z)) * G s +
    cappedAnchorLastCoefficient a ((cappedAnchorLetterPartition (B := B) L M K h q i J word a).positive
      (B := B) L M K h (observePositiveSigns rank z)) * G t
  have hread : (cappedAnchorLetterPartition (B := B) L M K h q i J word a).positive
      (B := B) L M K h (observePositiveSigns rank z) =
        (true,decide (s.2 ∈ A.outgoing s.1)) := by
    change (decide (cappedOriginalAnchorWord (B := B) L M K h q i J
      (forgetRootedCuts (observePositiveSigns rank z)) = some word),
        positiveObservedOutgoing (B := B) L M K h s (observePositiveSigns rank z)) = _
    simp [hgeom,hw,hbit]
  rw [hread]
  have hh := hor q (2*b^J) a (he.2.2 a ha) hcut
  change (s.2 ∈ A.outgoing s.1 ∧ A.jumpEnd s = .inl t ∧ t.2 ∉ A.outgoing t.1) ∨
    (t.2 ∈ A.outgoing t.1 ∧ A.jumpEnd t = .inl s ∧ s.2 ∉ A.outgoing s.1) at hh
  rcases hh with ⟨hfor,hhead,_⟩ | ⟨_,_,hfor⟩
  · cases ha' : a.2.2.2 <;>
      simp [originalLetterScaledGradient,s,t,hfor,hhead,ha',cappedAnchorFirstCoefficient,
        cappedAnchorLastCoefficient,cappedAnchorLetterSign]
  · cases ha' : a.2.2.2 <;>
      simp [originalLetterScaledGradient,s,t,hfor,ha',cappedAnchorFirstCoefficient,
        cappedAnchorLastCoefficient,cappedAnchorLetterSign]


/-- Extend the finite coefficient readout through the rare interrupted
window, using the same capped word event and departure bits. -/
noncomputable def exposedCappedAnchorIntegral
    (L M K h : ℝ) (rank : State d → ℕ) (f : State d → ℂ) (ε : ℝ)
    (q : Site d) (i : Fin d) (J : ℕ) (z : RootedSignedSample b d) : ℂ :=
  let G (a : State d) := rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a) z / (ε : ℂ)
  match cappedOriginalAnchorWord (B := B) L M K h q i J (forgetRootedCuts z) with
  | none => 0
  | some word => (word.map fun a =>
      let D := cappedAnchorLetterPartition (B := B) L M K h q i J word a
      let c := D.positive (B := B) L M K h (observePositiveSigns rank z)
      cappedAnchorFirstCoefficient a c * G (a.firstPort (gridCellCorner B q)) +
        cappedAnchorLastCoefficient a c * G (a.lastPort (gridCellCorner B q))).sum

set_option maxHeartbeats 470000 in
/-- Dropping the stop in the finite capped coefficient readout costs
only (O(ε)) at fixed height, even though individual scaled gradient
terms can be of order (1/ε). -/
theorem exposedCappedAnchorIntegral_error_le
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (q : Site d) (i : Fin d) (J : ℕ) :
    let S := anchorWindowSites B q (2*b^J)
    (∫⁻ z, ENNReal.ofReal ‖exposedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z -
      stoppedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z‖ ∂rootedSignedLaw b d p rate) ≤
        4 * (S.card : ℝ≥0∞)^2 * d * ENNReal.ofReal ε := by
  intro S
  let μ := rootedSignedLaw b d p rate
  let a := ENNReal.ofReal ε
  let cut := anchorWindowInterruption (b := b) B q (2*b^J)
  let budget := (4 * (S.card : ℝ≥0∞)) / a
  have hcut : MeasurableSet cut := measurableSet_anchorWindowInterruption q _
  have hpos : 0 < (rate : ℝ) := by rw [hrate]; exact pow_pos hε _
  have hread := ae_stoppedCappedAnchorIntegral_eq_departureCoefficients (B := B) L M K h rank hr hb p
    rate hpos f ε q i J
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : ∀ᵐ z ∂μ, ENNReal.ofReal ‖exposedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z -
      stoppedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z‖ ≤ cut.indicator (fun _ => budget) z := by
    filter_upwards [hread] with z hz
    by_cases hc : z ∈ cut
    · have hc' : z ∈ anchorWindowInterruption B q (2*b^J) := hc
      rw [Set.indicator_of_mem hc,stoppedCappedAnchorIntegral,if_pos hc',sub_zero]
      cases hw : cappedOriginalAnchorWord (B := B) L M K h q i J (forgetRootedCuts z) with
      | none => simp [exposedCappedAnchorIntegral,hw]
      | some word =>
        obtain ⟨x,y,_,_,hw'⟩ := cappedOriginalAnchorWord_some_eligible L M K h q i J _ _ hw
        have hcard := originalRouteEligible_length_le_window (B := B) L M K h (forgetRootedCuts z)
          q x y (2*b^J) word hw'
        let G (a : State d) := rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a) z / (ε : ℂ)
        have hG (a : State d) : ‖G a‖ ≤ 2 / ε := by
          dsimp only [G]
          rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le]
          exact div_le_div_of_nonneg_right
            (norm_rootedGroundedWalkGradient_le (B := B) L M K h rank f hf _ z) hε.le
        let V (a : OriginalRouteLetter d) :=
          let c := (cappedAnchorLetterPartition (B := B) L M K h q i J word a).positive
            (B := B) L M K h (observePositiveSigns rank z)
          cappedAnchorFirstCoefficient a c * G (a.firstPort (gridCellCorner B q)) +
            cappedAnchorLastCoefficient a c * G (a.lastPort (gridCellCorner B q))
        have hv (v : OriginalRouteLetter d) : ‖V v‖ ≤ 4/ε := by
          have hsgn : ‖cappedAnchorLetterSign v‖ = 1 := by unfold cappedAnchorLetterSign; split <;> simp
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul,norm_mul]
          have h₁ : ∀ c : Bool × Bool, ‖cappedAnchorFirstCoefficient v c‖ ≤ 1 := fun c => by
            unfold cappedAnchorFirstCoefficient
            split <;> simp [hsgn]
          have h₂ : ∀ c : Bool × Bool, ‖cappedAnchorLastCoefficient v c‖ ≤ 1 := fun c => by
            unfold cappedAnchorLastCoefficient
            split <;> simp [hsgn]
          exact (add_le_add (mul_le_mul (h₁ _) (hG _) (norm_nonneg _) zero_le_one)
            (mul_le_mul (h₂ _) (hG _) (norm_nonneg _) zero_le_one)).trans_eq (by ring)
        have hvsum : ‖(word.map V).sum‖ ≤ (4 * S.card : ℝ) / ε := by
          have hsum (w : List (OriginalRouteLetter d)) :
              ‖(w.map V).sum‖ ≤ (w.length : ℝ) * (4/ε) := by
            induction w with
            | nil => simp
            | cons v w ih =>
              simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
              refine (norm_add_le _ _).trans ((add_le_add (hv v) ih).trans_eq ?_)
              ring
          have hcard' : (word.length : ℝ) ≤ S.card := by exact_mod_cast hcard
          exact (hsum word).trans
            ((mul_le_mul_of_nonneg_right hcard' (by positivity)).trans_eq (by ring))
        simp only [exposedCappedAnchorIntegral,hw]
        change ENNReal.ofReal ‖(word.map V).sum‖ ≤ budget
        refine (ENNReal.ofReal_le_ofReal hvsum).trans_eq ?_
        rw [ENNReal.ofReal_div_of_pos hε,ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
    · have hc' : z ∉ anchorWindowInterruption B q (2*b^J) := hc
      cases hw : cappedOriginalAnchorWord (B := B) L M K h q i J (forgetRootedCuts z) with
      | none => simp [exposedCappedAnchorIntegral,stoppedCappedAnchorIntegral,hw,hc',hc]
      | some word =>
        rw [hz word hw hc']
        simp [exposedCappedAnchorIntegral,hw,hc]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_indicator hcut,lintegral_const,Measure.restrict_apply_univ]
  have hp := rootedSignedLaw_anchorWindowInterruption_le (B := B) (b := b) q (2*b^J) p rate
  rw [hrate,ENNReal.ofReal_pow hε.le] at hp
  refine (mul_le_mul' le_rfl hp).trans_eq ?_
  change (4 * (S.card : ℝ≥0∞) / a) * ((S.card : ℝ≥0∞) * d * a^2) = _
  rw [div_eq_mul_inv,pow_two,pow_two]
  calc
    _ = (4 * ((S.card : ℝ≥0∞) * S.card) * d) * ((a⁻¹ * a) * a) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel ha hat,one_mul]

end LorentzMirror.Homogenization
