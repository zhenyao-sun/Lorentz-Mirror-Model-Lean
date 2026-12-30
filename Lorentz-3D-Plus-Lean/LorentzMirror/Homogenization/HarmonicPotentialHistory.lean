import LorentzMirror.Homogenization.PhysicalHarmonicUniqueness
import LorentzMirror.Homogenization.ActualAnchoredCocycle

open Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The value of a potential difference on the actual chosen named
port in the current frame. The nonmoving branches have increment zero. -/
noncomputable def zeroWalkPotentialChoice (L M K slope : ℝ)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (v : ZeroWalkView b d B) (q : Option (Port d)) : ℝ :=
  match zeroWalkChosenEndpoint L M K slope v q with
  | some (.inl a) => F v.1 a.1 - F v.1 (walkCellSite B 0 v.2)
  | _ => 0

private theorem zeroWalkChoice_move_position (L M K slope : ℝ)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hF : ∀ x z a a', F z (cellOffset B x+a') - F z (cellOffset B x+a) =
      F (shiftZeroObserved (B := B) x z) a' - F (shiftZeroObserved (B := B) x z) a)
    (x : Site d) (z : RootedZeroSignedSample b d) (t : AmbientCell d B) (q : Option (Port d)) :
    let v : ZeroWalkView b d B := (shiftZeroObserved (B := B) x z,t)
    let v' := zeroWalkMove L M K slope v q
    let e := zeroWalkRecordOffset (zeroWalkChoiceRecord L M K slope true v q)
    v'.1 = shiftZeroObserved (B := B) (x+e) z ∧
      zeroWalkPotentialChoice L M K slope F v q =
        F z (walkCellSite B (x+e) v'.2) - F z (walkCellSite B x t) := by
  let v : ZeroWalkView b d B := (shiftZeroObserved (B := B) x z,t)
  change (zeroWalkMove L M K slope v q).1 =
    shiftZeroObserved (B := B) (x + zeroWalkRecordOffset (zeroWalkChoiceRecord L M K slope true v q)) z ∧
    zeroWalkPotentialChoice L M K slope F v q =
      F z (walkCellSite B (x + zeroWalkRecordOffset (zeroWalkChoiceRecord L M K slope true v q))
        (zeroWalkMove L M K slope v q).2) - F z (walkCellSite B x t)
  cases q with
  | none =>
    simp [zeroWalkChoiceRecord,zeroWalkChosenEndpoint,zeroWalkMove,zeroWalkRecordOffset,
      zeroWalkPotentialChoice,v]
  | some q =>
    rcases he : zeroWalkChosenEndpoint L M K slope v (some q) with _ | (a | a)
    · simp [zeroWalkChoiceRecord,zeroWalkMove,zeroWalkRecordOffset,zeroWalkPotentialChoice,he]
      simp [v]
    · simp only [zeroWalkChoiceRecord,zeroWalkMove,zeroWalkRecordOffset,zeroWalkPotentialChoice,he,ite_true,Sum.elim_inr]
      constructor
      · exact shiftZeroObserved_add (B := B) _ _ _
      · have hbase : cellOffset B x + walkCellSite B 0 t = walkCellSite B x t := by
          simpa only [add_zero] using walkCellSite_translate x 0 t
        rw [← walkCellSite_translate,walkCellSite_reconstruct,← hbase]
        exact (hF x z _ _).symm
    · simp [zeroWalkChoiceRecord,zeroWalkMove,zeroWalkRecordOffset,zeroWalkPotentialChoice,he]
      simp [v]

theorem zeroWalkHistoryView_geometry (L M K slope : ℝ) (n : ℕ)
    (h : ZeroWalkHistory b d B n) :
    (zeroWalkHistoryView L M K slope n h).1 =
      shiftZeroObserved (B := B)
        (∑ j : Fin n, zeroWalkRecordOffset (zeroWalkHistoryRecords L M K slope true n h j))
        (zeroWalkHistoryStart n h).1 := by
  induction n with
  | zero => simp [zeroWalkHistoryView,zeroWalkHistoryStart]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [zeroWalkHistoryRecords,Fin.lastCases_last,Fin.lastCases_castSucc,
      zeroWalkHistoryView,zeroWalkHistoryStart]
    let x := ∑ j : Fin n, zeroWalkRecordOffset (zeroWalkHistoryRecords L M K slope true n h.1 j)
    let z := (zeroWalkHistoryStart n h.1).1
    let t := (zeroWalkHistoryView L M K slope n h.1).2
    have hv : zeroWalkHistoryView L M K slope n h.1 = (shiftZeroObserved (B := B) x z,t) :=
      Prod.ext (ih h.1) rfl
    rw [hv]
    exact (zeroWalkChoice_move_position L M K slope (fun _ _ => 0) (by simp) x z t h.2).1

/-- On the exact physical history, recentering preserves the signed
telescoping sum of a covariant potential. Harmonicity makes its
conditional outgoing mean vanish in the stationary view. -/
theorem ae_zeroWalkCenteredSum_eq_potentialDifference (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hF : ∀ x z a a', F z (cellOffset B x+a') - F z (cellOffset B x+a) =
      F (shiftZeroObserved (B := B) x z) a' - F (shiftZeroObserved (B := B) x z) a)
    (hmean : ∀ᵐ v ∂zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank,
      zeroWalkPortMean L M K slope true (zeroWalkPotentialChoice L M K slope F) v = 0)
    (n : ℕ) :
    ∀ᵐ h ∂zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true n,
      zeroWalkCenteredSum L M K slope true (zeroWalkPotentialChoice L M K slope F) n h =
        F (zeroWalkHistoryStart n h).1 (zeroWalkHistoryPosition L M K slope n h) -
        F (zeroWalkHistoryStart n h).1 (walkCellSite B 0 (zeroWalkHistoryStart n h).2) := by
  induction n with
  | zero =>
    exact Eventually.of_forall fun h => by
      simp [zeroWalkCenteredSum,zeroWalkHistoryStart,zeroWalkHistoryPosition,zeroWalkHistoryView]
  | succ n ih =>
    have hp := zeroWalkFinitePathLaw_prefix (B := B) (b := b) L M K slope p rank hr true hpos n
    have hm := zeroWalkFinitePathLaw_view (B := B) (b := b) L M K slope p rank hr hb hmiss true hpos n
    filter_upwards [hp.quasiMeasurePreserving.ae ih,
      (hm.comp hp).quasiMeasurePreserving.ae hmean] with h hs hm
    change zeroWalkPortMean L M K slope true (zeroWalkPotentialChoice L M K slope F)
      (zeroWalkHistoryView L M K slope n h.1) = 0 at hm
    simp only [zeroWalkCenteredSum,hm,sub_zero,zeroWalkHistoryStart]
    rw [hs]
    let x := ∑ j : Fin n, zeroWalkRecordOffset (zeroWalkHistoryRecords L M K slope true n h.1 j)
    let z := (zeroWalkHistoryStart n h.1).1
    let t := (zeroWalkHistoryView L M K slope n h.1).2
    have hv : zeroWalkHistoryView L M K slope n h.1 = (shiftZeroObserved (B := B) x z,t) :=
      Prod.ext (zeroWalkHistoryView_geometry L M K slope n h.1) rfl
    have hu := (zeroWalkChoice_move_position L M K slope F hF x z t h.2).2
    unfold zeroWalkHistoryPosition
    rw [Fin.sum_univ_castSucc]
    simp only [zeroWalkHistoryRecords,Fin.lastCases_last,Fin.lastCases_castSucc,zeroWalkHistoryView]
    rw [hv,hu]
    change (F z (walkCellSite B x t) - _) + (_ - F z (walkCellSite B x t)) = _
    abel

/-- Once subdiffusivity has been proved for the physical potential along
the walk, harmonicity forces every active outgoing named increment to
vanish on the original signed law. -/
theorem ae_zeroObserved_harmonicPotentialChoice_eq_zero (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hF : ∀ x z a a', F z (cellOffset B x+a') - F z (cellOffset B x+a) =
      F (shiftZeroObserved (B := B) x z) a' - F (shiftZeroObserved (B := B) x z) a)
    (hf : Measurable (Function.uncurry (zeroWalkPotentialChoice (B := B) L M K slope F)))
    (hsecond : Integrable (fun e => (zeroWalkPotentialChoice L M K slope F e.1 e.2)^2)
      ((zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope true)))
    (hmean : ∀ᵐ v ∂zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank,
      zeroWalkPortMean L M K slope true (zeroWalkPotentialChoice L M K slope F) v = 0)
    (hprob : ∀ a > 0, Tendsto (fun n =>
      (zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true n).real
        {h | a < |(F (zeroWalkHistoryStart n h).1 (zeroWalkHistoryPosition L M K slope n h) -
          F (zeroWalkHistoryStart n h).1 (walkCellSite B 0 (zeroWalkHistoryStart n h).2)) / Real.sqrt n|})
      atTop (nhds 0)) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ t : AmbientCell d B, ∀ q : Port d,
      q ∈ zeroWalkPorts L M K slope true (z,t) →
        zeroWalkPotentialChoice L M K slope F (z,t) (some q) = 0 := by
  let f := zeroWalkPotentialChoice (B := B) L M K slope F
  let τ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
  let κ := zeroWalkPortKernel (B := B) (b := b) (d := d) L M K slope true
  letI : IsProbabilityMeasure τ := isProbabilityMeasure_zeroWalkPalmLaw L M K slope p rank hpos
    (zeroWalkRootMass_ne_top L M K slope p rank hr)
  have hs := zeroWalkCenteredPort_ae_zero_of_subdiffusive L M K slope p rank hr hb hmiss
    true hpos f hf hsecond ?_
  swap
  · intro a ha
    refine (hprob a ha).congr ?_
    intro n
    unfold Measure.real
    apply congrArg ENNReal.toReal
    have he := ae_zeroWalkCenteredSum_eq_potentialDifference L M K slope p rank hr hb hmiss hpos
      F hF hmean n
    apply measure_congr
    filter_upwards [he] with h hh
    simp only [Set.mem_setOf_eq, f, hh]
  have hm := Measure.ae_compProd_of_ae_fst κ
    (measurableSet_eq_fun (measurable_zeroWalkPortMean L M K slope true f hf) measurable_const) hmean
  apply ae_zeroObserved_activePort_of_ae_zeroWalkPort L M K slope p rank hr hpos f hf
  filter_upwards [hs,hm] with e he hm
  exact he.trans hm

end LorentzMirror.Homogenization
