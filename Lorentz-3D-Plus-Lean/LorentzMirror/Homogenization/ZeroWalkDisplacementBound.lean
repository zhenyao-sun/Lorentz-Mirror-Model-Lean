import LorentzMirror.Homogenization.ZeroWalkDisplacement

open Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

private theorem ae_zeroWalkPalmLaw_geometry (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (P : RootedZeroSignedSample b d → Prop)
    (h : ∀ᵐ z ∂zeroObservedLaw b d p rank, P z) :
    ∀ᵐ v ∂zeroWalkPalmLaw (B := B) L M K slope p rank, P v.1 := by
  unfold zeroWalkPalmLaw
  apply Measure.ae_smul_measure
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (Measure.quasiMeasurePreserving_fst.ae h)

theorem zeroWalkPalmStep_move_preserving (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank) :
    MeasurePreserving (Function.uncurry (zeroWalkMove (B := B) (b := b) (d := d) L M K slope))
      (zeroWalkPalmLaw L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope forward)
      (zeroWalkPalmLaw L M K slope p rank) :=
  zeroWalkFinitePathLaw_view L M K slope p rank hr hb hmiss forward hpos 1

/-- On a stationary forward step, the two centered corrected scores
recover the actual coordinate displacement up to the endpoint drift
difference. The backwards score is read at the recentered head. -/
theorem ae_zeroWalkRecordDelta_centered (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (i : Fin d) (J : State d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hCov : ∀ q a, Lp.compMeasurePreserving (shiftZeroObserved (B := B) q)
      (shiftZeroObserved_preserves p q rank hr) (J a) = J (shiftState (cellOffset B q) a))
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (hJ : ∀ a, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
      observedZeroPolynomial (B := B) L M K slope a i (order j) (coeff j)) - (J a : _ → ℝ))
        2 (zeroObservedLaw b d p rank)) atTop (𝓝 0))
    (hdiv : ∀ a : State d, ∀ᵐ z ∂zeroObservedLaw b d p rank,
      -(∑ q : Port d, J (a.1,q) z) =
        rootedZeroReadWindow (B := B) L M K slope Prod.snd true a i 1 (fun _ => 1) z) :
    let f forward := zeroWalkCorrectedChoice (B := B) L M K slope i forward
      (fun a z => J a z)
    let m := zeroWalkPortMean L M K slope true (f true)
    ∀ᵐ e ∂(zeroWalkPalmLaw L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope true),
      let r := zeroWalkChoiceRecord L M K slope true e.1 e.2
      zeroWalkRecordDelta i r = zeroWalkRecordScore L M K slope true (f true) r +
        zeroWalkRecordScore L M K slope false (f false) r + m e.1 -
          m (zeroWalkMove L M K slope e.1 e.2) := by
  let μ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
  let κ := zeroWalkPortKernel (b := b) (B := B) (d := d) L M K slope true
  let f (forward : Bool) := zeroWalkCorrectedChoice (B := B) L M K slope i forward (fun a z => J a z)
  let m := zeroWalkPortMean L M K slope true (f true)
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_zeroWalkPalmLaw L M K slope p rank hpos
    (zeroWalkRootMass_ne_top L M K slope p rank hr)
  have hfst : MeasurePreserving (Prod.fst : ZeroWalkView b d B × Option (Port d) → ZeroWalkView b d B)
      (μ ⊗ₘ κ) μ := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have hmove := zeroWalkPalmStep_move_preserving L M K slope p rank hr hb hmiss true hpos
  have hlocal := ae_zeroWalk_corrected_edge_sum L M K slope p rank hr hb hmiss i J hCov order coeff clip hclip hJ
  have hlocalP := ae_zeroWalkPalmLaw_geometry (B := B) L M K slope p rank _ hlocal
  have hcancel := ae_zeroWalk_corrected_drift_cancel (B := B) L M K slope p rank hr i J order coeff clip hclip hJ hdiv
  have hcancelP := ae_zeroWalkPalmLaw_geometry (B := B) L M K slope p rank _ hcancel
  change ∀ᵐ e ∂μ ⊗ₘ κ, _
  filter_upwards [ae_zeroWalkPalmLaw_forward_join L M K slope p rank hr hb hmiss,
    hfst.quasiMeasurePreserving.ae hlocalP,hmove.quasiMeasurePreserving.ae hcancelP] with e he hed hc
  obtain ⟨q,t,hq,hjoin⟩ := he
  rcases e with ⟨v,ch⟩
  change ch = some q at hq
  subst ch
  let v' : ZeroWalkView b d B := (shiftZeroObserved (B := B) (walkCellIndex B t.1) v.1,walkWithinCell B t.1)
  have hEnd : zeroWalkChosenEndpoint L M K slope v (some q) = some (.inl t) := hjoin.2
  have hm : zeroWalkMove L M K slope v (some q) = v' := by simp [zeroWalkMove,hEnd,v']
  have hR : zeroWalkChoiceRecord L M K slope true v (some q) =
      .inr (v,v',q,t.2,walkCellIndex B t.1) := by simp [zeroWalkChoiceRecord,hEnd,v']
  have hexact := hed (v.2,q) t hjoin
  have hc' := hc (walkWithinCell B t.1,t.2)
  change zeroWalkPortMean L M K slope true
      (zeroWalkCorrectedChoice L M K slope i true (fun a z => J a z))
        ((zeroWalkMove L M K slope v (some q)).1,walkWithinCell B t.1) =
    -zeroWalkPortMean L M K slope false
      (zeroWalkCorrectedChoice L M K slope i false (fun a z => J a z))
        ((zeroWalkMove L M K slope v (some q)).1,walkWithinCell B t.1) at hc'
  rw [hm] at hc'
  change zeroWalkRecordDelta i (zeroWalkChoiceRecord L M K slope true v (some q)) =
    zeroWalkRecordScore L M K slope true (f true) (zeroWalkChoiceRecord L M K slope true v (some q)) +
      zeroWalkRecordScore L M K slope false (f false) (zeroWalkChoiceRecord L M K slope true v (some q)) +
        m v - m (zeroWalkMove L M K slope v (some q))
  have hsum : f true v (some q) + f false v' (some t.2) =
      (t.1 i : ℝ) - (walkCellSite B 0 v.2 i : ℝ) := by
    exact hexact
  rw [hR,hm]
  simp only [zeroWalkRecordDelta,zeroWalkRecordScore,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,v',
    walkCellSite_reconstruct]
  change _ = f true v (some q) - m v + (f false v' (some t.2) -
        zeroWalkPortMean L M K slope false (f false) v') + m v - m v'
  change m v' = -zeroWalkPortMean L M K slope false (f false) v' at hc'
  linarith

private theorem ae_zeroWalkHistoryDelta_centered (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (i : Fin d) (f : Bool → ZeroWalkView b d B → Option (Port d) → ℝ)
    (hedge : ∀ᵐ e ∂(zeroWalkPalmLaw L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope true),
      let r := zeroWalkChoiceRecord L M K slope true e.1 e.2
      let m := zeroWalkPortMean L M K slope true (f true)
      zeroWalkRecordDelta i r = zeroWalkRecordScore L M K slope true (f true) r +
        zeroWalkRecordScore L M K slope false (f false) r + m e.1 -
          m (zeroWalkMove L M K slope e.1 e.2)) (n : ℕ) :
    let m := zeroWalkPortMean L M K slope true (f true)
    ∀ᵐ h ∂zeroWalkFinitePathLaw L M K slope p rank hr true n,
      (∑ j : Fin n, zeroWalkRecordDelta i (zeroWalkHistoryRecords L M K slope true n h j)) =
        (∑ j : Fin n, zeroWalkRecordScore L M K slope true (f true) (zeroWalkHistoryRecords L M K slope true n h j)) +
        (∑ j : Fin n, zeroWalkRecordScore L M K slope false (f false) (zeroWalkHistoryRecords L M K slope true n h j)) +
        m (zeroWalkHistoryStart n h) - m (zeroWalkHistoryView L M K slope n h) := by
  induction n with
  | zero =>
    exact Eventually.of_forall fun h => by simp [zeroWalkHistoryStart,zeroWalkHistoryView]
  | succ n ih =>
    filter_upwards [(zeroWalkFinitePathLaw_prefix L M K slope p rank hr true hpos n).quasiMeasurePreserving.ae ih,
      (zeroWalkFinitePathLaw_step L M K slope p rank hr hb hmiss true hpos n).quasiMeasurePreserving.ae hedge]
      with h hp he
    simp only [Fin.sum_univ_castSucc,zeroWalkHistoryRecords,Fin.lastCases_castSucc,Fin.lastCases_last,
      zeroWalkHistoryStart,zeroWalkHistoryView]
    rw [hp,he]
    ring

private theorem zeroWalkBackwardRecordSum_square (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f))
    (n : ℕ)
    (hI : Integrable (fun h => (zeroWalkCenteredSum L M K slope false f n h)^2)
      (zeroWalkFinitePathLaw L M K slope p rank hr false n)) :
    let backward h := ∑ j : Fin n, zeroWalkRecordScore L M K slope false f (zeroWalkHistoryRecords L M K slope true n h j)
    let μ := zeroWalkFinitePathLaw (b := b) (B := B) L M K slope p rank hr true n
    Integrable (fun h => (backward h)^2) μ ∧
      (∫ h, (backward h)^2 ∂μ) =
        ∫ h, (zeroWalkCenteredSum L M K slope false f n h)^2 ∂zeroWalkFinitePathLaw L M K slope p rank hr false n := by
  let μ := zeroWalkFinitePathLaw (b := b) (B := B) L M K slope p rank hr true n
  let ν := zeroWalkFinitePathLaw (b := b) (B := B) L M K slope p rank hr false n
  let F (h : ZeroWalkHistory b d B n) := ∑ j : Fin n,
    zeroWalkRecordScore L M K slope false f (zeroWalkHistoryRecords L M K slope true n h j)
  let G := zeroWalkCenteredSum L M K slope false f n
  let g := fun x : ℝ => x^2
  have hg : Measurable g := measurable_id.pow_const _
  have hG : Measurable G := measurable_zeroWalkCenteredSum L M K slope p rank hr false f hf n
  have hF : Measurable F := Finset.measurable_sum _ fun j _ =>
    (measurable_zeroWalkRecordScore L M K slope false f hf).comp
      ((measurable_pi_apply j).comp (measurable_zeroWalkHistoryRecords L M K slope p rank hr true n))
  have he : μ.map F = ν.map G := zeroWalkBackwardSum_map_forward L M K slope p rank hr hb hmiss hpos f hf n
  have hs : Integrable g (ν.map G) := (integrable_map_measure hg.aestronglyMeasurable hG.aemeasurable).mpr hI
  change Integrable (g ∘ F) μ ∧ (∫ h, g (F h) ∂μ) = ∫ h, g (G h) ∂ν
  exact ⟨(integrable_map_measure hg.aestronglyMeasurable hF.aemeasurable).mp (he.symm ▸ hs),by
    calc
      _ = ∫ x, g x ∂μ.map F := (integral_map hF.aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ x, g x ∂ν.map G := by rw [he]
      _ = _ := integral_map hG.aemeasurable hg.aestronglyMeasurable⟩

private theorem zeroWalkCoordinateDisplacement_of_centered (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (i : Fin d) (f : Bool → ZeroWalkView b d B → Option (Port d) → ℝ)
    (hf : ∀ dir, Measurable (Function.uncurry (f dir)))
    (hsecond : ∀ dir, Integrable (fun e => (f dir e.1 e.2)^2)
      (zeroWalkPalmLaw L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope dir))
    (hedge : ∀ᵐ e ∂(zeroWalkPalmLaw L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope true),
      let r := zeroWalkChoiceRecord L M K slope true e.1 e.2
      let m := zeroWalkPortMean L M K slope true (f true)
      zeroWalkRecordDelta i r = zeroWalkRecordScore L M K slope true (f true) r +
        zeroWalkRecordScore L M K slope false (f false) r + m e.1 -
          m (zeroWalkMove L M K slope e.1 e.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      let D (h : ZeroWalkHistory b d B n) :=
        (zeroWalkHistoryPosition L M K slope n h i : ℝ) - (walkCellSite B 0 (zeroWalkHistoryStart n h).2 i : ℝ)
      let μ := zeroWalkFinitePathLaw (b := b) (B := B) L M K slope p rank hr true n
      Integrable (fun h => (D h)^2) μ ∧ ∫ h, (D h)^2 ∂μ ≤ C * n := by
  let m := zeroWalkPortMean L M K slope true (f true)
  let dm := ∫ v, (m v)^2 ∂zeroWalkPalmLaw L M K slope p rank
  let variance dir := ∫ e, (f dir e.1 e.2 - zeroWalkPortMean L M K slope dir (f dir) e.1)^2
    ∂(zeroWalkPalmLaw L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope dir)
  have hnonneg dir : 0 ≤ variance dir := integral_nonneg fun _ => sq_nonneg _
  have hdm : 0 ≤ dm := integral_nonneg fun _ => sq_nonneg _
  refine ⟨4 * (variance true + variance false + 2*dm),by positivity,?_⟩
  intro n
  cases n with
  | zero => simp [zeroWalkHistoryPosition_delta]
  | succ k =>
    let n := k+1
    let μ := zeroWalkFinitePathLaw (b := b) (B := B) L M K slope p rank hr true n
    let D (h : ZeroWalkHistory b d B n) := (zeroWalkHistoryPosition L M K slope n h i : ℝ) -
      (walkCellSite B 0 (zeroWalkHistoryStart n h).2 i : ℝ)
    let A := zeroWalkCenteredSum L M K slope true (f true) n
    let H := fun h : ZeroWalkHistory b d B n => ∑ j : Fin n,
      zeroWalkRecordScore L M K slope false (f false) (zeroWalkHistoryRecords L M K slope true n h j)
    let M₀ (h : ZeroWalkHistory b d B n) := m (zeroWalkHistoryStart n h)
    let M₁ (h : ZeroWalkHistory b d B n) := m (zeroWalkHistoryView L M K slope n h)
    have hm : Measurable m := measurable_zeroWalkPortMean L M K slope true (f true) (hf true)
    have hs dir := zeroWalkCenteredSum_secondMoment L M K slope p rank hr hb hmiss dir hpos
      (f dir) (hf dir) (zeroWalkCenteredStep_integrable L M K slope p rank hr dir hpos (f dir)
        (hf dir) (hsecond dir)) n
    have hA : Integrable (fun h => (A h)^2) μ ∧ (∫ h, (A h)^2 ∂μ) = (n : ℝ) * variance true := hs true
    have hG := zeroWalkBackwardRecordSum_square L M K slope p rank hr hb hmiss hpos
      (f false) (hf false) n (hs false).1
    have hH : Integrable (fun h => (H h)^2) μ ∧ (∫ h, (H h)^2 ∂μ) = (n : ℝ) * variance false :=
      ⟨hG.1,hG.2.trans (hs false).2⟩
    have hm2 := zeroWalkPortMean_square_integrable L M K slope p rank hr true hpos
      (f true) (hf true) (hsecond true)
    have hp₀ := zeroWalkFinitePathLaw_start L M K slope p rank hr true hpos n
    have hp₁ := zeroWalkFinitePathLaw_view L M K slope p rank hr hb hmiss true hpos n
    have hM₀ : Integrable (fun h => (M₀ h)^2) μ := hp₀.integrable_comp_of_integrable hm2
    have hM₁ : Integrable (fun h => (M₁ h)^2) μ := hp₁.integrable_comp_of_integrable hm2
    have hm₀ : (∫ h, (M₀ h)^2 ∂μ) = dm := by
      calc
        _ = ∫ v, (m v)^2 ∂μ.map (zeroWalkHistoryStart n) :=
          (integral_map hp₀.measurable.aemeasurable (hm.pow_const 2).aestronglyMeasurable).symm
        _ = _ := by rw [hp₀.map_eq]
    have hm₁ : (∫ h, (M₁ h)^2 ∂μ) = dm := by
      calc
        _ = ∫ v, (m v)^2 ∂μ.map (zeroWalkHistoryView L M K slope n) :=
          (integral_map hp₁.measurable.aemeasurable (hm.pow_const 2).aestronglyMeasurable).symm
        _ = _ := by rw [hp₁.map_eq]
    have hdecomp : ∀ᵐ h ∂μ, D h = A h + H h + M₀ h - M₁ h := by
      filter_upwards [ae_zeroWalkHistoryDelta_centered L M K slope p rank hr hb hmiss hpos i f hedge n,
        ae_zeroWalkHistoryCenteredSum_eq_records L M K slope p rank hr hb hmiss true hpos (f true) n] with h hh hA
      exact (zeroWalkHistoryPosition_delta L M K slope n h i).trans (by simpa only [A,H,M₀,M₁,m,hA] using hh)
    let G (h : ZeroWalkHistory b d B n) := 4 * ((A h)^2 + (H h)^2 + (M₀ h)^2 + (M₁ h)^2)
    have hG : Integrable G μ := (((hA.1.add hH.1).add hM₀).add hM₁).const_mul 4
    have hDm : Measurable D := by
      have hrecords := measurable_zeroWalkHistoryRecords (B := B) (b := b) L M K slope p rank hr true n
      convert Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun j _ =>
        (measurable_zeroWalkRecordDelta i).comp ((measurable_pi_apply j).comp hrecords)) using 1
      exact funext fun h => zeroWalkHistoryPosition_delta L M K slope n h i
    have hle : ∀ᵐ h ∂μ, (D h)^2 ≤ G h := by
      filter_upwards [hdecomp] with h hh
      unfold G
      rw [hh]
      nlinarith [sq_nonneg (A h - H h), sq_nonneg (M₀ h + M₁ h),
        sq_nonneg ((A h + H h) - (M₀ h - M₁ h))]
    have hD : Integrable (fun h => (D h)^2) μ := hG.mono' (hDm.pow_const 2).aestronglyMeasurable
      (hle.mono fun h hh => by simpa only [Real.norm_of_nonneg (sq_nonneg (D h))] using hh)
    change Integrable (fun h => (D h)^2) μ ∧ _ ≤ 4 * (variance true + variance false + 2*dm) * (n : ℝ)
    refine ⟨hD,(integral_mono_ae hD hG hle).trans ?_⟩
    have hsum : (∫ h, (A h)^2 + (H h)^2 + (M₀ h)^2 + (M₁ h)^2 ∂μ) =
        (∫ h, (A h)^2 ∂μ) + (∫ h, (H h)^2 ∂μ) + (∫ h, (M₀ h)^2 ∂μ) + (∫ h, (M₁ h)^2 ∂μ) := by
      calc
        _ = (∫ h, (A h)^2 + (H h)^2 + (M₀ h)^2 ∂μ) + (∫ h, (M₁ h)^2 ∂μ) :=
          integral_add ((hA.1.add hH.1).add hM₀) hM₁
        _ = _ := by
          rw [show (∫ h, (A h)^2 + (H h)^2 + (M₀ h)^2 ∂μ) =
            (∫ h, (A h)^2 + (H h)^2 ∂μ) + ∫ h, (M₀ h)^2 ∂μ from integral_add (hA.1.add hH.1) hM₀,
            show (∫ h, (A h)^2 + (H h)^2 ∂μ) = _ from integral_add hA.1 hH.1]
    rw [show (∫ h, G h ∂μ) = 4 * (∫ h, (A h)^2 + (H h)^2 + (M₀ h)^2 + (M₁ h)^2 ∂μ) from
      integral_const_mul _ _,hsum,hA.2,hH.2,hm₀,hm₁]
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith [mul_nonneg hdm (sub_nonneg.mpr hn)]

/-- Coordinate form of the linear displacement bound with the actual
current, actual Palm law, and the original physical jump second moment. -/
theorem zeroWalkCoordinateDisplacement_bound (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (i : Fin d) (J : State d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hCov : ∀ q a, Lp.compMeasurePreserving (shiftZeroObserved (B := B) q)
      (shiftZeroObserved_preserves p q rank hr) (J a) = J (shiftState (cellOffset B q) a))
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (hJ : ∀ a, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
      observedZeroPolynomial (B := B) L M K slope a i (order j) (coeff j)) - (J a : _ → ℝ))
        2 (zeroObservedLaw b d p rank)) atTop (𝓝 0))
    (hdiv : ∀ a : State d, ∀ᵐ z ∂zeroObservedLaw b d p rank,
      -(∑ q : Port d, J (a.1,q) z) =
        rootedZeroReadWindow (B := B) L M K slope Prod.snd true a i 1 (fun _ => 1) z)
    (hfinite : ∀ a : State d,
      (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K slope a i z|^2)
        ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      let D (h : ZeroWalkHistory b d B n) :=
        (zeroWalkHistoryPosition L M K slope n h i : ℝ) - (walkCellSite B 0 (zeroWalkHistoryStart n h).2 i : ℝ)
      let μ := zeroWalkFinitePathLaw (b := b) (B := B) L M K slope p rank hr true n
      Integrable (fun h => (D h)^2) μ ∧ ∫ h, (D h)^2 ∂μ ≤ C * n := by
  let f (dir : Bool) := zeroWalkCorrectedChoice (B := B) L M K slope i dir (fun a z => J a z)
  have hm a : Measurable (fun z => J a z) := (Lp.stronglyMeasurable (J a)).measurable
  have hfm dir := measurable_zeroWalkCorrectedChoice (B := B) L M K slope i dir (fun a z => J a z) hm
  have hs dir := zeroWalkCorrectedChoice_square_integrable L M K slope p rank hr dir i hpos
    (fun a z => J a z) hm (fun a => Lp.memLp (J a)) hfinite
  exact zeroWalkCoordinateDisplacement_of_centered L M K slope p rank hr hb hmiss hpos i f hfm hs
    (ae_zeroWalkRecordDelta_centered L M K slope p rank hr hb hmiss hpos i J hCov order coeff clip hclip hJ hdiv)

open LorentzMirror.Retention.ClippedProbeScale

/-- Network (20) on the original uncut auxiliary physical walk.
The density range, hierarchy and retained geometry are the very
same ones used to construct the original stationary current. -/
theorem sourceZeroWalk_displacement_bound_of_witness (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) (hb' : 4*(n+3)*(12+30*(n+6)) < b)
    (s : ℝ) (hs : 0 < s)
    (witness : ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
        FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p)
          (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ))
          (ENNReal.ofReal (p^2))) :
  ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
    ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
        let L := (lineMarkQuota p : ℝ)
        let M := (sourceTrailMarkQuota (n+3) p : ℝ)
        let K := (expansionSliceQuota p : ℝ)
        let slope := s*p*(box p:ℝ)
        let D (h : ZeroWalkHistory b (n+3) (box p) j) :=
          realSite (zeroWalkHistoryPosition L M K slope j h) -
            realSite (walkCellSite (box p) 0 (zeroWalkHistoryStart j h).2)
        let μ := zeroWalkFinitePathLaw (b := b) (B := box p) L M K slope p rank hr true j
        Integrable (fun h => ‖D h‖^2) μ ∧ ∫ h, ‖D h‖^2 ∂μ ≤ C * j := by
  have hb₀ : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  have hsource := sourceRootedCurrents_with_jumpSquare_of_witness n b hb hb' s hs witness
  filter_upwards [hsource,sourceEscape_positive_eventually n] with p hp hesc
  intro hB hBase rank hr
  obtain ⟨hsquare,hmiss,hroot,_⟩ := @hp hB hBase
  obtain ⟨order,coeff,clip,J,hclip,hJ,hdiv,_⟩ := hroot rank hr
  let L := (lineMarkQuota p : ℝ)
  let M := (sourceTrailMarkQuota (n+3) p : ℝ)
  let K := (expansionSliceQuota p : ℝ)
  let slope := s*p*(box p:ℝ)
  have hpos := zeroWalkRootMass_pos_of_escape (B := box p) (b := b) L M K slope p rank hr hb₀
    (by omega : 0 < n+3) hesc hmiss
  obtain ⟨H,hPull,hCov,hWin⟩ := stationaryZeroCurrent_of_rooted_limit (B := box p)
    L M K slope rank hr p hb₀ order coeff clip hclip J hJ
  have hdivObs a i : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, -(∑ q, H (a.1,q) i z) =
      rootedZeroReadWindow (B := box p) L M K slope Prod.snd true a i 1 (fun _ => 1) z := by
    let obs := observeZeroSigns (b := b) rank
    let F := rootedZeroReadWindow (B := box p) (b := b) L M K slope Prod.snd true a i 1 (fun _ => 1)
    have hF : Measurable F := measurable_rootedZeroReadWindow (B := box p)
      L M K slope Prod.snd (fun q => (measurable_pi_apply q).comp measurable_snd)
      true a i 1 (fun _ => 1)
    have hsum : Measurable (fun z => -(∑ q, H (a.1,q) i z)) :=
      (Finset.measurable_sum _ fun q _ => (Lp.stronglyMeasurable (H (a.1,q) i)).measurable).neg
    have hobs := observeZeroSigns_preserves (b := b) p rank hr
    change ∀ᵐ z ∂(rootedZeroSignedLaw b (n+3) p).map obs, -(∑ q, H (a.1,q) i z) = F z
    apply (ae_map_iff hobs.measurable.aemeasurable (measurableSet_eq_fun hsum hF)).mpr
    have hEq (q : Port (n+3)) : (J (a.1,q) i : _ → ℝ) =ᵐ[rootedZeroSignedLaw b (n+3) p]
        (H (a.1,q) i : _ → ℝ) ∘ obs := by
      rw [← hPull (a.1,q) i]
      exact Lp.coeFn_compMeasurePreserving _ hobs
    filter_upwards [hdiv a i,ae_all_iff.mpr hEq] with z hz heq
    change -(∑ q, H (a.1,q) i (obs z)) = F (obs z)
    rw [← Finset.sum_congr rfl (fun q _ => (heq q).trans (by rfl))]
    exact hz
  choose C hC hbound using fun i : Fin (n+3) =>
    zeroWalkCoordinateDisplacement_bound L M K slope p rank hr hb₀ hmiss hpos i (fun a => H a i)
      (fun q a => hCov q a i) order coeff clip hclip (fun a => hWin a i) (fun a => hdivObs a i)
      (fun a => hsquare a i)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro j
  let μ := zeroWalkFinitePathLaw (b := b) (B := box p) L M K slope p rank hr true j
  let D (h : ZeroWalkHistory b (n+3) (box p) j) :=
    realSite (zeroWalkHistoryPosition L M K slope j h) -
      realSite (walkCellSite (box p) 0 (zeroWalkHistoryStart j h).2)
  let A (i : Fin (n+3)) (h : ZeroWalkHistory b (n+3) (box p) j) :=
    ((zeroWalkHistoryPosition L M K slope j h i : ℝ) -
      (walkCellSite (box p) 0 (zeroWalkHistoryStart j h).2 i : ℝ))^2
  have heq (h : ZeroWalkHistory b (n+3) (box p) j) : ‖D h‖^2 = ∑ i, A i h := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [D,A,realSite,Real.norm_eq_abs]
  change Integrable (fun h => ‖D h‖^2) μ ∧ (∫ h, ‖D h‖^2 ∂μ) ≤ _ * j
  simp_rw [heq]
  have hi (i : Fin (n+3)) : Integrable (A i) μ := (hbound i j).1
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i),Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => (hbound i j).2)

theorem exists_odd_sourceZeroWalk_displacement_bound (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
          ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
            let L := (lineMarkQuota p : ℝ)
            let M := (sourceTrailMarkQuota (n+3) p : ℝ)
            let K := (expansionSliceQuota p : ℝ)
            let slope := s*p*(box p:ℝ)
            let D (h : ZeroWalkHistory b (n+3) (box p) j) :=
              realSite (zeroWalkHistoryPosition L M K slope j h) -
                realSite (walkCellSite (box p) 0 (zeroWalkHistoryStart j h).2)
            let μ := zeroWalkFinitePathLaw (b := b) (B := box p) L M K slope p rank hr true j
            Integrable (fun h => ‖D h‖^2) μ ∧ ∫ h, ‖D h‖^2 ∂μ ≤ C * j := by
  obtain ⟨b,hodd,hb,hb',s,hs,witness⟩ := exists_odd_momentFullBoxWitnessBound n
  have hb₀ : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  exact ⟨b,hodd,hb₀,s,hs,sourceZeroWalk_displacement_bound_of_witness n b hb hb' s hs witness⟩

end LorentzMirror.Homogenization
