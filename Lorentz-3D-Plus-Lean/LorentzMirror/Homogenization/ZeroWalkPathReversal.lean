import LorentzMirror.Homogenization.ZeroWalkPathStationarity

open Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- Propagate a nonnegative cylinder test through one labelled edge.
The edge is always written in its physical orientation, even when the
kernel starts at its head. -/
noncomputable def zeroWalkLabelledTransfer (L M K slope : ℝ) (forward : Bool)
    (weight : ZeroWalkLabelledEdge b d B → ℝ≥0∞)
    (g : ZeroWalkView b d B → ℝ≥0∞) (v : ZeroWalkView b d B) : ℝ≥0∞ :=
  ∫⁻ q, zeroWalkLabelledChoiceTest L M K slope forward
    (fun edge => weight edge * g (if forward then edge.2.1 else edge.1)) v q
      ∂zeroWalkPortKernel L M K slope forward v

theorem measurable_zeroWalkLabelledTransfer (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool)
    (weight : ZeroWalkLabelledEdge b d B → ℝ≥0∞) (hw : Measurable weight)
    (g : ZeroWalkView b d B → ℝ≥0∞) (hg : Measurable g) :
    Measurable (zeroWalkLabelledTransfer L M K slope forward weight g) := by
  have hproj : Measurable (fun e : ZeroWalkLabelledEdge b d B =>
      if forward then e.2.1 else e.1) := by
    cases forward
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
  exact (measurable_zeroWalkLabelledChoiceTest L M K slope p rank hr forward
    (fun edge => weight edge * g (if forward then edge.2.1 else edge.1))
    (hw.mul (hg.comp hproj))).lintegral_kernel_prod_right

/-- Exact adjoint relation on the normalized physical Palm law.
It keeps the same named port labels and physical displacement for
both kernels on each edge. -/
theorem zeroWalkLabelledTransfer_adjoint (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (weight : ZeroWalkLabelledEdge b d B → ℝ≥0∞) (hw : Measurable weight)
    (f g : ZeroWalkView b d B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ v, f v * zeroWalkLabelledTransfer L M K slope true weight g v
      ∂zeroWalkPalmLaw L M K slope p rank) =
    ∫⁻ v, g v * zeroWalkLabelledTransfer L M K slope false weight f v
      ∂zeroWalkPalmLaw L M K slope p rank := by
  let test (edge : ZeroWalkLabelledEdge b d B) := f edge.1 * weight edge * g edge.2.1
  have htest : Measurable test := ((hf.comp measurable_fst).mul hw).mul
    (hg.comp (measurable_fst.comp measurable_snd))
  let F (v : ZeroWalkView b d B) := ∫⁻ q, zeroWalkLabelledChoiceTest L M K slope true test v q
    ∂zeroWalkPortKernel L M K slope true v
  let G (v : ZeroWalkView b d B) := ∫⁻ q, zeroWalkLabelledChoiceTest L M K slope false test v q
    ∂zeroWalkPortKernel L M K slope false v
  have hF (v : ZeroWalkView b d B) : F v = f v * zeroWalkLabelledTransfer L M K slope true weight g v := by
    simp only [F,zeroWalkLabelledTransfer,lintegral_zeroWalkPortKernel,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    cases q with
    | none => simp [zeroWalkLabelledChoiceTest]
    | some q =>
      rcases he : zeroWalkChosenEndpoint L M K slope v (some q) with _ | (t | t) <;>
        simp [zeroWalkLabelledChoiceTest,he,test,mul_assoc,mul_left_comm]
  have hG (v : ZeroWalkView b d B) : G v = g v * zeroWalkLabelledTransfer L M K slope false weight f v := by
    simp only [G,zeroWalkLabelledTransfer,lintegral_zeroWalkPortKernel,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    cases q with
    | none => simp [zeroWalkLabelledChoiceTest]
    | some q =>
      rcases he : zeroWalkChosenEndpoint L M K slope v (some q) with _ | (t | t) <;>
        simp [zeroWalkLabelledChoiceTest,he,test,mul_assoc,mul_left_comm,mul_comm]
  calc
    _ = ∫⁻ v, F v ∂zeroWalkPalmLaw L M K slope p rank := lintegral_congr (fun v => (hF v).symm)
    _ = ∫⁻ v, G v ∂zeroWalkPalmLaw L M K slope p rank :=
      zeroWalkPalmLaw_labelled_reversal L M K slope p rank hr hb hmiss test htest
    _ = _ := lintegral_congr hG

/-- Reversal for a finite ordered product of physical edge tests.
The backwards experiment uses the same weights in reverse order. -/
theorem zeroWalkLabelledTransfer_reverse_product (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (weights : List (ZeroWalkLabelledEdge b d B → ℝ≥0∞)) (hw : ∀ e ∈ weights, Measurable e)
    (f g : ZeroWalkView b d B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    let A := zeroWalkLabelledTransfer (B := B) L M K slope
    (∫⁻ v, f v * (weights.foldr (A true) g) v ∂zeroWalkPalmLaw L M K slope p rank) =
    ∫⁻ v, g v * (weights.reverse.foldr (A false) f) v ∂zeroWalkPalmLaw L M K slope p rank := by
  let A := zeroWalkLabelledTransfer (b := b) (B := B) (d := d) L M K slope
  have hfold (u : List (ZeroWalkLabelledEdge b d B → ℝ≥0∞))
      (hu : ∀ e ∈ u, Measurable e) : Measurable (u.foldr (A true) g) := by
    induction u with
    | nil => exact hg
    | cons e es ih =>
      exact measurable_zeroWalkLabelledTransfer L M K slope p rank hr true e
        (hu e (List.mem_cons_self ..)) _ (ih (fun e he => hu e (List.mem_cons_of_mem _ he)))
  change (∫⁻ v, f v * (weights.foldr (A true) g) v ∂zeroWalkPalmLaw L M K slope p rank) = _
  induction weights generalizing f with
  | nil => simp [mul_comm]
  | cons w ws ih =>
    have hws : ∀ e ∈ ws, Measurable e := fun e he => hw e (List.mem_cons_of_mem _ he)
    have hW : Measurable w := hw w (List.mem_cons_self ..)
    have hf' : Measurable (A false w f) := measurable_zeroWalkLabelledTransfer L M K slope p rank hr false
      w hW f hf
    simp only [List.foldr_cons,List.reverse_cons,List.foldr_append,List.foldr_nil]
    calc
      _ = ∫⁻ v, (A false w f) v * (ws.foldr (A true) g) v ∂zeroWalkPalmLaw L M K slope p rank := by
        simpa only [mul_comm] using zeroWalkLabelledTransfer_adjoint L M K slope p rank hr hb hmiss
          w hW f (ws.foldr (A true) g) hf (hfold ws hws)
      _ = _ := ih hws (A false w f) hf'

noncomputable def zeroWalkHistoryProduct (L M K slope : ℝ) (forward : Bool)
    (weights : ℕ → ZeroWalkLabelledEdge b d B → ℝ≥0∞) (f : ZeroWalkView b d B → ℝ≥0∞) :
    (n : ℕ) → ZeroWalkHistory b d B n → ℝ≥0∞
  | 0, v => f v
  | n+1, h => zeroWalkHistoryProduct L M K slope forward weights f n h.1 *
    zeroWalkLabelledChoiceTest L M K slope forward (weights n)
      (zeroWalkHistoryView L M K slope n h.1) h.2

theorem measurable_zeroWalkHistoryProduct (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool)
    (weights : ℕ → ZeroWalkLabelledEdge b d B → ℝ≥0∞) (hw : ∀ n, Measurable (weights n))
    (f : ZeroWalkView b d B → ℝ≥0∞) (hf : Measurable f) (n : ℕ) :
    Measurable (zeroWalkHistoryProduct L M K slope forward weights f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have hv : Measurable (fun h : ZeroWalkHistory b d B n × Option (Port d) =>
      zeroWalkHistoryView L M K slope n h.1) :=
      (measurable_zeroWalkHistoryView L M K slope p rank hr n).comp measurable_fst
    exact (ih.comp measurable_fst).mul
      ((measurable_zeroWalkLabelledChoiceTest L M K slope p rank hr forward _ (hw n)).comp
        (hv.prodMk measurable_snd))

/-- Successive labelled transfer operators give exactly the integrals
of finite physical path cylinder products under the sampling law. -/
theorem lintegral_zeroWalkHistoryProduct (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (weights : ℕ → ZeroWalkLabelledEdge b d B → ℝ≥0∞) (hw : ∀ n, Measurable (weights n))
    (f g : ZeroWalkView b d B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    (∫⁻ h, zeroWalkHistoryProduct L M K slope forward weights f n h * g (zeroWalkHistoryView L M K slope n h)
      ∂zeroWalkFinitePathLaw L M K slope p rank hr forward n) =
    ∫⁻ v, f v * (((List.range n).map weights).foldr
        (zeroWalkLabelledTransfer L M K slope forward) g) v ∂zeroWalkPalmLaw L M K slope p rank := by
  let A := zeroWalkLabelledTransfer (B := B) (b := b) (d := d) L M K slope forward
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have hNext : Measurable (A (weights n) g) :=
      measurable_zeroWalkLabelledTransfer L M K slope p rank hr forward _ (hw n) g hg
    let F (h : ZeroWalkHistory b d B (n+1)) :=
      zeroWalkHistoryProduct L M K slope forward weights f (n+1) h *
        g (zeroWalkHistoryView L M K slope (n+1) h)
    have hF : Measurable F :=
      (measurable_zeroWalkHistoryProduct L M K slope p rank hr forward weights hw f hf (n+1)).mul
        (hg.comp (measurable_zeroWalkHistoryView L M K slope p rank hr (n+1)))
    change (∫⁻ h, F h ∂zeroWalkFinitePathLaw L M K slope p rank hr forward (n+1)) = _
    rw [lintegral_zeroWalkFinitePathLaw_succ L M K slope p rank hr forward hpos n F hF]
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.foldr_append,
      List.foldr_cons,List.foldr_nil]
    refine (lintegral_congr ?_).trans (ih (A (weights n) g) hNext)
    intro past
    let v := zeroWalkHistoryView L M K slope n past
    let r := zeroWalkHistoryProduct L M K slope forward weights f n past
    change (∑ q, zeroWalkPortWeight L M K slope forward v q *
      (r * zeroWalkLabelledChoiceTest L M K slope forward (weights n) v q *
        g (zeroWalkMove L M K slope v q))) = r * A (weights n) g v
    simp only [A,zeroWalkLabelledTransfer,lintegral_zeroWalkPortKernel,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    cases q with
    | none => simp [zeroWalkLabelledChoiceTest]
    | some q =>
      rcases he : zeroWalkChosenEndpoint L M K slope v (some q) with _ | (a | a)
      · simp [zeroWalkLabelledChoiceTest,he]
      · cases forward <;> simp [zeroWalkLabelledChoiceTest,zeroWalkMove,he,mul_assoc,mul_left_comm,mul_comm]
      · simp [zeroWalkLabelledChoiceTest,he]

/-- The actual forward and reverse finite sampling laws agree on
reversed products of arbitrary nonnegative measurable physical edge
tests, including tests of the two terminal views. -/
theorem zeroWalkFinitePathLaw_reverse_product (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (weights reverseWeights : ℕ → ZeroWalkLabelledEdge b d B → ℝ≥0∞)
    (hw : ∀ n, Measurable (weights n)) (hrev : ∀ n, Measurable (reverseWeights n))
    (f g : ZeroWalkView b d B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (n : ℕ)
    (horder : (List.range n).map reverseWeights = ((List.range n).map weights).reverse) :
    (∫⁻ h, zeroWalkHistoryProduct L M K slope true weights f n h * g (zeroWalkHistoryView L M K slope n h)
      ∂zeroWalkFinitePathLaw L M K slope p rank hr true n) =
    ∫⁻ h, zeroWalkHistoryProduct L M K slope false reverseWeights g n h * f (zeroWalkHistoryView L M K slope n h)
      ∂zeroWalkFinitePathLaw L M K slope p rank hr false n := by
  rw [lintegral_zeroWalkHistoryProduct L M K slope p rank hr true hpos weights hw f g hf hg n,
    lintegral_zeroWalkHistoryProduct L M K slope p rank hr false hpos reverseWeights hrev g f hg hf n,
    horder]
  exact zeroWalkLabelledTransfer_reverse_product L M K slope p rank hr hb hmiss _ (fun _ h => by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact hw k) f g hf hg

private theorem ae_zeroWalkPalmLaw_of_degree (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (P : ZeroWalkView b d B → Prop) (hP : MeasurableSet {v | P v})
    (h : ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ t : AmbientCell d B,
      zeroWalkDegree L M K slope t z ≠ 0 → P (z,t)) :
    ∀ᵐ v ∂zeroWalkPalmLaw L M K slope p rank, P v := by
  let degree (v : ZeroWalkView b d B) := (zeroWalkDegree L M K slope v.2 v.1 : ℝ≥0∞)
  have hm : Measurable degree := by
    simp_rw [degree,zeroWalkDegree_eq_out L M K slope]
    exact measurable_from_nat.comp (measurable_zeroWalkPorts_card L M K slope true)
  have hcond : MeasurableSet {v | degree v ≠ 0 → P v} := by
    convert (measurableSet_eq_fun hm (measurable_const (a := (0 : ℝ≥0∞)))).union hP using 1
    ext v
    simp [imp_iff_not_or]
  unfold zeroWalkPalmLaw
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff hm).mpr
  apply (Measure.ae_prod_iff_ae_ae hcond).mpr
  filter_upwards [h] with z hz
  exact Eventually.of_forall fun t ht => hz t (fun hzero => ht (by simp [degree,hzero]))

private theorem ae_zeroWalkPortKernel_of_weight (L M K slope : ℝ) (forward : Bool)
    (v : ZeroWalkView b d B) (P : Option (Port d) → Prop)
    (h : ∀ q, zeroWalkPortWeight L M K slope forward v q ≠ 0 → P q) :
    ∀ᵐ q ∂zeroWalkPortKernel L M K slope forward v, P q := by
  rw [zeroWalkPortKernel,Kernel.withDensity_apply _
    (measurable_zeroWalkPortWeight L M K slope forward),Kernel.const_apply]
  exact (ae_withDensity_iff (measurable_of_countable _)).mpr (Eventually.of_forall h)

/-- No idle choices or missing routes have positive mass in the
stationary experiment. Thus the constant edge cylinder really is
the constant one on physical paths. -/
theorem ae_zeroWalkPalmLaw_choiceTest_one (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) :
    ∀ᵐ e ∂(zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank ⊗ₘ
      zeroWalkPortKernel L M K slope forward),
      zeroWalkLabelledChoiceTest L M K slope forward (fun _ => 1) e.1 e.2 = 1 := by
  let test := zeroWalkLabelledChoiceTest (B := B) (b := b) (d := d) L M K slope forward (fun _ => 1)
  have ht : Measurable (Function.uncurry test) :=
    measurable_zeroWalkLabelledChoiceTest L M K slope p rank hr forward _ measurable_const
  apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun ht measurable_const)
  let P (v : ZeroWalkView b d B) :=
    ∀ q, zeroWalkPortWeight L M K slope forward v q ≠ 0 → test v q = 1
  have hP : MeasurableSet {v | P v} := by
    have hq (q : Option (Port d)) :
        MeasurableSet {v : ZeroWalkView b d B |
          zeroWalkPortWeight L M K slope forward v q ≠ 0 → test v q = 1} := by
      convert (measurableSet_eq_fun ((measurable_zeroWalkPortWeight L M K slope forward).comp
        (measurable_id.prodMk (measurable_const (a := q)))) (measurable_const (a := (0 : ℝ≥0∞)))).union
        (measurableSet_eq_fun (ht.comp (measurable_id.prodMk (measurable_const (a := q))))
          (measurable_const (a := (1 : ℝ≥0∞)))) using 1
      ext v
      simp [imp_iff_not_or]
    convert MeasurableSet.iInter hq using 1
    ext v
    simp [P]
  have hor : ∀ᵐ v ∂zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank, P v := by
    apply ae_zeroWalkPalmLaw_of_degree L M K slope p rank P hP
    filter_upwards [zeroWalkDegree_eq_in_ae (B := B) (b := b) L M K slope p rank hr,
      ae_zeroObservedEnd_reciprocal (B := B) L M K slope rank hr p hb hmiss] with z hz hEnd
    intro t hdeg q hq
    have hcard : (zeroWalkPorts L M K slope forward (z,t)).card ≠ 0 := by
      cases forward
      · simpa only [← hz t] using hdeg
      · exact hdeg
    cases q with
    | none => exact False.elim (hq (by simp only [zeroWalkPortWeight,if_neg hcard]))
    | some port =>
      have ha : port ∈ zeroWalkPorts L M K slope forward (z,t) := by
        by_contra he
        exact hq (by simp only [zeroWalkPortWeight,if_neg he])
      let a := walkCellState 0 (t,port)
      have hactive : a.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2)
          (zeroSampleCore (B := B) L M K slope z.1) a.1 := by
        cases forward <;> exact (Finset.mem_filter.mp ha).2.1
      obtain ⟨endpoint,_,he,_,_⟩ := hEnd a hactive
      change zeroWalkChosenEndpoint L M K slope (z,t) (some port) = some (.inl endpoint) at he
      simp [test,zeroWalkLabelledChoiceTest,he]
  exact hor.mono (fun v hv => ae_zeroWalkPortKernel_of_weight L M K slope forward v _ hv)

theorem ae_zeroWalkPalmLaw_forward_join (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0) :
    ∀ᵐ e ∂(zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank ⊗ₘ
      zeroWalkPortKernel L M K slope true),
      ∃ q : Port d, ∃ t : State d, e.2 = some q ∧
        zeroOrientedJoin (B := B) L M K slope (walkCellState 0 (e.1.2,q)) t e.1.1 := by
  have hweight :
      ∀ᵐ e ∂(zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank ⊗ₘ
        zeroWalkPortKernel L M K slope true), zeroWalkPortWeight L M K slope true e.1 e.2 ≠ 0 := by
    apply Measure.ae_compProd_of_ae_ae
    · exact (measurableSet_eq_fun (measurable_zeroWalkPortWeight L M K slope true) measurable_const).compl
    · exact Eventually.of_forall fun v => ae_zeroWalkPortKernel_of_weight L M K slope true v _ (fun _ h => h)
  filter_upwards [hweight,ae_zeroWalkPalmLaw_choiceTest_one (B := B) (b := b)
    L M K slope p rank hr hb hmiss true] with e hw he
  rcases e with ⟨v,_ | q⟩
  · simp [zeroWalkLabelledChoiceTest] at he
  · have ha : q ∈ zeroWalkPorts L M K slope true v := by
      by_contra hn
      exact hw (by simp [zeroWalkPortWeight,hn])
    have hout : zeroOutgoing (B := B) L M K slope (walkCellState 0 (v.2,q)) v.1 :=
      (Finset.mem_filter.mp ha).2
    rcases hend : zeroWalkChosenEndpoint L M K slope v (some q) with _ | (t | t)
    · simp [zeroWalkLabelledChoiceTest,hend] at he
    · exact ⟨q,t,rfl,hout,hend⟩
    · simp [zeroWalkLabelledChoiceTest,hend] at he

end LorentzMirror.Homogenization
