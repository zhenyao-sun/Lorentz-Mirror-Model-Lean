import LorentzMirror.Homogenization.ZeroWalkFinitePath

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

private theorem zeroWalkDegree_mul_expect_congr (L M K slope : ℝ) (forward : Bool)
    (v : ZeroWalkView b d B)
    (hdeg : zeroWalkDegree L M K slope v.2 v.1 = (zeroWalkPorts L M K slope forward v).card)
    (f g : Option (Port d) → ℝ≥0∞)
    (h : ∀ q ∈ zeroWalkPorts L M K slope forward v, f (some q) = g (some q)) :
    (zeroWalkDegree L M K slope v.2 v.1 : ℝ≥0∞) *
      (∫⁻ q, f q ∂zeroWalkPortKernel L M K slope forward v) =
    (zeroWalkDegree L M K slope v.2 v.1 : ℝ≥0∞) *
      (∫⁻ q, g q ∂zeroWalkPortKernel L M K slope forward v) := by
  rw [hdeg]
  by_cases hcard : (zeroWalkPorts L M K slope forward v).card = 0
  · simp [hcard]
  · simp only [lintegral_zeroWalkPortKernel,Fintype.sum_option,zeroWalkPortWeight,hcard,ite_false,
      zero_mul,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q ∈ zeroWalkPorts L M K slope forward v
    · simp [hq,h q hq]
    · simp [hq]

/-- The two marginal views of the actual port-sampling experiment
are Palm distributed. This includes the walk which chooses an
incoming dart and traverses it backwards. -/
theorem zeroWalkPalmLaw_move_stationary (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (test : ZeroWalkView b d B → ℝ≥0∞) (htest : Measurable test) :
    (∫⁻ v, ∫⁻ q, test (zeroWalkMove L M K slope v q) ∂zeroWalkPortKernel L M K slope forward v
      ∂zeroWalkPalmLaw L M K slope p rank) =
    ∫⁻ v, test v ∂zeroWalkPalmLaw L M K slope p rank := by
  let evaluate (head : Bool) (e : ZeroWalkLabelledEdge b d B) :=
    if head then test e.2.1 else test e.1
  have heval head : Measurable (evaluate head) := by
    cases head
    · exact htest.comp measurable_fst
    · exact htest.comp (measurable_fst.comp measurable_snd)
  let T (direction : Bool) (f : ZeroWalkView b d B → Option (Port d) → ℝ≥0∞)
      (v : ZeroWalkView b d B) :=
    ∫⁻ q, f v q ∂zeroWalkPortKernel L M K slope direction v
  have hT (direction : Bool) (f : ZeroWalkView b d B → Option (Port d) → ℝ≥0∞)
      (hf : Measurable (Function.uncurry f)) : Measurable (T direction f) :=
    hf.lintegral_kernel_prod_right
  have hsame (direction head : Bool) (f : ZeroWalkView b d B → Option (Port d) → ℝ≥0∞)
      (hf : Measurable (Function.uncurry f))
      (heq : ∀ (v : ZeroWalkView b d B) q a,
        zeroWalkChosenEndpoint L M K slope v (some q) = some (.inl a) →
        f v (some q) = zeroWalkLabelledChoiceTest L M K slope direction (evaluate head) v (some q)) :
      (∫⁻ v, T direction f v ∂zeroWalkPalmLaw L M K slope p rank) =
        ∫⁻ v, T direction (zeroWalkLabelledChoiceTest L M K slope direction (evaluate head)) v
          ∂zeroWalkPalmLaw L M K slope p rank := by
    rw [lintegral_zeroWalkPalmLaw L M K slope p rank _ (hT _ _ hf),
      lintegral_zeroWalkPalmLaw L M K slope p rank _
        (hT _ _ (measurable_zeroWalkLabelledChoiceTest _ _ _ _ p rank hr direction _ (heval head)))]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [zeroWalkDegree_eq_in_ae (B := B) (b := b) L M K slope p rank hr,
      ae_zeroObservedEnd_reciprocal (B := B) L M K slope rank hr p hb hmiss] with z hb' hz
    apply Finset.sum_congr rfl
    intro t _
    apply zeroWalkDegree_mul_expect_congr L M K slope direction (z,t)
    · cases direction
      · exact hb' t
      · exact zeroWalkDegree_eq_out L M K slope (z,t)
    · intro q hq
      have hactive : (walkCellState 0 (t,q)).2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2)
          (zeroSampleCore (B := B) L M K slope z.1) (walkCellState 0 (t,q)).1 := by
        cases direction
        · exact (Finset.mem_filter.mp hq).2.1
        · exact (Finset.mem_filter.mp hq).2.1
      obtain ⟨a,_,ha,_,_⟩ := hz (walkCellState 0 (t,q)) hactive
      exact heq (z,t) q a ha
  have hmove : Measurable (Function.uncurry (fun v q => test (zeroWalkMove L M K slope v q))) :=
    htest.comp (measurable_zeroWalkMove L M K slope p rank hr)
  have hstart : Measurable (Function.uncurry (fun (v : ZeroWalkView b d B) (_ : Option (Port d)) => test v)) :=
    htest.comp measurable_fst
  have hconst direction (v : ZeroWalkView b d B) : T direction (fun v _ => test v) v = test v := by
    simp [T,lintegral_const]
  change (∫⁻ v, T forward (fun v q => test (zeroWalkMove L M K slope v q)) v
    ∂zeroWalkPalmLaw L M K slope p rank) = _
  calc
    _ = ∫⁻ v, T forward (zeroWalkLabelledChoiceTest L M K slope forward (evaluate forward)) v
        ∂zeroWalkPalmLaw L M K slope p rank := by
      apply hsame _ _ _ hmove
      intro v q a ha
      cases forward <;> simp [zeroWalkMove,zeroWalkLabelledChoiceTest,ha,evaluate]
    _ = ∫⁻ v, T (!forward) (zeroWalkLabelledChoiceTest L M K slope (!forward) (evaluate forward)) v
        ∂zeroWalkPalmLaw L M K slope p rank := by
      cases forward
      · exact (zeroWalkPalmLaw_labelled_reversal L M K slope p rank hr hb hmiss _ (heval false)).symm
      · exact zeroWalkPalmLaw_labelled_reversal L M K slope p rank hr hb hmiss _ (heval true)
    _ = ∫⁻ v, T (!forward) (fun v _ => test v) v ∂zeroWalkPalmLaw L M K slope p rank := by
      symm
      apply hsame _ _ _ hstart
      intro v q a ha
      cases forward <;> simp [zeroWalkLabelledChoiceTest,ha,evaluate]
    _ = _ := lintegral_congr (hconst (!forward))

theorem zeroWalkFinitePathLaw_view (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank) (n : ℕ) :
    MeasurePreserving (zeroWalkHistoryView (b := b) (B := B) L M K slope n)
      (zeroWalkFinitePathLaw L M K slope p rank hr forward n) (zeroWalkPalmLaw L M K slope p rank) := by
  refine ⟨measurable_zeroWalkHistoryView L M K slope p rank hr n,?_⟩
  apply Measure.ext_of_lintegral
  intro test htest
  rw [lintegral_map htest (measurable_zeroWalkHistoryView L M K slope p rank hr n)]
  induction n generalizing test with
  | zero => rfl
  | succ n ih =>
    rw [lintegral_zeroWalkFinitePathLaw_succ L M K slope p rank hr forward hpos n
      (fun h => test (zeroWalkHistoryView L M K slope (n+1) h))
      (htest.comp (measurable_zeroWalkHistoryView L M K slope p rank hr (n+1)))]
    let F (v : ZeroWalkView b d B) :=
      ∫⁻ q, test (zeroWalkMove L M K slope v q) ∂zeroWalkPortKernel L M K slope forward v
    have hm : Measurable (Function.uncurry (fun (v : ZeroWalkView b d B) q =>
        test (zeroWalkMove L M K slope v q))) :=
      htest.comp (measurable_zeroWalkMove L M K slope p rank hr)
    have hF : Measurable F := hm.lintegral_kernel_prod_right
    simp_rw [← lintegral_zeroWalkPortKernel]
    exact (ih F hF).trans (zeroWalkPalmLaw_move_stationary L M K slope p rank hr hb hmiss forward test htest)

end LorentzMirror.Homogenization
