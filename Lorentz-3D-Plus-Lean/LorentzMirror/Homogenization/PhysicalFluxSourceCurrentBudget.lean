import LorentzMirror.Homogenization.PhysicalFluxSourceCharge

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- A stationary current approximated by bounded windows has a
terminal-source energy bound in terms of the true cut rate and
the mean-square current-window discrepancy. -/
theorem positiveObservedSourceTransport_currentSq_le
    (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (ref : Port d)
    (J P : State d → RootedSignedSample b d → ℝ)
    (hJ : ∀ a, Measurable (J a)) (hP : ∀ a, Measurable (P a))
    (hcov : ∀ q a, ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      J a (shiftPositiveObserved (B := B) q z) = J (shiftState (cellOffset B q) a) z)
    (C : ℝ) (hC : ∀ a z, |P a z| ≤ C) :
    (∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
      (fun a z => ENNReal.ofReal ((J a z)^2)) 0 r z ∂positiveObservedLaw b d p rate rank) ≤
      ENNReal.ofReal (2*C^2) * ((Fintype.card (WalkCellPort d B) : ℝ≥0∞) *
        ENNReal.ofReal (rate : ℝ)) +
      2 * ∑ a : WalkCellPort d B, ∫⁻ z,
        ENNReal.ofReal ((J (walkCellState 0 a) z - P (walkCellState 0 a) z)^2)
          ∂positiveObservedLaw b d p rate rank := by
  let μ := positiveObservedLaw b d p rate rank
  let E (a : WalkCellPort d B) := {z : RootedSignedSample b d |
    ∃ s, positiveObservedSourceJoin (B := B) L M K h s (walkCellState 0 a) z}
  let U (a : WalkCellPort d B) (z : RootedSignedSample b d) : ℝ≥0∞ := if z ∈ E a then 1 else 0
  let V (a : WalkCellPort d B) (z : RootedSignedSample b d) : ℝ≥0∞ :=
    ENNReal.ofReal ((J (walkCellState 0 a) z - P (walkCellState 0 a) z)^2)
  have hU (a : WalkCellPort d B) : Measurable (U a) := by
    have he : MeasurableSet (E a) := by
      unfold E
      rw [show {z : RootedSignedSample b d | ∃ s, positiveObservedSourceJoin (B := B) L M K h s
          (walkCellState 0 a) z} = ⋃ s : State d,
        {z | positiveObservedSourceJoin (B := B) L M K h s (walkCellState 0 a) z}
        from by ext z; simp]
      exact MeasurableSet.iUnion fun s => measurableSet_positiveObservedSourceJoin L M K h s _
    exact measurable_const.ite he measurable_const
  have hV (a : WalkCellPort d B) : Measurable (V a) := (((hJ _).sub (hP _)).pow_const 2).ennreal_ofReal
  have hW (a : State d) : Measurable (fun z => ENNReal.ofReal ((J a z)^2)) :=
    ((hJ a).pow_const 2).ennreal_ofReal
  have hWcov (q : Site d) (a : State d) : ∀ᵐ z ∂μ,
      ENNReal.ofReal ((J a (shiftPositiveObserved (B := B) q z))^2) =
      ENNReal.ofReal ((J (shiftState (cellOffset B q) a) z)^2) :=
    (hcov q a).mono fun _ hx => congrArg (fun x : ℝ => ENNReal.ofReal (x^2)) hx
  rw [positiveObservedSourceTransport_lintegral_eq (B := B) L M K h p rate hpos rank hr hb ref _ hW hWcov]
  have hdom (a : WalkCellPort d B) (z : RootedSignedSample b d) :
      (if z ∈ E a then ENNReal.ofReal ((J (walkCellState 0 a) z)^2) else 0) ≤
      ENNReal.ofReal (2*C^2) * U a z + 2 * V a z := by
    by_cases hz : z ∈ E a
    · rw [if_pos hz,show U a z = 1 from if_pos hz,mul_one]
      let j := J (walkCellState 0 a) z
      let w := P (walkCellState 0 a) z
      have hw : w^2 ≤ C^2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _) 2
      have he : j^2 ≤ 2*C^2 + 2*(j-w)^2 := by nlinarith [sq_nonneg (j-2*w)]
      change ENNReal.ofReal (j^2) ≤ ENNReal.ofReal (2*C^2) + 2 * ENNReal.ofReal ((j-w)^2)
      have hh := ENNReal.ofReal_le_ofReal he
      rw [ENNReal.ofReal_add (by positivity) (by positivity)] at hh
      simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hh ⊢
      exact hh
    · rw [if_neg hz]
      exact zero_le
  calc
    _ ≤ ∫⁻ z, (∑ a, (ENNReal.ofReal (2*C^2) * U a z + 2 * V a z)) ∂μ :=
      lintegral_mono fun z => Finset.sum_le_sum fun a _ => hdom a z
    _ = ENNReal.ofReal (2*C^2) * (∫⁻ z, ∑ a, U a z ∂μ) + 2 * ∑ a, ∫⁻ z, V a z ∂μ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum]
      have h₁ : Measurable (fun z => ENNReal.ofReal (2*C^2) * ∑ a, U a z) :=
        measurable_const.mul (Finset.measurable_sum _ fun a _ => hU a)
      rw [lintegral_add_left h₁,lintegral_const_mul _ (Finset.measurable_sum _ fun a _ => hU a),
        lintegral_const_mul _ (Finset.measurable_sum _ fun a _ => hV a),
        lintegral_finsetSum _ (fun a _ => hV a)]
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl
      (positiveObserved_incomingSource_count_lintegral_le (B := B) L M K h p rate hpos rank hr hb ref)) le_rfl

/-- The actual terminal-source current energy disappears at
vanishing cut rate. Its squared error at the physical receiving
slots is controlled uniformly by the original current windows. -/
theorem positiveObservedSourceTransport_currentSq_tendsto_zero
    (L M K h p : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (ref : Port d)
    (J : ℕ → State d → RootedSignedSample b d → ℝ)
    (P : ℕ → ℕ → State d → RootedSignedSample b d → ℝ)
    (hJ : ∀ n a, Measurable (J n a)) (hP : ∀ n k a, Measurable (P n k a))
    (hcov : ∀ n q a, ∀ᵐ z ∂positiveObservedLaw b d p (rates n) rank,
      J n a (shiftPositiveObserved (B := B) q z) = J n (shiftState (cellOffset B q) a) z)
    (C : ℕ → ℝ) (hC : ∀ n k a z, |P n k a z| ≤ C k)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (herr : ∀ n k a, (∫⁻ z, ENNReal.ofReal ((J n a z - P n k a z)^2)
      ∂positiveObservedLaw b d p (rates n) rank) ≤ δ k) :
    Tendsto (fun n => ∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
      (fun a z => ENNReal.ofReal ((J n a z)^2)) 0 r z ∂positiveObservedLaw b d p (rates n) rank)
      atTop (𝓝 0) := by
  let Q := (Fintype.card (WalkCellPort d B) : ℝ≥0∞)
  let H (n : ℕ) := ∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
    (fun a z => ENNReal.ofReal ((J n a z)^2)) 0 r z ∂positiveObservedLaw b d p (rates n) rank
  have hbound (n k : ℕ) : H n ≤ ENNReal.ofReal (2*(C k)^2) * Q * ENNReal.ofReal (rates n : ℝ) +
      (2*Q) * δ k := by
    refine (positiveObservedSourceTransport_currentSq_le (B := B) L M K h p (rates n) (hpos n)
      rank hr hb ref (J n) (P n k) (hJ n) (hP n k) (hcov n) (C k) (hC n k)).trans ?_
    rw [mul_assoc,mul_assoc]
    apply add_le_add le_rfl
    apply mul_le_mul' le_rfl
    calc
      _ ≤ ∑ _a : WalkCellPort d B, δ k := Finset.sum_le_sum fun a _ => herr n k _
      _ = _ := by simp [Q,nsmul_eq_mul]
  have hQ : Q ≠ ∞ := ENNReal.natCast_ne_top _
  have hsmall : Tendsto (fun k => (2*Q) * δ k) atTop (𝓝 0) := by
    have hc : (2*Q) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hQ
    simpa only [Function.comp_def,mul_zero] using ((ENNReal.continuous_const_mul hc).tendsto 0).comp hδ
  have hl k : Tendsto (fun n => ENNReal.ofReal (2*(C k)^2) * Q * ENNReal.ofReal (rates n : ℝ)) atTop (𝓝 0) := by
    have hc : ENNReal.ofReal (2*(C k)^2) * Q ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ
    have hr : Tendsto (fun n => ENNReal.ofReal (rates n : ℝ)) atTop (𝓝 0) := by
      change Tendsto (ENNReal.ofReal ∘ fun n => (rates n : ℝ)) atTop (𝓝 0)
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using
      ((ENNReal.continuous_const_mul hc).tendsto 0).comp hr
  change Tendsto H atTop (𝓝 0)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro y hy
  let e := min y 1
  have he : 0 < e := lt_min hy zero_lt_one
  have hhalf : 0 < e/2 := ENNReal.div_pos he.ne' (by norm_num)
  obtain ⟨k,hk⟩ := (ENNReal.tendsto_nhds_zero.mp hsmall _ hhalf).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hl k) _ hhalf] with n hn
  exact (hbound n k).trans ((add_le_add hn hk).trans
    (by rw [ENNReal.add_halves]; exact min_le_left _ _))

theorem lintegral_sq_ofReal_eq_eLpNorm_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → ℝ) (hF : Measurable F) :
    (∫⁻ z, ENNReal.ofReal ((F z)^2) ∂μ) = (eLpNorm F 2 μ)^2 := by
  have he (z : Ω) : ENNReal.ofReal ((F z)^2) = ‖F z‖ₑ ^ (2 : ℝ) := by
    rw [ENNReal.rpow_ofNat,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  simp_rw [he]
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hF.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0:ℝ) < 2),ENNReal.rpow_ofNat]

/-- Terminal current energy vanishes for the actual positive
resolvent limits on the original physical law. Stationary
representatives retain the exact rooted readout, and their window
errors are the given original strong resolvent errors. -/
theorem exists_stationaryPositiveObserved_currentTerminalSq_tendsto_zero
    (L M K h p : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (ref : Port d)
    (N : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (J : (n : ℕ) → State d → Fin d → Lp ℝ 2 (rootedSignedLaw b d p (rates n)))
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (hJ : ∀ n j a i, eLpNorm ((J n a i : _ → ℝ) - clipIncidenceCurrent (clip j) ∘
      rootedInfinitePolynomialAt (B := B) L M K h rank a i (N j) (c j))
      2 (rootedSignedLaw b d p (rates n)) ≤ δ j) :
    ∃ H : (n : ℕ) → State d → Fin d → Lp ℝ 2 (positiveObservedLaw b d p (rates n) rank),
      (∀ n a i, Lp.compMeasurePreserving (observePositiveSigns rank)
        (observePositiveSigns_preserves p (rates n) rank) (H n a i) = J n a i) ∧
      (∀ n q a i, Lp.compMeasurePreserving (shiftPositiveObserved (B := B) q)
        (shiftPositiveObserved_preserves (B := B) p (rates n) (hpos n) hb q rank hr) (H n a i) =
          H n (shiftState (cellOffset B q) a) i) ∧
      ∀ i,
        Tendsto (fun n => ∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
          (fun a z => ENNReal.ofReal ((H n a i z)^2)) 0 r z
            ∂positiveObservedLaw b d p (rates n) rank) atTop (𝓝 0) := by
  have hl n a i : Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
      rootedInfinitePolynomialAt (B := B) L M K h rank a i (N j) (c j)) - (J n a i : _ → ℝ))
        2 (rootedSignedLaw b d p (rates n))) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hδ ε hε] with j hj
    rw [eLpNorm_sub_comm]
    exact (hJ n j a i).trans hj
  have hx n := stationaryPositiveCurrent_of_rooted_limit (B := B) L M K h p rank hr hb
    (rates n) (hpos n) N c clip hclip (J n) (hl n)
  choose H hH using hx
  refine ⟨H,fun n => (hH n).1,fun n => (hH n).2.1,?_⟩
  intro i
  let P (n j : ℕ) (a : State d) := clipIncidenceCurrent (clip j) ∘
    positiveObservedPolynomial (B := B) (b := b) L M K h a i (N j) (c j)
  have hP (n j : ℕ) (a : State d) : Measurable (P n j a) :=
    (lipschitz_clipIncidenceCurrent (clip j)).continuous.measurable.comp
      (measurable_positiveObservedPolynomial (B := B) L M K h a i (N j) (c j))
  have hco (n : ℕ) (q : Site d) (a : State d) : ∀ᵐ z ∂positiveObservedLaw b d p (rates n) rank,
      H n a i (shiftPositiveObserved (B := B) q z) = H n (shiftState (cellOffset B q) a) i z := by
    have he := Lp.coeFn_compMeasurePreserving (H n a i)
      (shiftPositiveObserved_preserves (B := B) p (rates n) (hpos n) hb q rank hr)
    rw [(hH n).2.1 q a i] at he
    exact he.symm
  have herr n j a : (∫⁻ z, ENNReal.ofReal ((H n a i z - P n j a z)^2)
      ∂positiveObservedLaw b d p (rates n) rank) ≤ (δ j)^2 := by
    let ν := positiveObservedLaw b d p (rates n) rank
    let F := (H n a i : RootedSignedSample b d → ℝ) - P n j a
    have hF : Measurable F := (Lp.stronglyMeasurable _).measurable.sub (hP n j a)
    change (∫⁻ z, ENNReal.ofReal ((F z)^2) ∂ν) ≤ (δ j)^2
    rw [lintegral_sq_ofReal_eq_eLpNorm_sq ν F hF]
    apply pow_le_pow_left' _ 2
    let obs := observePositiveSigns (b := b) rank
    have hp := observePositiveSigns_preserves (b := b) p (rates n) rank
    have hh := Lp.coeFn_compMeasurePreserving (H n a i) hp
    rw [(hH n).1 a i] at hh
    have he : ∀ z, P n j a (obs z) = (clipIncidenceCurrent (clip j) ∘
       rootedInfinitePolynomialAt (B := B) (b := b) L M K h rank a i (N j) (c j)) z := by
      intro z
      simp [P,obs,positiveObservedPolynomial,rootedInfinitePolynomialAt,positiveObservedReport_pullback]
    rw [← eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hp]
    refine le_trans ?_ (hJ n j a i)
    apply le_of_eq
    apply eLpNorm_congr_ae
    filter_upwards [hh] with z hz
    change H n a i (obs z) - P n j a (obs z) = _
    exact congrArg₂ (· - ·) hz.symm (he z)
  exact positiveObservedSourceTransport_currentSq_tendsto_zero (B := B)
    L M K h p rates hpos hlim rank hr hb ref (fun n a z => H n a i z) P
    (fun n a => (Lp.stronglyMeasurable (H n a i)).measurable) hP hco clip
    (fun n j a z => abs_clipIncidenceCurrent_le (hclip j) _)
    (fun j => (δ j)^2) (by simpa only [Function.comp_def,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((ENNReal.continuous_pow 2).tendsto 0).comp hδ) herr

theorem exists_positiveObserved_currentTerminalSq_tendsto_zero
    (L M K h p : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (ref : Port d)
    (N : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (J : (n : ℕ) → State d → Fin d → Lp ℝ 2 (rootedSignedLaw b d p (rates n)))
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (hJ : ∀ n j a i, eLpNorm ((J n a i : _ → ℝ) - clipIncidenceCurrent (clip j) ∘
      rootedInfinitePolynomialAt (B := B) L M K h rank a i (N j) (c j))
      2 (rootedSignedLaw b d p (rates n)) ≤ δ j) :
    ∃ H : (n : ℕ) → State d → Fin d → Lp ℝ 2 (positiveObservedLaw b d p (rates n) rank),
      (∀ n a i, Lp.compMeasurePreserving (observePositiveSigns rank)
        (observePositiveSigns_preserves p (rates n) rank) (H n a i) = J n a i) ∧
      ∀ i,
        Tendsto (fun n => ∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
          (fun a z => ENNReal.ofReal ((H n a i z)^2)) 0 r z
            ∂positiveObservedLaw b d p (rates n) rank) atTop (𝓝 0) := by
  obtain ⟨H,hpull,_,hlim⟩ := exists_stationaryPositiveObserved_currentTerminalSq_tendsto_zero
    (B := B) L M K h p rates hpos hlim rank hr hb ref N c clip hclip J δ hδ hJ
  exact ⟨H,hpull,hlim⟩

/-- The first core receiving label of an actual terminal source
carries its current square. Inactive and direct cut-to-cut sources
have zero current. -/
noncomputable def positiveObservedTerminalCurrentSq (L M K h : ℝ)
    (J : State d → RootedSignedSample b d → ℝ) (a : State d) (z : RootedSignedSample b d) : ℝ≥0∞ :=
  if sampleCut z.1 (physicalBond a) = true ∧ z.2 a = false then
    match reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h z) (.inr a) with
    | some (.inl t) => ENNReal.ofReal ((J t z)^2)
    | _ => 0
  else 0

/-- The transported current at a named terminal is measurable on
the original observed law. The sum has at most one contributing
arrival label. -/
theorem measurable_positiveObservedTerminalCurrentSq (L M K h : ℝ)
    (J : State d → RootedSignedSample b d → ℝ) (hJ : ∀ t, Measurable (J t)) (a : State d) :
    Measurable (positiveObservedTerminalCurrentSq (B := B) L M K h J a) := by
  let G (t : State d) (z : RootedSignedSample b d) : ℝ≥0∞ :=
    if positiveObservedSourceJoin (B := B) L M K h a t z then ENNReal.ofReal ((J t z)^2) else 0
  have hg (t : State d) : Measurable (G t) :=
    ((hJ t).pow_const 2).ennreal_ofReal.ite
      (measurableSet_positiveObservedSourceJoin (B := B) L M K h a t) measurable_const
  have he (z : RootedSignedSample b d) :
      positiveObservedTerminalCurrentSq (B := B) L M K h J a z = ∑' t, G t z := by
    unfold positiveObservedTerminalCurrentSq
    split
    · rename_i hc
      cases hr : reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h z) (.inr a) with
      | none => simp [G,positiveObservedSourceJoin,hr]
      | some y =>
        cases y with
        | inr t => simp [G,positiveObservedSourceJoin,hr]
        | inl t =>
          rw [tsum_eq_single t]
          · simp [G,positiveObservedSourceJoin,hc,hr]
          · intro s hst
            simp [G,positiveObservedSourceJoin,hr,Ne.symm hst]
    · rename_i hc
      have hn (t : State d) : ¬ positiveObservedSourceJoin (B := B) L M K h a t z :=
        fun ht => hc ⟨ht.1,ht.2.1⟩
      simp only [G,if_neg (hn _),tsum_zero]
  rw [show positiveObservedTerminalCurrentSq (B := B) L M K h J a = (fun z => ∑' t, G t z)
    from funext he]
  exact Measurable.tsum hg

/-- Charge the actual terminal-labelled square to its original
source cell, with no dependence on the length of its jump. -/
theorem positiveObservedTerminalCurrentSq_lintegral_le (L M K h p : ℝ) (rate : I)
    (rank : State d → ℕ) (J : State d → RootedSignedSample b d → ℝ) (a : State d) :
    (∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h J a z
      ∂positiveObservedLaw b d p rate rank) ≤
    ∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
      (fun t z => ENNReal.ofReal ((J t z)^2)) (walkCellIndex B a.1) r z
        ∂positiveObservedLaw b d p rate rank := by
  apply lintegral_mono
  intro z
  unfold positiveObservedTerminalCurrentSq
  split
  · rename_i hc
    split
    · rename_i t ht
      let q := walkCellIndex B a.1
      let r := walkCellIndex B t.1
      let W (s : State d) (z : RootedSignedSample b d) := ENNReal.ofReal ((J s z)^2)
      let F := positiveObservedSourceTransport (B := B) L M K h W
      change W t z ≤ ∑' r' : Site d, F q r' z
      refine le_trans ?_ (ENNReal.le_tsum (f := fun r' : Site d => F q r' z) r)
      let G (v w : WalkCellPort d B) : ℝ≥0∞ := if positiveObservedSourceJoin (B := B) L M K h
        (walkCellState q v) (walkCellState r w) z then W (walkCellState r w) z else 0
      have hG : G (walkStateCellPort B a) (walkStateCellPort B t) = W t z := by
        simp [G,q,r,positiveObservedSourceJoin,hc,ht]
      change W t z ≤ ∑ v, ∑ w, G v w
      rw [← hG]
      exact (Finset.single_le_sum (f := G (walkStateCellPort B a)) (fun _ _ => zero_le)
        (Finset.mem_univ (walkStateCellPort B t))).trans
        (Finset.single_le_sum (f := fun v => ∑ w, G v w) (fun _ _ => zero_le)
          (Finset.mem_univ (walkStateCellPort B a)))
    · exact zero_le
  · exact zero_le

/-- A uniform original core-current second moment also bounds
every terminal-source second moment on the same physical law. -/
theorem positiveObservedTerminalCurrentSq_lintegral_le_core
    (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (ref : Port d)
    (J : State d → RootedSignedSample b d → ℝ) (hJ : ∀ t, Measurable (J t))
    (hcov : ∀ q a, ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      J a (shiftPositiveObserved (B := B) q z) = J (shiftState (cellOffset B q) a) z)
    (C : ℝ≥0∞)
    (hC : ∀ a, (∫⁻ z, ENNReal.ofReal ((J a z)^2) ∂positiveObservedLaw b d p rate rank) ≤ C)
    (a : State d) :
    (∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h J a z
      ∂positiveObservedLaw b d p rate rank) ≤ (Fintype.card (WalkCellPort d B) : ℝ≥0∞) * C := by
  let μ := positiveObservedLaw b d p rate rank
  let W (t : State d) (z : RootedSignedSample b d) := ENNReal.ofReal ((J t z)^2)
  have hW (t : State d) : Measurable (W t) := ((hJ t).pow_const 2).ennreal_ofReal
  have hc (q : Site d) (t : State d) : ∀ᵐ z ∂μ, W t (shiftPositiveObserved (B := B) q z) =
      W (shiftState (cellOffset B q) t) z :=
    (hcov q t).mono fun _ hx => congrArg (fun x : ℝ => ENNReal.ofReal (x^2)) hx
  refine (positiveObservedTerminalCurrentSq_lintegral_le (B := B) L M K h p rate rank J a).trans ?_
  change (∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h W
    (walkCellIndex B a.1) r z ∂μ) ≤ _
  rw [positiveObservedSourceTransport_lintegral_eq_root (B := B) L M K h p rate hpos rank hr hb ref
    W hW hc (walkCellIndex B a.1),
    positiveObservedSourceTransport_lintegral_eq (B := B) L M K h p rate hpos rank hr hb ref W hW hc]
  calc
    _ ≤ ∫⁻ z, ∑ t : WalkCellPort d B, W (walkCellState 0 t) z ∂μ := by
      apply lintegral_mono
      intro z
      exact Finset.sum_le_sum fun t _ => by split <;> simp
    _ ≤ _ := by
      rw [lintegral_finsetSum _ (fun t _ => hW _)]
      exact (Finset.sum_le_sum fun (t : WalkCellPort d B) _ => hC (walkCellState (B := B) 0 t)).trans_eq
        (by simp [nsmul_eq_mul])

/-- Any named terminal slot has vanishing physical current square
by whole-cell stationarity and the actual weighted source transport. -/
theorem positiveObservedTerminalCurrentSq_lintegral_tendsto_zero
    (L M K h p : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (ref : Port d)
    (H : (n : ℕ) → State d → Lp ℝ 2 (positiveObservedLaw b d p (rates n) rank))
    (hco : ∀ n q a, Lp.compMeasurePreserving (shiftPositiveObserved (B := B) q)
      (shiftPositiveObserved_preserves (B := B) p (rates n) (hpos n) hb q rank hr) (H n a) =
        H n (shiftState (cellOffset B q) a))
    (hlim : Tendsto (fun n => ∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
      (fun a z => ENNReal.ofReal ((H n a z)^2)) 0 r z
        ∂positiveObservedLaw b d p (rates n) rank) atTop (𝓝 0)) (a : State d) :
    Tendsto (fun n => ∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h
      (fun t z => H n t z) a z ∂positiveObservedLaw b d p (rates n) rank) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  have hW (t : State d) : Measurable (fun z => ENNReal.ofReal ((H n t z)^2)) :=
    ((Lp.stronglyMeasurable (H n t)).measurable.pow_const 2).ennreal_ofReal
  have hWcov (q : Site d) (t : State d) : ∀ᵐ z ∂positiveObservedLaw b d p (rates n) rank,
      ENNReal.ofReal ((H n t (shiftPositiveObserved (B := B) q z))^2) =
      ENNReal.ofReal ((H n (shiftState (cellOffset B q) t) z)^2) := by
    have he := Lp.coeFn_compMeasurePreserving (H n t)
      (shiftPositiveObserved_preserves (B := B) p (rates n) (hpos n) hb q rank hr)
    rw [hco n q t] at he
    exact he.symm.mono fun _ hx => congrArg (fun x : ℝ => ENNReal.ofReal (x^2)) hx
  exact (positiveObservedTerminalCurrentSq_lintegral_le (B := B) L M K h p (rates n) rank
    (fun t z => H n t z) a).trans_eq (positiveObservedSourceTransport_lintegral_eq_root (B := B)
      L M K h p (rates n) (hpos n) rank hr hb ref _ hW hWcov (walkCellIndex B a.1))

/-- The actual terminal departure square agrees with the edge
current on the original graph, for the same core-resolvent
representative pulled back from the observed law. -/
theorem RootedFluxPairing.edgeCurrent_sq_eq_positiveObservedTerminalCurrentSq
    {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
    (P : RootedFluxPairing (B := B) L M K h rank z) (e : RootedFluxArrow (B := B) L M K h rank z)
    (a : State d) (ha : e.val.val = .inr a)
    (J : State d → RootedSignedSample b d → ℝ) :
    ENNReal.ofReal ((P.edgeCurrent (fun t => J t (observePositiveSigns rank z)) e)^2) =
      positiveObservedTerminalCurrentSq (B := B) L M K h J a (observePositiveSigns rank z) := by
  have hs := e.property
  rw [ha] at hs
  change rootedOutgoingCutSource rank a z at hs
  have hf : (observePositiveSigns rank z).2 a = false := by
    change positiveForward rank z a = false
    unfold positiveForward
    rw [decide_eq_false_iff_not]
    exact fun hh => hs.2 hh.2
  have hgate : sampleCut (observePositiveSigns rank z).1 (physicalBond a) = true ∧
      (observePositiveSigns rank z).2 a = false := ⟨hs.1,hf⟩
  unfold positiveObservedTerminalCurrentSq
  rw [if_pos hgate,
    positiveObserved_currentEndpoint_eq (B := B) L M K h (observePositiveSigns rank z) a.2]
  have he := P.ret e.val
  rw [ha] at he
  change rootedInfiniteNamedReturn (B := B) L M K h (.inr a) z.1 = _ at he
  change ENNReal.ofReal ((P.edgeCurrent (fun t => J t (observePositiveSigns rank z)) e)^2) =
    match (rootedInfiniteNamedReturn (B := B) L M K h (.inr a) z.1).map Prod.snd with
    | some (.inl t) => _
    | _ => 0
  rw [he]
  unfold RootedFluxPairing.edgeCurrent
  rw [ha]
  simp only [Option.map_some,Prod.snd]
  rw [show (P.pair e.val).val = P.inDart e from rfl]
  cases hd : P.inDart e <;> simp [hd]

end LorentzMirror.Homogenization
