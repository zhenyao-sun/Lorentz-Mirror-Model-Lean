import LorentzMirror.Homogenization.RareRoot.RootedSplitChargeWindow
import LorentzMirror.Homogenization.RareRoot.RootedSplitDecoration
import LorentzMirror.Homogenization.RareRoot.RootedDecodedAnchors
import LorentzMirror.Homogenization.RareRoot.RootedSplitJumpSpans
import LorentzMirror.Homogenization.RareRoot.RootedRouteHeightTail
import LorentzMirror.Homogenization.RareRoot.ExclusionDyadicLimits
import LorentzMirror.Homogenization.RareRoot.ExclusionWindowTails

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero B] [NeZero b]

/-- The geometric assertions needed at the same deterministic dyadic
scales in the split-graph exclusion. -/
structure SplitDyadicGeometry (B : ℕ) [NeZero B] (L M K h : ℝ) (Q : ℕ)
    (z : AnchorGeometrySample b (n+3)) : Prop where
  exhaust : ∀ y, ∀ᶠ j in atTop, y ∈ digitRootBox B (anchorGeometryDigits z) j
  straight : ∀ y, (z.2 y).1 = false → (z.2 y).2 = Matching.straight (n+3)
  selectRoute : ∀ q i, ∃ word, selectOriginalAnchorRoute (B := B) L M K h z q i = some word
  heights : ∀ᶠ j in atTop, ∀ e ∈ exclusionCubeEdges (0 : Site (n+3)) (2*2^(3*(Q*j+3))),
    z ∉ originalAnchorHeightBad (B := B) L M K h e.1 j ∪
      originalAnchorHeightBad (B := B) L M K h (e.1+Port.displacement (e.2,true)) j
  spans : ∀ᶠ j in atTop, ∀ a : State (n+3),
    exclusionCellRadius (gridCellIndex B a.1) < 2^(3*(Q*j+3)) →
      ∀ i, |zeroGeometryDisplacement (B := B) L M K h a i z| < (2:ℝ)^j+1

/-- All large physical windows simultaneously satisfy the retention
and original named-jump bounds under the actual escaping Palm law. -/
theorem originalRoutePalm_ae_splitDyadicGeometry
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ) (root : State (n+3))
    (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (q : Site (n+3)) top, FullBoxWitnessBound q B b top p L K M h r)
    (Q : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (a : State (n+3)) (i : Fin (n+3)) (R : ℕ), 0 < R →
      ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
        {z | (R : ℝ)+1 ≤ |zeroGeometryDisplacement (B := B) L M K h a i z|} ≤
        ENNReal.ofReal (C/(R:ℝ)^((3*Q+9)*(n+3)+1))) :
    ∀ᵐ z ∂originalRoutePalm (b := b) p root, SplitDyadicGeometry B L M K h Q z := by
  let d := n+3
  let γ := gridDigitLaw b d
  let ν := markedEnvironmentLaw d p
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν markedEnvironmentLaw; infer_instance
  have hEx : ∀ᵐ z ∂originalRoutePalm (b := b) p root,
      ∀ x, ∀ᶠ j in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) j :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      ((measurePreserving_fst (μ := γ) (ν := ν)).quasiMeasurePreserving.ae
        (digitRootBox_exhausts_ae (B := B) (d := d) (by omega : 1 < b) (NeZero.pos B)))
  have hSt : ∀ᵐ z ∂originalRoutePalm (b := b) p root,
      ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight d :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      ((measurePreserving_snd (μ := γ) (ν := ν)).quasiMeasurePreserving.ae
        (markedEnvironmentLaw_ae_blank_straight d p))
  let R (j : ℕ) := 2^9 * 2^(3*Q*j)
  have hR (j : ℕ) : R j = 2^(3*(Q*j+3)) := by
    change (2:ℕ)^9 * 2^(3*Q*j) = _
    rw [← pow_add]
    congr 1
    ring
  have hcard (j : ℕ) : (exclusionCubeEdges (0 : Site d) (2*R j)).card ≤
      (d*(5*2^9)^d)*2^(3*Q*d*j) := by
    refine (exclusionCubeEdges_card_le _ _).trans ?_
    calc
      _ ≤ d * (5 * R j)^d := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        have hp : 0 < R j := by dsimp [R]; positivity
        omega
      _ = _ := by
        dsimp [R]
        rw [← Nat.mul_assoc, Nat.mul_pow, ← Nat.mul_assoc, ← pow_mul]
        congr 2
        ac_rfl
  have hh := originalRoutePalm_ae_windowHeight (B := B) (by omega : 1 < b) L K M h p root
    (fun j => exclusionCubeEdges 0 (2*R j)) _ _ hcard r hr w
  have hj := originalRoutePalm_ae_dyadic_jumpSpans (B := B) L M K h p root 0
    (3*Q+9) C hC hbound
  filter_upwards [hEx,hSt,originalRoutePalm_ae_selectOriginalAnchorRoute hb L K M h p
    hcap hsize hpos r hr w root,hh,hj] with z he hs hsel hh hj
  refine ⟨he,hs,hsel,?_ ,?_⟩
  · simpa only [hR] using hh
  · filter_upwards [hj, eventually_ge_atTop 1] with j hj hj₁ a ha i
    apply hj a _ i
    intro k
    have hk : ((gridCellIndex B a.1) k).natAbs ≤ exclusionCellRadius (gridCellIndex B a.1) :=
      Finset.le_sup (f := fun k => ((gridCellIndex B a.1) k).natAbs) (Finset.mem_univ k)
    have hpow : 2^(3*(Q*j+3)) ≤ 2^((3*Q+9)*j) :=
      Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul]; nlinarith)
    have hle := (hk.trans ha.le).trans (hpow.trans (by omega : 2^((3*Q+9)*j) ≤ 3*2^((3*Q+9)*j)))
    simpa using (show (((gridCellIndex B a.1 k).natAbs : ℕ) : ℤ) ≤ (3*2^((3*Q+9)*j):ℕ) by exact_mod_cast hle)

/-- The anchor values read from the same weak decoration agree
with the actual original geometrical choice. -/
theorem decodedAnchorValue_eq_originalAnchorValue
    (L M K h : ℝ) (Q : ℕ) (z : AnchorGeometrySample b (n+3))
    (hz : SplitDyadicGeometry B L M K h Q z)
    (v : RootedDecorationSpace b (n+3)) (ref : Port (n+3))
    (hf : rootedFrozenProjection v = originalFrozenRecord (B := B) L M K h z) :
    decodedAnchorValue ref v =
      originalAnchorValue (B := B) L M K h z (fun x => (v.2.2 (.inl (x,ref)) : ℂ)) := by
  funext q
  obtain ⟨word,hword⟩ := hz.selectRoute q 0
  obtain ⟨j,j',x,x',hx,hx',_⟩ := ((selectOriginalAnchorRoute_some_iff L M K h z q 0 word).mp hword).1
  have hp : rootedFrozenAnchorOK q (rootedFrozenProjection v) :=
    hf.symm ▸ originalFrozenRecord_anchorOK L M K h q z (j,x) hx
  have hg : (rootedFrozenProjection v).2 (frozenAnchorFlag q (j,x)) = 1 := by
    rw [hf]
    simp [originalFrozenRecord,frozenAnchorFlag,rootedFlagBit,hx]
  have hchoice : hp.exists.choose = (j,x) := by
    exact hp.unique hp.exists.choose_spec hg
  rw [decodedAnchorValue,dite_eq_left hp,hchoice]
  simp [originalAnchorValue,hx]

/-- The same geometric bounds imply a vanishing normalized comparison
charge and small radial jumps at every sufficiently large chosen scale. -/
theorem PlantedChartInput.zero_of_splitDyadicGeometry
    (hb : 3 ≤ b) (L M K h : ℝ)
    (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (Q : ℕ) (hQ : 0 < Q) (hpow : (b:ℝ)^(2*(n+3)) < (2:ℝ)^Q)
    (z : AnchorGeometrySample b (n+3)) (hz : SplitDyadicGeometry B L M K h Q z)
    (root : State (n+3))
    (P : PlantedChartInput (fun x => (z.2 x).2) (zeroSampleCore (B := B) L M K h z) root)
    (v : RootedDecorationSpace b (n+3)) (ref : Port (n+3))
    (hf : rootedFrozenProjection v = originalFrozenRecord (B := B) L M K h z)
    (hi : PlantedDecorationIncidence P v)
    (hcore : ∀ (x : Site (n+3)) (p q : Port (n+3)), v.2.2 (.inl (x,p)) = v.2.2 (.inl (x,q)))
    (hsource : ∀ (s : Bool) (a : State (n+3)),
      v.2.1 (rootedArrivalFlag (.inr (plantedTerminalName root s)) (.inl a)) = 1 →
        v.2.2 (.inr (plantedTerminalName root s)) = v.2.2 (.inl a))
    (hstars : ∀ (a : State (n+3)) (S : Finset (Port (n+3))) (head : Port (n+3) → State (n+3)),
      decoratedCoreStar a S head v →
        (∑ q ∈ S, ((v.2.2 (.inl a) : ℂ) - (v.2.2 (.inl (head q)) : ℂ))) = 0)
    (htop : (∑' a : State (n+3) × State (n+3), (decoratedCoreEdgeCost a v : ℝ≥0∞)) ≠ ⊤)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hmean : Tendsto (fun j => exclusionCubeMean (decodedAnchorValue ref v) 0 (2*2^(3*(Q*s j+3))))
      atTop (𝓝 0)) :
    P.decodedSplitValue ref v = 0 := by
  let core := zeroSampleCore (B := B) L M K h z
  let u (x : Site (n+3)) : ℂ := v.2.2 (.inl (x,ref))
  let f := P.decodedSplitValue ref v
  let g := originalAnchorValue (B := B) L M K h z u
  let cell := splitRootCell B core
  let hp := splitRootCell_radius_proper (B := B) core
  let E := (∑' a : State (n+3) × State (n+3), (decoratedCoreEdgeCost a v : ℝ≥0∞)).toReal
  have hu : ∀ x, ‖u x‖ ≤ 2 := fun x => mem_closedBall_zero_iff.mp (v.2.2 (.inl (x,ref))).property
  have henergy := P.originalAxialEnergyBound u f 2 E hu (fun _ => rfl)
    (P.decodedSplitValue_finiteEnergy ref v hi hcore hsource htop)
  let m (j : ℕ) := Q*s j
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono
    (fun j => Nat.le_mul_of_pos_left (s j) hQ) hs
  have hc := zeroSampleCore_eq_of_exhaustion (B := B) L M K h z hz.exhaust
  have hconn : ∀ x ∈ core, ∀ y ∈ core,
      Relation.ReflTransGen (OriginalNamedAdj (fun a => (z.2 a).2) core) x y := by
    dsimp only [core]
    rw [hc]
    exact originalNamedCore_connected hb L M K h hcap hsize hpos z hz.exhaust hz.straight
  have hreach := P.source_reachable (hconn _ (P.rootEnd false).property)
  have hbal := (plantedSplit_degree_ge _ _ _ P.escapes P.firstHit P.rank P.rank_injective P.bits).1
  have hg : g = decodedAnchorValue ref v :=
    (decodedAnchorValue_eq_originalAnchorValue L M K h Q z hz v ref hf).symm
  apply splitHarmonic_zero_of_dyadic_limits P.graph f g (by omega) cell hp hbal hreach
    (P.decodedSplitValue_harmonic ref v hi hcore hsource hstars) m hm
  · have hlarge (a : Bool) : ∀ᶠ j in atTop,
        exclusionCellRadius (gridCellIndex B (P.rootEnd a).val) ≤ 2^s j + 1 :=
      (hs.eventually_ge_atTop _).mono fun j hj => hj.trans (by have ht : s j < 2^s j := Nat.lt_two_pow_self; omega)
    filter_upwards [hs.eventually hz.spans,hlarge false,hlarge true] with j hj hf' ht' x y hxy hrad
    have hbound := plantedSplit_radialJump_le L M K h z root (2^(3*(m j+3))) (2^s j) P
      (fun a ha i => by simpa [m] using hj a ha i) (by intro a; cases a <;> assumption)
      x y hxy hrad
    refine hbound.trans (Nat.add_le_add_left ?_ _)
    calc
      2^s j + 1 ≤ 2^(s j+1) := by
        rw [pow_succ]
        have hp : 0 < (2:ℕ)^s j := by positivity
        omega
      _ ≤ 2^(m j+3) := Nat.pow_le_pow_right (by decide)
        (by dsimp [m]; have := Nat.le_mul_of_pos_left (s j) hQ; omega)
  · simpa only [hg,m] using hmean
  · let D (j : ℕ) :=
      ∑ e ∈ physicalCubeChargeWindow cell hp 0 (2*2^(3*(Q*j+3))), physicalCubeCharge f g cell e
    let A : ℝ := 2*(2*E+8*2^2)*(((25*(B:ℝ))^(n+3)*((n+3:ℕ):ℝ))+(9*(B:ℝ)^2)^(n+3))
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hD : ∀ᶠ j in atTop, D j ≤ (A+32) * (b:ℝ)^(2*(n+3)*j) := by
      filter_upwards [hz.heights] with j hj
      have he' : OriginalAxialEnergyBound (fun a => (z.2 a).2)
          (zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1)
            (fun a => (z.2 a).2) (anchorGeometryDigits z)) u (2*E+8*2^2) := by
        rw [← hc]
        exact henergy
      have hh := physicalSplitChargeWindow_le_height hb L M K h hcap hsize hpos z
        (2*2^(3*(Q*j+3))) j hz.exhaust hz.straight (fun e _ => hz.selectRoute e.1 e.2) hj
        u (2*E+8*2^2) (by positivity) he' 2 (by norm_num) hu
        (fun a => f (.inr a)) (fun a => P.norm_decodedSplitValue_le ref v (.inr a))
      rw [← hc] at hh
      have hfn : (Sum.elim (fun x : core => u x.val) (fun a => f (.inr a))) = f := by
        funext a
        cases a <;> rfl
      change (∑ e ∈ physicalCubeChargeWindow cell hp 0 (2*2^(3*(Q*j+3))),
        physicalCubeCharge (Sum.elim (fun x : core => u x.val) (fun a => f (.inr a))) g cell e)
        ≤ A * (b:ℝ)^(2*(n+3)*j) + 8*2^2 at hh
      rw [hfn] at hh
      refine hh.trans ?_
      rw [add_mul]
      have hBp : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
      nlinarith only [one_le_pow₀ hBp (n := 2*(n+3)*j)]
    have hlim : Tendsto (fun j : ℕ => ((A+32)/8) * (((b:ℝ)^(2*(n+3)))/(2:ℝ)^Q)^j)
        atTop (𝓝 0) := by
      have hr := (div_lt_one (by positivity : (0:ℝ) < (2:ℝ)^Q)).mpr hpow
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr)
    have hcharge : Tendsto (fun j : ℕ => D j / ((2:ℕ)^(Q*j+3):ℝ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun j => div_nonneg
          (Finset.sum_nonneg fun e _ => physicalCubeCharge_nonneg f g cell e) (by positivity)) ?_
      filter_upwards [hD] with j hj
      refine (div_le_div_of_nonneg_right hj (by positivity)).trans_eq ?_
      push_cast
      rw [div_pow,← pow_mul,← pow_mul,pow_add]
      ring
    exact hcharge.comp hs

end LorentzMirror.Homogenization
