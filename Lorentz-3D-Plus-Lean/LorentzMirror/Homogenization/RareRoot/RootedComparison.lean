import LorentzMirror.Homogenization.RareRoot.RootedComparisonDiagonal
import LorentzMirror.Homogenization.RareRoot.RootedComparisonPalm
import LorentzMirror.Homogenization.RareRoot.PlantedPhysicalAdapter

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero b] [NeZero B]
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

/-- The original-law distinguished source discrepancy vanishes along
every sequence of positive rates and diverging subdiffusive centering
scales. This includes contributions from finite circuits in the actual
double-source Palm law. -/
theorem rootedFourier_terminalDiscrepancy_tendsto_zero
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16*(3^(n+3)+2) ≤ b)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*(n+3)*N + (2*(M+1))*K ≤ B/3+1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (hsmallκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c+Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤
      (flagLowerMass (n+3) p).toReal*N)
    (w : ∀ (q : Site (n+3)) top, FullBoxWitnessBound q B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
    (r : PositiveRootSlot (n+3)) (hcell : r.1 ∈ CutVolume.cellSites 0 B)
    (hθ : environmentLaw (n+3) p {ω | Nonreturning ω r.state} ≠ 0)
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank)
    (k : Fin (n+3) → ℝ) (eps : ℕ → ℝ) (ref : Port (n+3)) (side : Bool)
    (rates : ℕ → I) (hpositive : ∀ j, 0 < (rates j : ℝ))
    (radii : ℕ → ℕ) (hdiv : Tendsto radii atTop atTop)
    (hrates : Tendsto (fun j => (rates j : ℝ)) atTop (𝓝 0))
    (hsmall : Tendsto (fun j => Real.sqrt (rates j : ℝ)*(radii j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j =>
      ∫⁻ z, ENNReal.ofReal ‖rootedObservedWalkValue (B := B) L M K h rank r.state
        (groundedFourierPayoff k (eps j)) (.inr (plantedTerminalName r.state side)) z -
        rootedAnchorMean (B := B) L M K h rank (groundedFourierPayoff k (eps j)) ref 0 (radii j) z‖
        ∂doubleSourceSignedPalm (b := b) p (rates j) r.state rank) atTop (𝓝 0) := by
  have hb' : 3 ≤ b := by
    have hlo := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  have hw := fun top => w (fun _ => -((B*b^top/2 : ℕ) : ℤ)) top
  have hmiss := rootedZeroCutMiss_measure_zero_of_witness p hp hB hb (by omega : 0 < n+3)
    transverse hne L K M N hbudget h c κ hc hκ hsmallκ hcost hw
  have hspan := zeroGeometryDisplacement_powerTail_of_witness p hp hB hb (by omega : 0 < n+3)
    transverse hne L K M N hbudget h c κ hc hκ hsmallκ hcost hw
  have hobserve := rootedFourier_terminalDiscrepancy_tendsto_zero_of_incidence hb' L K M h p
    hcap hsize hpos r hcell hθ _ hsmallκ w hspan rank hrank k eps ref side
    rates hpositive radii hdiv hrates hsmall (by
      intro laws t law ht hlim
      let f (j : ℕ) := groundedFourierPayoff k (eps (t j))
      let hf (j : ℕ) (a : State (n+3)) := (groundedFourierPayoff_norm k (eps (t j)) a).le
      let center (j : ℕ) := rootedAnchorMean (B := B) (b := b) L M K h rank (f j) ref 0 (radii (t j))
      have hcen (j : ℕ) := norm_rootedAnchorMean_le (B := B) (b := b) L M K h rank
        (f j) (hf j) ref 0 (radii (t j))
      have hm (j : ℕ) : Measurable (center j) :=
        measurable_rootedAnchorMean L M K h rank (f j) (hf j) ref 0 (radii (t j))
      have hphysical := rootedJointDecoration_limit_plantedPhysicalAdapter
        L M K h p r.state rank hrank (by omega : 1 < b) hθ hmiss
        (rates ∘ t) (fun j => hpositive (t j)) (hrates.comp ht.tendsto_atTop)
        f hf center hcen hm law hlim
      filter_upwards [hphysical] with v hv
      obtain ⟨hv,P,_,hi⟩ := hv
      exact ⟨decodeFrozenGeometry (rootedFrozenProjection v),hv,P,hi⟩)
  have hreturn := doubleSourceSignedPalm_returning_tendsto_zero (b := b) p r.state rank hθ rates hpositive hrates
  have herror := ENNReal.Tendsto.const_mul hreturn (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
  rw [mul_zero] at herror
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hobserve.add herror) (Eventually.of_forall fun _ => zero_le) ?_
  apply Eventually.of_forall
  intro j
  apply doubleSourceSignedPalm_lintegral_le _ _ _ _ _ 2
  intro z
  apply ENNReal.ofReal_le_of_le_toReal
  have h₁ := norm_rootedObservedWalkValue_le (B := B) L M K h rank r.state
    (groundedFourierPayoff k (eps j)) (fun a => (groundedFourierPayoff_norm k (eps j) a).le)
    (.inr (plantedTerminalName r.state side)) z
  have h₂ := norm_rootedAnchorMean_le (B := B) L M K h rank (groundedFourierPayoff k (eps j))
    (fun a => (groundedFourierPayoff_norm k (eps j) a).le) ref 0 (radii j) z
  exact (norm_sub_le _ _).trans (by norm_num; linarith)

/-- The rate is the physical square of the scaling parameter. The
projection just extends the definition to all real arguments. -/
noncomputable def rareRootCutRate (ε : ℝ) : I := Set.projIcc 0 1 zero_le_one (ε^2)

theorem rareRootCutRate_coe {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) 1) :
    (rareRootCutRate ε : ℝ) = ε^2 := by
  have hm : ε^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _, by nlinarith [mul_nonneg he.1.le (sub_nonneg.mpr he.2.le)]⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hm)

/-- Equation (24) on the actual original-law double-source Palm
experiment, with the exact floor radius and either physical source.
The ordered limit is expressed directly by its positive tolerances. -/
theorem rootedFourier_rareRootComparison
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16*(3^(n+3)+2) ≤ b)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*(n+3)*N + (2*(M+1))*K ≤ B/3+1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (hsmallκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c+Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤
      (flagLowerMass (n+3) p).toReal*N)
    (w : ∀ (q : Site (n+3)) top, FullBoxWitnessBound q B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
    (r : PositiveRootSlot (n+3)) (hcell : r.1 ∈ CutVolume.cellSites 0 B)
    (hθ : environmentLaw (n+3) p {ω | Nonreturning ω r.state} ≠ 0)
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank)
    (k : Fin (n+3) → ℝ) (ref : Port (n+3)) (side : Bool)
    : ∀ η > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫⁻ z, ENNReal.ofReal ‖rootedObservedWalkValue (B := B) L M K h rank r.state
        (groundedFourierPayoff k ε) (.inr (plantedTerminalName r.state side)) z -
        rootedAnchorMean (B := B) L M K h rank (groundedFourierPayoff k ε) ref 0 ⌊δ/(ε*(B:ℝ))⌋₊ z‖
        ∂doubleSourceSignedPalm (b := b) p (rareRootCutRate ε) r.state rank) < η := by
  let error (ε : ℝ) (R : ℕ) :=
    ∫⁻ z, ENNReal.ofReal ‖rootedObservedWalkValue (B := B) L M K h rank r.state
      (groundedFourierPayoff k ε) (.inr (plantedTerminalName r.state side)) z -
      rootedAnchorMean (B := B) L M K h rank (groundedFourierPayoff k ε) ref 0 R z‖
      ∂doubleSourceSignedPalm (b := b) p (rareRootCutRate ε) r.state rank
  exact rareRoot_eventually_of_diagonal B (NeZero.pos B) error (by
    intro eps R he hε0 hR hεR
    let rates (j : ℕ) := rareRootCutRate (eps j)
    have hrate (j : ℕ) : (rates j:ℝ) = eps j ^ 2 := rareRootCutRate_coe (he j)
    have hpositive (j : ℕ) : 0 < (rates j:ℝ) := by rw [hrate]; exact sq_pos_of_pos (he j).1
    have hrates : Tendsto (fun j => (rates j:ℝ)) atTop (𝓝 0) := by
      simp_rw [hrate]
      simpa using hε0.pow 2
    have hsmall : Tendsto (fun j => Real.sqrt (rates j : ℝ)*(R j : ℝ)) atTop (𝓝 0) := by
      convert hεR using 1
      funext j
      rw [hrate,Real.sqrt_sq_eq_abs,abs_of_pos (he j).1]
    exact rootedFourier_terminalDiscrepancy_tendsto_zero p hp hB hb transverse hne
      L K M N hbudget h c κ hc hκ hcap hsize hpos hsmallκ hcost w r hcell hθ
      rank hrank k eps ref side rates hpositive R hR hrates hsmall)

end LorentzMirror.Homogenization
