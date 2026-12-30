import LorentzMirror.Affine.MarkedFairTrialLaw
import LorentzMirror.Affine.MarkedSourceMoment
import LorentzMirror.Affine.OrderedMarkedBoundary
import LorentzMirror.Affine.AnnealedBoundary
import LorentzMirror.Affine.TrialFourthMoment
import LorentzMirror.Affine.OrderedLimit

open Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale DirectedNetwork

noncomputable section

variable {d B : ℕ} {sites : Finset (Site d)}
variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)

/-- The two terminal weights required for the full trial and the flux
part of the residual, respectively. -/
def markedTerminalWeight {X T E : Type*} [Fintype X] [Fintype E] (G : DirectedNetwork X T E)
    (inc : E → ℝ) (K : ℕ) (flux : Bool) (e : E) : ℝ :=
  if flux then G.fluxWeight inc (trial G inc K) e else corrected G inc (trial G inc K) e

/-- Terminal squared-weight sum on the original signed law, before division
by density times volume. The default uses the corrected affine increments.
With `flux = true` it uses the terminal part of the residual flux. -/
def actualMarkedTerminalCorrection (p : ℝ) (rate : I) (axis : Fin d) (K : ℕ) (flux : Bool := false) : ℝ :=
  ∫ c : CutSample sites, ∫ a,
    let V := sampleVolume sites c
    let ω := profileEnvironment sites a.1
    let core := markedBulkCore corners inside (a.1,c)
    let S := V.pathSignsOfHalfSigns ω a.2
    let G := V.directed ω core (V.orientationFromSigns ω core S)
    let inc := CutVolume.increment V ω core S axis p
    ∑ e ∈ G.boundaryEdges, (markedTerminalWeight G inc K flux e)^2
  ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p ∂cutLaw sites rate

/-- Orientation-independent fourth moment on the same post-cut graph. -/
def markedReferenceFourth (axis : Fin d) (p : ℝ) (w : MarkedSample sites × CutSample sites) : ℝ :=
  let V := sampleVolume sites w.2
  let ω := profileEnvironment sites w.1
  let core := markedBulkCore corners inside w
  let S := V.pathSignsOfHalfSigns ω (V.markedProfileReferenceSigns w.1)
  ∑ e, (CutVolume.increment V ω core S axis p e)^4

/-- The actual signed boundary summand is controlled by the true
terminal count and the fourth moment on the same marked finite law. -/
theorem actualMarkedTerminalCorrection_le (p : ℝ) (hp : 0 < p) (rate : I)
    (axis : Fin d) (K : ℕ) (flux : Bool := false) :
    let D := (2*d : ℕ)
    let C := 8 + 128 * (K : ℝ)^4
    actualMarkedTerminalCorrection corners inside p rate axis K flux / (p * sites.card) ≤
      √((exteriorPortCount sites : ℝ) / sites.card + D * (rate : ℝ)) *
        √(C * ((∫ w, markedReferenceFourth corners inside axis p w
          ∂markedFiniteLaw sites p rate) / sites.card)) / p := by
  intro D C
  let μ := markedFiniteLaw sites p rate
  have : IsProbabilityMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  let count (c : CutSample sites) : ℝ := Fintype.card (sampleVolume sites c).Terminal
  let F := markedReferenceFourth corners inside axis p
  have hF (w : MarkedSample sites × CutSample sites) : 0 ≤ F w := by
    unfold F markedReferenceFourth
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hcount (w : MarkedSample sites × CutSample sites) : 0 ≤ count w.2 := Nat.cast_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let bound (w : MarkedSample sites × CutSample sites) := √(count w.2) * √(C * F w)
  have hfibre (c : CutSample sites) :
      (∫ a : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts,
        let V := sampleVolume sites c
        let ω := profileEnvironment sites a.1
        let core := markedBulkCore corners inside (a.1,c)
        let S := V.pathSignsOfHalfSigns ω a.2
        let G := V.directed ω core (V.orientationFromSigns ω core S)
        let inc := CutVolume.increment V ω core S axis p
        ∑ e ∈ G.boundaryEdges, (markedTerminalWeight G inc K flux e)^2
        ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p) ≤
      ∫ w, bound (w,c) ∂markedBoxLaw sites p := by
    let V := sampleVolume sites c
    let ν := fairProfileLaw V.sites V.cuts p
    have : IsProbabilityMeasure ν := by unfold ν; infer_instance
    let f (w : MarkedSample sites) := bound (w,c)
    let g (a : FairProfile V.sites V.cuts) := f a.1
    have he : (∫ a, g a ∂ν) = ∫ w, f w ∂markedBoxLaw sites p := by
      have hm : ν.map Sigma.fst = markedBoxLaw sites p := fairProfileLaw_map_fst V.sites V.cuts p
      rw [← hm]
      exact (integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable f).aestronglyMeasurable).symm
    change _ ≤ ∫ w, f w ∂markedBoxLaw sites p
    rw [← he]
    apply integral_mono Integrable.of_finite (Integrable.of_finite : Integrable g ν)
    intro a
    let ω := profileEnvironment sites a.1
    let core := markedBulkCore corners inside (a.1,c)
    let S := V.pathSignsOfHalfSigns ω a.2
    let O := V.orientationFromSigns ω core S
    let G := V.directed ω core O
    let inc := CutVolume.increment V ω core S axis p
    let v := markedTerminalWeight G inc K flux
    have hb : G.Balanced := V.orientationFromSigns_balanced ω core S
    have hs := G.reachesSink_of_balanced hb (V.reachesGround ω core O)
    have h4 : (∑ e, (v e)^4) ≤ C * ∑ e, (inc e)^4 := by
      cases flux
      · exact trial_corrected_fourth_le G hs hb inc K
      · refine (trial_fluxWeight_fourth_le G hs hb inc K).trans ?_
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => by positivity)
        dsimp [C]
        nlinarith only [show 0 ≤ (K : ℝ)^4 by positivity]
    have href : (∑ e, (inc e)^4) = F (a.1,c) :=
      coordinateFourth_orientation V ω core S
        (V.pathSignsOfHalfSigns ω (V.markedProfileReferenceSigns a.1)) axis p
    have hh := (CutVolume.boundaryWeight_sq_le_terminalCount V ω core O v).trans
      (mul_le_mul_of_nonneg_left (h4.trans_eq (congrArg (fun z => C*z) href)) (hcount (a.1,c)))
    have hv : 0 ≤ ∑ e ∈ G.boundaryEdges, (v e)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq hv, Real.sqrt_mul (hcount (a.1,c))] at h
    exact h
  have havg : actualMarkedTerminalCorrection corners inside p rate axis K flux ≤ ∫ w, bound w ∂μ := by
    unfold actualMarkedTerminalCorrection μ markedFiniteLaw
    rw [integral_prod_symm _ Integrable.of_finite]
    exact integral_mono Integrable.of_finite Integrable.of_finite hfibre
  have hc : (∫ w, count w.2 ∂μ) = ∫ c, count c ∂cutLaw sites rate := by
    unfold μ markedFiniteLaw
    rw [integral_prod_symm _ Integrable.of_finite]
    simp [measureReal_def]
  have hdensity : (∫ w, count w.2 ∂μ) / sites.card ≤
      (exteriorPortCount sites : ℝ) / sites.card + D * (rate : ℝ) := by
    rw [hc, expected_terminal_count, add_div]
    apply add_le_add_right
    have hr : 0 ≤ (rate : ℝ) := rate.property.1
    have hsub : ((sites.card * D - exteriorPortCount sites : ℕ) : ℝ) ≤
        ((sites.card * D : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub hr)
      (Nat.cast_nonneg sites.card)).trans ?_
    rw [Nat.cast_mul]
    rcases Nat.eq_zero_or_pos sites.card with hz | hn
    · simpa [hz] using mul_nonneg (Nat.cast_nonneg D) hr
    · have hn' : 0 < (sites.card : ℝ) := by exact_mod_cast hn
      apply le_of_eq
      field_simp
  have hn : 0 ≤ (sites.card : ℝ) := Nat.cast_nonneg _
  have hpn := mul_nonneg hp.le hn
  calc
    _ ≤ (∫ w, bound w ∂μ) / (p * sites.card) := div_le_div_of_nonneg_right havg hpn
    _ ≤ (√(∫ w, count w.2 ∂μ) * √(∫ w, C * F w ∂μ)) / (p * sites.card) :=
      div_le_div_of_nonneg_right
        (integral_sqrt_product_le μ (fun w => count w.2) (fun w => C * F w)
          hcount (fun w => mul_nonneg hC (hF w))) hpn
    _ = (√((∫ w, count w.2 ∂μ) / sites.card) *
        √((∫ w, C * F w ∂μ) / sites.card)) / p := by
      rw [Real.sqrt_div (integral_nonneg hcount),
        Real.sqrt_div (integral_nonneg fun w => mul_nonneg hC (hF w)),
        div_mul_div_comm, ← sq, Real.sq_sqrt hn, div_div, mul_comm (sites.card : ℝ) p]
    _ ≤ _ := by
      rw [integral_const_mul, mul_div_assoc C]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdensity) (Real.sqrt_nonneg _)) hp.le


/-- After normalization, the signed full trial exceeds its actual
marked bulk by exactly the finite terminal correction. -/
theorem actualMarkedTrial_sub_bulk [NeZero B] (p : ℝ) (rate : I) (axis : Fin d) (K : ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    let X := actualMarkedBulk corners inside embed axis p K
    let full :=
      ∫ c : CutSample sites, ∫ a,
        let V := sampleVolume sites c
        let ω := profileEnvironment sites a.1
        let core := markedBulkCore corners inside (a.1,c)
        let S := V.pathSignsOfHalfSigns ω a.2
        let G := V.directed ω core (V.orientationFromSigns ω core S)
        let inc := CutVolume.increment V ω core S axis p
        affineEnergy G inc (trial G inc K)
        ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p ∂cutLaw sites rate
    full / (p * sites.card) -
      (∫ w, ∑ x : sites, ∫ u, X (w,x) u ∂coins ∂markedFiniteLaw sites p rate) / (p * sites.card) =
      actualMarkedTerminalCorrection corners inside p rate axis K / (p * sites.card) := by
  intro coins X full
  have he := actualMarkedBulk_add_terminal_eq_fairTrial p rate axis K corners inside embed
  change full = _ + actualMarkedTerminalCorrection corners inside p rate axis K at he
  rw [← sub_div, he, add_sub_cancel_left]

/-- Nonnegativity uses the actual squared edge contributions, including
jumps between two labelled terminals. -/
theorem actualMarkedTerminalCorrection_nonneg (p : ℝ) (rate : I) (axis : Fin d) (K : ℕ)
    (flux : Bool := false) :
    0 ≤ actualMarkedTerminalCorrection corners inside p rate axis K flux :=
  integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Source-scale upper envelope in exterior port density and cut rate.
Its short-jump part counts marks, cuts, and exterior ports. -/
def markedTerminalEnvelope (D K p short long exterior rate : ℝ) : ℝ :=
  √(exterior + 2*D*rate) * √((8+128*K^4) * (short*(2*D*(p+rate)+exterior)+long)) / p

/-- The source envelope works for any hierarchy with the checked
physical witness bound at the source quotas. This lets the bulk, residual,
and terminal terms use exactly the same branching factor and slope. -/
theorem actualMarkedTerminalCorrection_source_of_witness (n b : ℕ) (hb : 0 < b)
    (hsize : 16*(3^(n+3)+2) ≤ b) (c : ℝ)
    (hW : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (c*p*(box p:ℝ)) (ENNReal.ofReal (p^2))) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (q : I), (q : ℝ) = p → ∀ [NeZero (box p)],
      ∀ (anchor : Site (n+3)) (axis : Fin (n+3)) (K : ℕ) (flux : Bool),
      let B := box p
      let D : ℝ := (n+3 : ℕ)
      let C := 2*b*B
      let A : ℝ := 4 + (2*3^(n+3) : ℕ)*2
      let short := (p*(((C*b : ℕ) : ℝ)+2))^4
      let long := (2*p)^4 * (4*D * (((C*b : ℕ) : ℝ)^4 * (2*A*(b : ℝ)^4*(p^2)^2)))
      let sites (top : ℕ) := CutVolume.cellSites anchor (B*b^top)
      let exterior (top : ℕ) := (exteriorPortCount (sites top) : ℝ) / (sites top).card
      let correction (top : ℕ) (rate : I) :=
        let base := sampledCellBase (sites top) anchor B (lineMarkQuota p) (expansionSliceQuota p)
          (sourceTrailMarkQuota (n+3) p) (c*p*(B:ℝ)) true
        let corners z := frontierCorners anchor B b top (base z)
        let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
        actualMarkedTerminalCorrection corners inside (q : ℝ) rate axis K flux / ((q : ℝ)*(sites top).card)
      (∀ top rate, 0 ≤ correction top rate ∧ correction top rate ≤
        markedTerminalEnvelope D K p short long (exterior top) rate) ∧
      (∀ {Λ : Type} (cuts : Filter Λ) (rate : Λ → I),
        Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0) →
        OrderedUpper cuts (fun top i => correction top (rate i)) 0) := by
  filter_upwards [hW,eventually_markedReferenceFourth_at_source n b hsize,
    self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with p hW hFourth hp
  intro q hq _ anchor axis K flux B D C A short long sites exterior correction
  have hp0 : 0 < p := hp
  have hq0 : 0 < (q : ℝ) := hq.symm ▸ hp0
  have hcard (top : ℕ) : (sites top).card = (B*b^top)^(n+3) := fullBox_card anchor
  have hvol (top : ℕ) : 0 < ((sites top).card : ℝ) := by
    rw [hcard]
    exact_mod_cast Nat.pow_pos (Nat.mul_pos (NeZero.pos B) (Nat.pow_pos hb))
  have hfinite (top : ℕ) (rate : I) : 0 ≤ correction top rate ∧
      correction top rate ≤ markedTerminalEnvelope D K p short long (exterior top) rate := by
    let base := sampledCellBase (sites top) anchor B (lineMarkQuota p) (expansionSliceQuota p)
      (sourceTrailMarkQuota (n+3) p) (c*p*(B:ℝ)) true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
    refine ⟨div_nonneg (actualMarkedTerminalCorrection_nonneg corners inside q rate axis K flux)
      (mul_nonneg hq0.le (hvol top).le),?_⟩
    have hf := hFourth anchor top q rate hq (c*p*(B:ℝ)) (hW anchor top) axis
    have hFn :
        (∫ w, markedReferenceFourth corners inside axis q w ∂markedFiniteLaw (sites top) q rate) /
          (sites top).card ≤ short*(2*D*(p+(rate : ℝ))+exterior top)+long := by
      have he : short*(2*D*(p+(rate : ℝ))+exterior top)+long =
          (short*(2*D*(p+(rate : ℝ))*(sites top).card+exteriorPortCount (sites top)) +
            long*(sites top).card) / (sites top).card := by
        dsimp [exterior]
        field_simp [(hvol top).ne']
      rw [he]
      apply div_le_div_of_nonneg_right _ (hvol top).le
      refine hf.trans_eq ?_
      dsimp [short,long,A,C,sites,D]
      ring
    have hh := actualMarkedTerminalCorrection_le corners inside q hq0 rate axis K flux
    refine hh.trans ?_
    simp only [markedTerminalEnvelope, hq, Nat.cast_mul, Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ hp0.le
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by simpa only [hq] using hFn) (by positivity))
  refine ⟨hfinite,?_⟩
  intro Λ cuts rate hr eps heps
  have hx : Tendsto exterior atTop (𝓝 0) := by
    have hex (top : ℕ) : exterior top =
        (exteriorPortCount (CutVolume.cellSites anchor (B*b^top)) : ℝ) /
          ((B*b^top : ℕ) : ℝ)^(n+3) := by
      dsimp only [exterior]
      rw [hcard, Nat.cast_pow]
    rw [funext hex]
    exact (markedBoundary_fractions_tendsto_fullBox anchor 0 B b (NeZero.pos B)
      (show 1 < b from (by decide : 1 < 16*2).trans_le
        ((Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))).trans hsize))).2
  let envelope (x r : ℝ) := markedTerminalEnvelope D K p short long x r
  have hcont : Continuous (fun z : ℝ × ℝ => envelope z.1 z.2) := by
    unfold envelope markedTerminalEnvelope
    fun_prop
  have hv (i : Λ) : Tendsto (fun top => envelope (exterior top) (rate i)) atTop
      (𝓝 (envelope 0 (rate i))) :=
    (hcont.tendsto (0, (rate i : ℝ))).comp (hx.prodMk_nhds tendsto_const_nhds)
  have hzero : envelope 0 0 = 0 := by simp [envelope,markedTerminalEnvelope]
  have hl : Tendsto (fun i => envelope 0 (rate i)) cuts (𝓝 0) := by
    have h : Tendsto (fun i => envelope 0 (rate i)) cuts (𝓝 (envelope 0 0)) :=
      (hcont.tendsto (0,0)).comp (tendsto_const_nhds.prodMk_nhds hr)
    simpa only [hzero] using h
  filter_upwards [(tendsto_order.mp hl).2 (eps/2) (by linarith)] with i hi
  filter_upwards [(tendsto_order.mp (hv i)).2 eps (by linarith)] with top htop
  exact (hfinite top (rate i)).2.trans (by linarith)

/-- At the exact source quotas of (39), the normalized terminal
correction has an explicit finite bound and vanishes in the
volume-then-cut order on the original signed fair-profile law. -/
theorem eventually_actualMarkedTerminalCorrection_source (n : ℕ) :
    ∃ (b : ℕ) (hb : 0 < b), Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧ 4*(n+3)*(12+30*(n+6)) < b ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (q : I), (q : ℝ) = p → ∀ [NeZero (box p)],
      ∀ (anchor : Site (n+3)) (axis : Fin (n+3)) (K : ℕ) (flux : Bool),
      let B := box p
      let D : ℝ := (n+3 : ℕ)
      let C := 2*b*B
      let A : ℝ := 4 + (2*3^(n+3) : ℕ)*2
      let short := (p*(((C*b : ℕ) : ℝ)+2))^4
      let long := (2*p)^4 * (4*D * (((C*b : ℕ) : ℝ)^4 * (2*A*(b : ℝ)^4*(p^2)^2)))
      let sites (top : ℕ) := CutVolume.cellSites anchor (B*b^top)
      let exterior (top : ℕ) := (exteriorPortCount (sites top) : ℝ) / (sites top).card
      let correction (top : ℕ) (rate : I) :=
        let base := sampledCellBase (sites top) anchor B (lineMarkQuota p) (expansionSliceQuota p)
          (sourceTrailMarkQuota (n+3) p) (c*p*(B:ℝ)) true
        let corners z := frontierCorners anchor B b top (base z)
        let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
        actualMarkedTerminalCorrection corners inside (q : ℝ) rate axis K flux / ((q : ℝ)*(sites top).card)
      (∀ top rate, 0 ≤ correction top rate ∧ correction top rate ≤
        markedTerminalEnvelope D K p short long (exterior top) rate) ∧
      (∀ {Λ : Type} (cuts : Filter Λ) (rate : Λ → I),
        Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0) →
        OrderedUpper cuts (fun top i => correction top (rate i)) 0) := by
  obtain ⟨b,hodd,hsize,hgap,c,hc,hW⟩ := exists_odd_momentFullBoxWitnessBound n
  have hb : 0 < b := (show 0 < 16*(3^(n+3)+2) by positivity).trans_le hsize
  exact ⟨b,hb,hodd,hsize,hgap,c,hc,
    actualMarkedTerminalCorrection_source_of_witness n b hb hsize c hW⟩

end

end LorentzMirror.Affine.Raw
