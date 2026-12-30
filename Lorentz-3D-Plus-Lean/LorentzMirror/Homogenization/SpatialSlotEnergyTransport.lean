import LorentzMirror.Homogenization.SpatialCesaroSlotEnergy
import LorentzMirror.Homogenization.SpatialPrefixTransport
import LorentzMirror.Homogenization.SpatialStationarity
import LorentzMirror.Homogenization.CellRootNormalization

open MeasureTheory
open scoped Classical BigOperators InnerProductSpace

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- Translate the finite named slot and exactly transport its signed physical
arrow. The payoff is composed with the same physical translation. -/
theorem rebaseFiniteGroundedCesaroSlotGradient (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω))
    (f : State d → ℂ) (N : ℕ) (a : PhysicalDart d) :
    let U := rebaseVolume V x
    let t := pathSignsTransport (rebaseFullJumpEquiv V x ω)
      (rebaseFullJumpEquiv_reverse V x ω) s
    finiteGroundedCesaroSlotGradient U (translate x ω) (rebaseBox K x) s (f ∘ shiftState x) N a =
      finiteGroundedCesaroSlotGradient V ω K t f N (shiftPhysicalDart x a) := by
  intro U t
  let A := U.orientationFromSigns (translate x ω) (rebaseBox K x) s
  let D := V.orientationFromSigns ω K t
  let J := rebaseArrowEquiv V x ω K s
  have hi : Function.Injective (shiftPhysicalDart x) :=
    Sum.map_injective.mpr ⟨shiftState_injective x,shiftState_injective x⟩
  have hname (e : U.Arrow (translate x ω) (rebaseBox K x) A) :
      physicalArrowName V ω K D (J e) =
        shiftPhysicalDart x (physicalArrowName U (translate x ω) (rebaseBox K x) A e) :=
    rebaseArrowEquiv_name V x ω K s e
  have heq (q : PhysicalDart d) :
      chartGroundedCesaroMean
        (physicalPortWalkChart U (translate x ω) (rebaseBox K x) A) (f ∘ shiftState x) N q =
        chartGroundedCesaroMean (physicalPortWalkChart V ω K D) f N (shiftPhysicalDart x q) := by
    cases q with
    | inl p => exact rebaseChart_cesaroMean V x ω K s (.inl p) f N
    | inr _ => rfl
  by_cases h : ∃ e, physicalArrowName U (translate x ω) (rebaseBox K x) A e = a
  · obtain ⟨e,he⟩ := h
    rw [← he,← hname e,finiteGroundedCesaroSlotGradient_at_arrow,
      finiteGroundedCesaroSlotGradient_at_arrow,finiteGroundedCesaroArrowGradient,
      finiteGroundedCesaroArrowGradient,heq,heq,hname e,rebaseArrowEquiv_end V x ω K s e]
  · have hn : ¬ ∃ e, physicalArrowName V ω K D e = shiftPhysicalDart x a := by
      rintro ⟨e,he⟩
      refine h ⟨J.symm e,hi ?_⟩
      rw [← hname (J.symm e),Equiv.apply_symm_apply]
      exact he
    simp [finiteGroundedCesaroSlotGradient,A,D,h,hn]

/-- The exact finite slot has no change in magnitude when a translated
terminal payoff differs by a common unit phase. -/
theorem finiteGroundedCesaroSlotGradient_const_mul (V : CutVolume d)
    (ω : Environment d) (K : Finset (Site d)) (s : V.PathSigns ω)
    (f : State d → ℂ) (c : ℂ) (N : ℕ) (a : PhysicalDart d) :
    finiteGroundedCesaroSlotGradient V ω K s (fun t => c * f t) N a =
      c * finiteGroundedCesaroSlotGradient V ω K s f N a := by
  have hscale (A : PortWalkChart d) (q : PhysicalDart d) :
      chartGroundedCesaroMean A (fun t => c * f t) N q = c * chartGroundedCesaroMean A f N q := by
    cases q with
    | inl a => exact chartCesaroMean_const_mul A f c N (.inl a)
    | inr a => simp [chartGroundedCesaroMean]
  unfold finiteGroundedCesaroSlotGradient
  split
  · simp only [finiteGroundedCesaroArrowGradient, hscale, mul_sub]
  · simp

/-- The physical Fourier payoff at an actual labelled bond midpoint. -/
noncomputable def midpointFourierPayoff (k : Space d) (ε : ℝ) (a : State d) : ℂ :=
  Complex.exp ((ε * ⟪k, bondMidpoint a⟫_ℝ : ℝ) * Complex.I)

theorem norm_midpointFourierPayoff (k : Space d) (ε : ℝ) (a : State d) :
    ‖midpointFourierPayoff k ε a‖ = 1 := by
  simp [midpointFourierPayoff,Complex.norm_exp]

theorem midpointFourierPayoff_shift (k : Space d) (ε : ℝ) (x : Site d) (a : State d) :
    midpointFourierPayoff k ε (shiftState x a) =
      Complex.exp ((ε * ⟪k, realSite x⟫_ℝ : ℝ) * Complex.I) * midpointFourierPayoff k ε a := by
  simp only [midpointFourierPayoff,bondMidpoint_shiftState,inner_add_right,mul_add,
    Complex.ofReal_add,add_mul,Complex.exp_add]

theorem rebaseFiniteGroundedCesaroFourier_normSq (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω))
    (k : Space d) (ε : ℝ) (N : ℕ) (a : PhysicalDart d) :
    let U := rebaseVolume V x
    let t := pathSignsTransport (rebaseFullJumpEquiv V x ω)
      (rebaseFullJumpEquiv_reverse V x ω) s
    Complex.normSq
      (finiteGroundedCesaroSlotGradient U (translate x ω) (rebaseBox K x) s (midpointFourierPayoff k ε) N a) =
      Complex.normSq
        (finiteGroundedCesaroSlotGradient V ω K t (midpointFourierPayoff k ε) N (shiftPhysicalDart x a)) := by
  intro U t
  let c := Complex.exp ((ε * ⟪k, realSite x⟫_ℝ : ℝ) * Complex.I)
  have hc : Complex.normSq c = 1 := by
    rw [← Complex.sq_norm]
    simp [c,Complex.norm_exp]
  have hf : midpointFourierPayoff k ε ∘ shiftState x = fun a => c * midpointFourierPayoff k ε a :=
    funext (midpointFourierPayoff_shift k ε x)
  rw [← rebaseFiniteGroundedCesaroSlotGradient V x ω K s, hf,
    finiteGroundedCesaroSlotGradient_const_mul,Complex.normSq_mul,hc,one_mul]

/-- The fixed-slot sweep over ambient roots is injective in actual
physical labels and is bounded by the full finite-box energy. -/
theorem ambientCesaroSlotEnergy_sum_le (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (s : V.PathSigns ω) (f : State d → ℂ) (N B m : ℕ)
    (hB : 0 < B) (a : PhysicalDart d) :
    (∑ c : AmbientCell d m, Complex.normSq
      (finiteGroundedCesaroSlotGradient V ω K s f N (shiftPhysicalDart (ambientCellCorner B c) a))) ≤
      ∑ j ∈ finiteGroundedArrowSlots V ω K s, Complex.normSq
        (finiteGroundedCesaroSlotGradient V ω K s f N j) := by
  let g (c : AmbientCell d m) := shiftPhysicalDart (ambientCellCorner B c) a
  have hg : Function.Injective g := by
    cases a with
    | inl a =>
      intro u v h
      exact ambientCellOffset_injective hB a.1 (congrArg Prod.fst (Sum.inl.inj h))
    | inr a =>
      intro u v h
      exact ambientCellOffset_injective hB a.1 (congrArg Prod.fst (Sum.inr.inj h))
  let S := finiteGroundedArrowSlots V ω K s
  let idx := Finset.univ.filter fun c : AmbientCell d m => g c ∈ S
  let F := fun j => Complex.normSq (finiteGroundedCesaroSlotGradient V ω K s f N j)
  have hzero (c : AmbientCell d m) (hc : g c ∉ S) : F (g c) = 0 := by
    have hn : ¬ ∃ e, physicalArrowName V ω K (V.orientationFromSigns ω K s) e = g c := by
      rintro ⟨e,he⟩
      apply hc
      exact Finset.mem_map.mpr ⟨e,Finset.mem_univ e,he⟩
    rw [show F (g c) = Complex.normSq (finiteGroundedCesaroSlotGradient V ω K s f N (g c)) from rfl, finiteGroundedCesaroSlotGradient,dite_eq_right hn,Complex.normSq_zero]
  have hsub : idx.map ⟨g,hg⟩ ⊆ S := by
    rintro j hj
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp hc).2
  change (∑ c, F (g c)) ≤ ∑ j ∈ S, F j
  calc
    _ = ∑ c ∈ idx, F (g c) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ => by
        by_cases hc : g c ∈ S
        · simp [hc]
        · simp [hc,hzero c hc]
    _ = ∑ j ∈ idx.map ⟨g,hg⟩, F j := by simp only [Finset.sum_map,Function.Embedding.coeFn_mk]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Complex.normSq_nonneg _)

/-- Conditional over the true independent signs, the translated Fourier
slot square equals the square on the uncentered physical label. -/
theorem rebaseCesaroFourierEnergy_integral_signs (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (k : Space d) (ε : ℝ) (N : ℕ) (a : PhysicalDart d) :
    (∫ bits, Complex.normSq (finiteGroundedCesaroSlotGradient (rebaseVolume V x)
      (translate x ω) (rebaseBox K x) (sharedPhysicalPathSigns (rebaseVolume V x) (translate x ω) rank hr bits)
      (midpointFourierPayoff k ε) N a) ∂commonSignLaw d) =
    ∫ bits, Complex.normSq (finiteGroundedCesaroSlotGradient V ω K
      (sharedPhysicalPathSigns V ω rank hr bits) (midpointFourierPayoff k ε) N
      (shiftPhysicalDart x a)) ∂commonSignLaw d := by
  let U := rebaseVolume V x
  let η := translate x ω
  let E := pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω)
  let g (s : V.PathSigns ω) :=
    Complex.normSq (finiteGroundedCesaroSlotGradient V ω K s (midpointFourierPayoff k ε) N (shiftPhysicalDart x a))
  let f₁ := E ∘ sharedPhysicalPathSigns U η rank hr
  let f₂ := sharedPhysicalPathSigns V ω rank hr
  have hm (W : CutVolume d) (ζ : Environment d) : Measurable (sharedPhysicalPathSigns W ζ rank hr) :=
    measurable_to_countable' (measurableSet_sharedPhysicalPathSigns W ζ rank hr)
  have hf₁ : Measurable f₁ := (measurable_of_countable E).comp (hm U η)
  have hf₂ : Measurable f₂ := hm V ω
  have hg : Measurable g := measurable_of_countable _
  have hmap : (commonSignLaw d).map f₁ = (commonSignLaw d).map f₂ :=
    commonSignLaw_pathSignsTransport (rebaseFullJumpEquiv V x ω)
      (rebaseFullJumpEquiv_reverse V x ω) rank rank hr hr
  calc
    _ = ∫ bits, g (f₁ bits) ∂commonSignLaw d :=
      integral_congr_ae (Filter.Eventually.of_forall fun bits =>
        rebaseFiniteGroundedCesaroFourier_normSq V x ω K _ k ε N a)
    _ = ∫ t, g t ∂(commonSignLaw d).map f₁ :=
      (integral_map hf₁.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ t, g t ∂(commonSignLaw d).map f₂ := by rw [hmap]
    _ = _ := integral_map hf₂.aemeasurable hg.aestronglyMeasurable

/-- Sign conditioning and the uniform ambient-root average give the
finite per-site energy estimate for a named Fourier slot. -/
theorem ambientCesaroFourierEnergy_integral_signs_le (V : CutVolume d) {B m : ℕ}
    (hB : 0 < B) (hm : 0 < m) (hV : V.sites = cube d (B*m))
    (ω : Environment d) (K : Finset (Site d)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (k : Space d) (ε : ℝ) (N : ℕ) (hN : N ≠ 0) (a : PhysicalDart d) :
    ((∑ c : AmbientCell d m,
      let x := ambientCellCorner B c
      let U := rebaseVolume V x
      ∫ bits, Complex.normSq (finiteGroundedCesaroSlotGradient U (translate x ω) (rebaseBox K x)
        (sharedPhysicalPathSigns U (translate x ω) rank hr bits) (midpointFourierPayoff k ε) N a)
        ∂commonSignLaw d) / Fintype.card (AmbientCell d m)) ≤
      (B : ℝ)^d * (2 * (Fintype.card V.Terminal : ℝ) / V.sites.card + 8 * (d : ℝ) / N) := by
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let μ := commonSignLaw d
  let F (c : AmbientCell d m) (s : V.PathSigns ω) :=
    Complex.normSq (finiteGroundedCesaroSlotGradient V ω K s (midpointFourierPayoff k ε) N
      (shiftPhysicalDart (ambientCellCorner B c) a))
  let G := 2 * (Fintype.card V.Terminal : ℝ) + (8 * (d : ℝ) / N) * V.sites.card
  let S := sharedPhysicalPathSigns V ω rank hr
  have hs : Measurable S := measurable_to_countable' (measurableSet_sharedPhysicalPathSigns V ω rank hr)
  letI : IsFiniteMeasure (μ.map S) := μ.isFiniteMeasure_map S
  have hf (c : AmbientCell d m) : Integrable (fun bits => F c (S bits)) μ := by
    have h : Integrable (F c) (μ.map S) := (SimpleFunc.ofFinite (F c)).integrable_of_isFiniteMeasure
    exact (integrable_map_measure (measurable_of_countable (F c)).aestronglyMeasurable hs.aemeasurable).mp h
  simp_rw [rebaseCesaroFourierEnergy_integral_signs]
  change ((∑ c, ∫ bits, F c (S bits) ∂μ) / _) ≤ _
  have hG : (∫ bits, ∑ c, F c (S bits) ∂μ) ≤ G := by
    have H : Integrable (fun bits => ∑ c, F c (S bits)) μ :=
      integrable_finset_sum _ (fun c _ => hf c)
    calc
      _ ≤ ∫ _bits, G ∂μ := by
        refine integral_mono H (integrable_const G) fun bits => ?_
        have h := (ambientCesaroSlotEnergy_sum_le V ω K (S bits) (midpointFourierPayoff k ε) N B m hB a).trans
          (finiteGroundedCesaroSlotGradient_energy_le V ω K (S bits) (midpointFourierPayoff k ε)
            N hN fun q => (norm_midpointFourierPayoff k ε q).le)
        refine h.trans ?_
        have hTerm :
            (∑ t : V.Terminal, if V.IsSource ω K (V.orientationFromSigns ω K (S bits)) t then (0 : ℝ) else 1) ≤
              (Fintype.card V.Terminal : ℝ) := by
          calc
            _ ≤ ∑ _ : V.Terminal, (1 : ℝ) := Finset.sum_le_sum fun t _ => by split <;> norm_num
            _ = _ := by simp
        dsimp [G]
        linarith
      _ = G := by simp [μ]
  rw [← integral_finset_sum _ fun c _ => hf c]
  refine (div_le_div_of_nonneg_right hG (by positivity)).trans (le_of_eq ?_)
  have hvpos : 0 < (V.sites.card : ℝ) := by rw [hV,card_cube]; positivity
  have hratio := ambientCell_volume_ratio (d := d) B m hm
  rw [← hV] at hratio
  rw [← hratio]
  dsimp [G]
  have hC : (Fintype.card (AmbientCell d m) : ℝ) ≠ 0 := by
    haveI : Nonempty (AmbientCell d m) := ⟨fun _ => ⟨0,hm⟩⟩
    exact_mod_cast (Fintype.card_pos (α := AmbientCell d m)).ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp [hvpos.ne',hC,hN']

end LorentzMirror.Homogenization
