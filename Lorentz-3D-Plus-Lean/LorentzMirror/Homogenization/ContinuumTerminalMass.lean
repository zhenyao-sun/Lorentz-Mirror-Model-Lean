import LorentzMirror.Homogenization.RareRoot.DoubleSourceSpatialLimit
import LorentzMirror.Homogenization.SpatialCellVolume
import LorentzMirror.Foundation.Symmetry
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Int.Interval

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization
open Moments Retention

noncomputable section
variable {d : ℕ}

/-- A half-open box in the physical Euclidean chart. -/
def terminalMassBox (l u : Space d) : Set (Space d) :=
  {x | ∀ i, l i ≤ x i ∧ x i < u i}

def terminalMassBoxVolume (l u : Space d) : ℝ := ∏ i, (u i - l i)

theorem terminalMassBox_measurableSet (l u : Space d) : MeasurableSet (terminalMassBox l u) := by
  have h : terminalMassBox l u = WithLp.ofLp ⁻¹' pi univ (fun i => Ico (l i) (u i)) := by
    ext x
    simp [terminalMassBox,Set.mem_pi]
  rw [h]
  exact ((measurableSet_pi finite_univ.countable).mpr (Or.inl fun _ _ => measurableSet_Ico)).preimage
    (WithLp.measurable_ofLp 2 (Fin d → ℝ))

theorem terminalMassBox_volume (l u : Space d) (hlu : ∀ i, l i ≤ u i) :
    volume (terminalMassBox l u) = ENNReal.ofReal (terminalMassBoxVolume l u) := by
  let f : Space d → (Fin d → ℝ) := WithLp.ofLp
  let box := pi univ (fun i => Ico (l i) (u i))
  have hf : MeasurePreserving f volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hm : MeasurableSet box :=
    (measurableSet_pi finite_univ.countable).mpr (Or.inl fun _ _ => measurableSet_Ico)
  have he : terminalMassBox l u = f ⁻¹' box := by
    ext x
    simp [terminalMassBox,box,f,Set.mem_pi]
  rw [he, ← Measure.map_apply hf.measurable hm, hf.map_eq, Real.volume_pi_Ico]
  unfold terminalMassBoxVolume
  rw [ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ => sub_nonneg.mpr (hlu i)

def terminalMassMeshPoint (ε : ℝ) (x : Site d) : Space d :=
  WithLp.toLp 2 (fun i => ε * (x i : ℝ))

/-- Candidate sites whose rescaled physical lower corners fall in the
given half-open box. This includes its literal lower faces. -/
def terminalMassSites (ε : ℝ) (l u : Space d) : Finset (Site d) :=
  Finset.univ.pi (fun i => Finset.Ico ⌈l i / ε⌉ ⌈u i / ε⌉) |>.map
    ⟨fun x i => x i (Finset.mem_univ i), fun x y h => by
      funext i hi
      exact congrFun h i⟩

theorem mem_terminalMassSites {ε : ℝ} (hε : 0 < ε) (l u : Space d) (x : Site d) :
    x ∈ terminalMassSites ε l u ↔ terminalMassMeshPoint ε x ∈ terminalMassBox l u := by
  have hh : x ∈ terminalMassSites ε l u ↔ ∀ i, x i ∈ Finset.Ico ⌈l i / ε⌉ ⌈u i / ε⌉ := by
    constructor
    · intro hx i
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_pi.mp hy) i (Finset.mem_univ i)
    · intro hx
      exact Finset.mem_map.mpr ⟨fun i _ => x i,Finset.mem_pi.mpr fun i _ => hx i,rfl⟩
  rw [hh]
  change (∀ i, x i ∈ Finset.Ico ⌈l i / ε⌉ ⌈u i / ε⌉) ↔
    ∀ i, l i ≤ ε * (x i : ℝ) ∧ ε * (x i : ℝ) < u i
  apply forall_congr'
  intro i
  rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil, div_le_iff₀ hε, lt_div_iff₀ hε, mul_comm (x i : ℝ)]

theorem terminalMassSites_card (ε : ℝ) (l u : Space d) :
    (terminalMassSites ε l u).card = ∏ i, (Finset.Ico ⌈l i / ε⌉ ⌈u i / ε⌉).card := by
  simp [terminalMassSites,Finset.card_pi]

private theorem scaled_ceil_sub_abs_le (ε : ℝ) (hε : 0 < ε) (a : ℝ) :
    |ε * (⌈a / ε⌉ : ℤ) - a| ≤ ε := by
  have hlo := mul_le_mul_of_nonneg_left (Int.le_ceil (a / ε)) hε.le
  have hup := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one (a / ε)).le hε.le
  have he : ε * (a / ε) = a := by field_simp
  rw [he] at hlo
  rw [mul_add,he,mul_one] at hup
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

theorem terminalMassSites_scaled_card_tendsto (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ i, l i ≤ u i) :
    Tendsto (fun k => (ε k)^d * ((terminalMassSites (ε k) l u).card : ℝ))
      atTop (𝓝 (terminalMassBoxVolume l u)) := by
  let len (i : Fin d) (k : ℕ) : ℝ := ε k * ((Finset.Ico ⌈l i / ε k⌉ ⌈u i / ε k⌉).card : ℝ)
  have hlen (i : Fin d) : Tendsto (len i) atTop (𝓝 (u i - l i)) := by
    have hf (a : ℝ) : Tendsto (fun k => ε k * (⌈a / ε k⌉ : ℤ)) atTop (𝓝 a) := by
      have hzero : Tendsto (fun k => ε k * (⌈a / ε k⌉ : ℤ) - a) atTop (𝓝 0) :=
        squeeze_zero_norm (fun k => by simpa [Real.norm_eq_abs] using scaled_ceil_sub_abs_le (ε k) (hε k) a) hlim
      simpa only [sub_add_cancel,zero_add] using hzero.add_const a
    convert (hf (u i)).sub (hf (l i)) using 1
    funext k
    have hc := Int.card_Ico_of_le _ _ (Int.ceil_mono (div_le_div_of_nonneg_right (hlu i) (hε k).le))
    have hc' : ((Finset.Ico ⌈l i / ε k⌉ ⌈u i / ε k⌉).card : ℝ) =
        (⌈u i / ε k⌉ : ℤ) - (⌈l i / ε k⌉ : ℤ) := by exact_mod_cast hc
    change ε k * ((Finset.Ico ⌈l i / ε k⌉ ⌈u i / ε k⌉).card : ℝ) = _
    rw [hc',mul_sub]
  unfold terminalMassBoxVolume
  convert tendsto_finsetProd (Finset.univ : Finset (Fin d)) (fun i _ => hlen i) using 1
  funext k
  simp only [terminalMassSites_card, Nat.cast_prod, len, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Positive coordinate representatives name distinct physical bonds. -/
def terminalMassBondEmbedding (i : Fin d) : Site d ↪ PhysicalBond d where
  toFun x := physicalBond (x,(i,true))
  inj' x y h := by
    rcases physicalBond_eq_iff.mp h with he | he
    · exact (congrArg Prod.fst he).symm
    · have hb := congrArg (fun s : State d => s.2.2) he
      simp [reverseState, Port.opposite] at hb

/-- The source's continuum scaling uses physical cut probability ε². -/
def quadraticTerminalCutRate (ε : ℝ) (hε : 0 < ε) (hle : ε ≤ 1) : I :=
  ⟨ε^2,sq_nonneg _,by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hle)]⟩

/-- Four times the original double-source indicator on each unoriented
positive-coordinate bond, with the physical spatial weight. -/
def terminalBoxMassDirection (ε : ℝ) (l u : Space d) (i : Fin d)
    (rank : State d → ℕ) (z : DoubleSourceSample d) : ℝ :=
  ε^(d-2) * ∑ x ∈ terminalMassSites ε l u,
    (doubleSourceEvent (x,(i,true)) rank).indicator (fun _ => 4) z

/-- The density in every positive coordinate direction is the original
single-direction nonreturning probability. -/
def terminalEscapeDensity (p : ℝ) (v : Port d) : ℝ :=
  (environmentLaw d p).real {ω | Nonreturning ω (0,v)}

/-- The total physical double-source mass counts all positive-coordinate
representatives, once per bond. -/
def terminalBoxMass (ε : ℝ) (l u : Space d)
    (rank : State d → ℕ) (z : DoubleSourceSample d) : ℝ :=
  ∑ i, terminalBoxMassDirection ε l u i rank z

theorem terminalMassScale_eq (ε : ℝ) (hd : 2 ≤ d) :
    ε^(d-2) * ε^2 = ε^d := by
  rw [← pow_add,Nat.sub_add_cancel hd]

theorem terminalMass_expectedCuts_tendsto_atTop (hd : 2 < d)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hlim : Tendsto ε atTop (𝓝 0))
    (l u : Space d) (hlu : ∀ i, l i < u i) :
    Tendsto (fun k => ((terminalMassSites (ε k) l u).card : ℝ) * (ε k)^2) atTop atTop := by
  have hvol : 0 < terminalMassBoxVolume l u :=
    Finset.prod_pos fun i _ => sub_pos.mpr (hlu i)
  have hL := terminalMassSites_scaled_card_tendsto ε hε hlim l u (fun i => (hlu i).le)
  have hpos : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hε⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hpos
  have hpow := (tendsto_pow_atTop (α := ℝ) (show d-2 ≠ 0 by omega)).comp hinv
  refine (hL.pos_mul_atTop hvol hpow).congr ?_
  intro k
  change (ε k)^d * (terminalMassSites (ε k) l u).card * ((ε k)⁻¹)^(d-2) = _
  rw [← terminalMassScale_eq (ε k) hd.le, inv_pow]
  field_simp [ne_of_gt (hε k)]

/-- Exact continuum normalization of the checked discrete count on a
physical half-open box, at cut probability ε². The dimension restriction
is used in the growth of the expected number of cuts in the box. -/
theorem terminalBoxMassDirection_L1_tendsto (hd : 2 < d) (p : ℝ) (i : Fin d)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ j, l j < u j)
    (rank : State d → ℕ) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    Tendsto (fun k => ∫ z, |terminalBoxMassDirection (ε k) l u i rank z -
        terminalEscapeDensity p (i,true) * terminalMassBoxVolume l u|
      ∂doubleSourceSampleLaw d p (rate k)) atTop (𝓝 0) := by
  intro rate
  let S (k : ℕ) := terminalMassSites (ε k) l u
  let E := terminalMassBondEmbedding i
  let W (k : ℕ) := (S k).map E
  let inv := Function.invFun E
  let a (_ : ℕ) (r : PhysicalBond d) : State d := (inv r,(i,true))
  let θ := terminalEscapeDensity p (i,true)
  let N (k : ℕ) := ((W k).card : ℝ) * (rate k : ℝ)
  let B (k : ℕ) := (ε k)^d * ((S k).card : ℝ)
  have hN : Tendsto N atTop atTop := by
    simpa only [N,W,Finset.card_map,rate,quadraticTerminalCutRate] using
      terminalMass_expectedCuts_tendsto_atTop hd ε hε hlim l u hlu
  have hW : Tendsto (fun k => (W k).card) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [tendsto_atTop.1 hN (m : ℝ)] with k hk
    exact_mod_cast hk.trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (rate k).property.2)
  have hr (k : ℕ) : 0 < (rate k : ℝ) := sq_pos_of_pos (hε k)
  have hRate : Tendsto (fun k => (rate k : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [rate,quadraticTerminalCutRate] using hlim.pow 2,Eventually.of_forall hr⟩
  have hleft := Function.leftInverse_invFun E.injective
  have ha (k : ℕ) (r : PhysicalBond d) (h : r ∈ W k) : physicalBond (a k r) = r := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp h
    change E (inv (E x)) = E x
    exact congrArg E (hleft x)
  let score (k : ℕ) (z : DoubleSourceSample d) :=
    ∑ x ∈ S k, (doubleSourceEvent (x,(i,true)) rank).indicator (fun _ => (4 : ℝ)) z
  have hs (k : ℕ) (z : DoubleSourceSample d) :
      (∑ r ∈ W k, (1 : ℝ) * (doubleSourceEvent (a k r) rank).indicator (fun _ => 4) z) =
        score k z := by
    change (∑ r ∈ (S k).map E, _) = _
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : inv (E x) = x := hleft x
    simp [a, he]
  let μ (k : ℕ) := doubleSourceSampleLaw d p (rate k)
  have hI (k : ℕ) : IsProbabilityMeasure (μ k) := by
    unfold μ doubleSourceSampleLaw cutSampleLaw latticeCutLaw commonSignLaw
    infer_instance
  let D (k : ℕ) (z : DoubleSourceSample d) := score k z - θ * N k
  have hD : Tendsto (fun k => (∫ z, |D k z| ∂μ k) / N k) atTop (𝓝 0) := by
    have hh := doubleSourceCount_average_tendsto p (i,true) rate hr hRate rank W a
      (fun _ _ => 1) ha (fun _ _ _ => rfl) (fun _ _ => by simp) hW hN
    simp only [hs,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    convert hh using 1
    funext k
    have hc : θ * N k = (rate k : ℝ) * θ * (W k).card := by dsimp [N]; ring
    simp only [D,hc]
    rfl
  have hB : Tendsto B atTop (𝓝 (terminalMassBoxVolume l u)) :=
    terminalMassSites_scaled_card_tendsto ε hε hlim l u (fun j => (hlu j).le)
  have hscale (k : ℕ) : (ε k)^(d-2) * N k = B k := by
    change (ε k)^(d-2) * ((((S k).map E).card : ℝ) * (ε k)^2) = (ε k)^d * (S k).card
    rw [Finset.card_map, mul_comm ((S k).card : ℝ) ((ε k)^2), ← mul_assoc,
      terminalMassScale_eq (ε k) hd.le]
  have hIscore (k : ℕ) : Integrable (score k) (μ k) := by
    have := hI k
    exact integrable_finsetSum _ fun x _ =>
      (integrable_const (4 : ℝ)).indicator (measurableSet_doubleSourceEvent _ _)
  have hDscaled : Tendsto (fun k => (ε k)^(d-2) * ∫ z, |D k z| ∂μ k) atTop (𝓝 0) := by
    have hh := hB.mul hD
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    rw [← hscale k, mul_assoc]
    field_simp [hk.ne']
  have hdet : Tendsto (fun k => |θ * B k - θ * terminalMassBoxVolume l u|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,Real.norm_eq_abs] using
      ((hB.const_mul θ).sub_const (θ * terminalMassBoxVolume l u)).norm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun k => (ε k)^(d-2) * (∫ z, |D k z| ∂μ k) +
      |θ * B k - θ * terminalMassBoxVolume l u|) atTop (𝓝 0) from by
        simpa only [add_zero] using hDscaled.add hdet)
    (fun k => integral_nonneg fun _ => abs_nonneg _) ?_
  intro k
  have := hI k
  change (∫ z, |terminalBoxMassDirection (ε k) l u i rank z - θ * terminalMassBoxVolume l u| ∂μ k) ≤
    (ε k)^(d-2) * (∫ z, |D k z| ∂μ k) + |θ * B k - θ * terminalMassBoxVolume l u|
  have hconst : (∫ _z : DoubleSourceSample d, |θ * B k - θ * terminalMassBoxVolume l u| ∂μ k) =
      |θ * B k - θ * terminalMassBoxVolume l u| := by simp [measureReal_def]
  have hDk : Integrable (D k) (μ k) := (hIscore k).sub (integrable_const (θ * N k))
  have hDi : Integrable (fun z => (ε k)^(d-2) * |D k z|) (μ k) :=
    hDk.abs.const_mul _
  rw [← integral_const_mul, ← hconst, ← integral_add hDi (integrable_const _)]
  apply integral_mono
  · exact (((hIscore k).const_mul _).sub (integrable_const _)).abs
  · exact hDi.add (integrable_const _)
  intro z
  change |(ε k)^(d-2) * score k z - θ * terminalMassBoxVolume l u| ≤ _
  have he : (ε k)^(d-2) * score k z - θ * terminalMassBoxVolume l u =
      (ε k)^(d-2) * D k z + (θ * B k - θ * terminalMassBoxVolume l u) := by
    rw [← hscale k]
    unfold D
    ring
  rw [he]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg (hε k).le _)]

/-- All positive coordinate directions contribute to the same spatial
box density. No independence between the directional counts is used. -/
theorem terminalBoxMass_L1_tendsto (hd : 2 < d) (p : ℝ) (v : Port d)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ j, l j < u j)
    (rank : State d → ℕ) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    Tendsto (fun k => ∫ z, |terminalBoxMass (ε k) l u rank z -
        ((d : ℝ) * terminalEscapeDensity p v) * terminalMassBoxVolume l u|
      ∂doubleSourceSampleLaw d p (rate k)) atTop (𝓝 0) := by
  intro rate
  let θ := terminalEscapeDensity p v
  let μ k := doubleSourceSampleLaw d p (rate k)
  let err (i : Fin d) (k : ℕ) (z : DoubleSourceSample d) :=
    terminalBoxMassDirection (ε k) l u i rank z - θ * terminalMassBoxVolume l u
  have he (i : Fin d) : terminalEscapeDensity p (i,true) = θ :=
    congrArg ENNReal.toReal (LatticeSymmetry.nonreturning_mass_direction_independent p (i,true) v)
  have hlim' (i : Fin d) :
      Tendsto (fun k => ∫ z, |err i k z| ∂μ k) atTop (𝓝 0) := by
    simpa only [he,err,μ,rate] using terminalBoxMassDirection_L1_tendsto hd p i ε hε hle hlim l u hlu rank
  have ht := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => hlim' i)
  simp only [Finset.sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => integral_nonneg fun _ => abs_nonneg _) ?_
  intro k
  have : IsProbabilityMeasure (μ k) := by
    unfold μ doubleSourceSampleLaw cutSampleLaw latticeCutLaw commonSignLaw
    infer_instance
  have hi (i : Fin d) : Integrable (err i k) (μ k) := by
    unfold err terminalBoxMassDirection
    apply Integrable.sub _ (integrable_const _)
    apply Integrable.const_mul
    exact integrable_finsetSum _ fun x _ =>
      (integrable_const (4 : ℝ)).indicator (measurableSet_doubleSourceEvent _ _)
  change (∫ z, |terminalBoxMass (ε k) l u rank z - (d*θ)*terminalMassBoxVolume l u| ∂μ k) ≤
    ∑ i, ∫ z, |err i k z| ∂μ k
  rw [← integral_finsetSum _ (fun i _ => (hi i).abs)]
  have hEq (z : DoubleSourceSample d) :
      terminalBoxMass (ε k) l u rank z - (d*θ)*terminalMassBoxVolume l u = ∑ i, err i k z := by
    simp [terminalBoxMass,err,Finset.sum_sub_distrib,mul_assoc]
  simp_rw [hEq]
  refine integral_mono (integrable_finsetSum _ (fun i _ => hi i)).abs
    (integrable_finsetSum _ (fun i _ => (hi i).abs)) ?_
  intro z
  simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin d)) (fun i => err i k z)

end
end LorentzMirror.Homogenization
