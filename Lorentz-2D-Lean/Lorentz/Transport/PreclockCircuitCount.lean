module

public import Lorentz.Transport.CircuitWireBound
public import Lorentz.Transport.CircuitCutLocality
public import Lorentz.ForwardPacking

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Network.PhysicalEnergy CenteredMean ForwardPacking MeasureTheory UniqueRay Function
open scoped Classical ENNReal

/-- Candidate circuits are bounded before looking at startup lifetimes,
nominations or active vertices. -/
noncomputable def preclockCircuits (code : Dart ↪ ℕ) (inside : Finset Vertex)
    (ω : Config) (v : ℕ) : Finset Dart :=
  (windowDarts inside).filter fun e ↦ CircuitRepresentative code ω e ∧
    (∀ d ∈ circuitTrace ω e, d ∈ windowDarts inside) ∧ circuitInBin (circuitTrace ω e) v

theorem preclockCircuits_mono_window (code : Dart ↪ ℕ) {inside larger : Finset Vertex}
    (h : inside ⊆ larger) (ω : Config) (v : ℕ) :
    preclockCircuits code inside ω v ⊆ preclockCircuits code larger ω v := by
  have hW : windowDarts inside ⊆ windowDarts larger := fun d hd ↦
    (mem_windowDarts _ _).mpr (((mem_windowDarts _ _).mp hd).imp (fun hx ↦ h hx) (fun hx ↦ h hx))
  intro d hd
  obtain ⟨hD,hrep,htrace,hbin⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hW hD,hrep,(fun e he ↦ hW (htrace e he)),hbin⟩

theorem transportCircuits_bin_subset_preclock (code : Dart ↪ ℕ) (inside active : Finset Vertex)
    (ω : Config) (cap v : ℕ) :
    (transportCircuits code inside active ω cap).filter
      (fun e ↦ circuitInBin (circuitTrace ω e) v) ⊆ preclockCircuits code inside ω v := by
  intro e he
  obtain ⟨h,hbin⟩ := Finset.mem_filter.mp he
  obtain ⟨hed,hrep,hwin,_⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨hed,hrep,hwin,hbin⟩

theorem preclockCircuits_eq_of_inside_agree {inside : Finset Vertex} {ω η : Config}
    (h : ∀ x ∈ inside, ω x = η x) (code : Dart ↪ ℕ) (v : ℕ) :
    preclockCircuits code inside η v = preclockCircuits code inside ω v := by
  have hsub {a b : Config} (h : ∀ x ∈ inside, a x = b x) :
      preclockCircuits code inside a v ⊆ preclockCircuits code inside b v := by
    intro tag ht
    obtain ⟨hd,hrep,hin,hbin⟩ := Finset.mem_filter.mp ht
    obtain ⟨hper,heq⟩ := circuitTrace_eq_of_inside_agree h hrep.1 hin
    refine Finset.mem_filter.mpr ⟨hd,⟨hper,?_⟩,?_⟩
    · intro e he
      apply hrep.2
      rw [UniqueRay.SameRay] at he ⊢
      rw [exists_or,← circuitTrace_signed_mem hper,← circuitTrace_signed_mem hper,heq] at he
      rwa [exists_or,← circuitTrace_signed_mem hrep.1,← circuitTrace_signed_mem hrep.1]
    · rw [heq]
      exact ⟨hin,hbin⟩
  exact Finset.Subset.antisymm (hsub (fun x hx ↦ (h x hx).symm)) (hsub h)

theorem measurable_preclockCircuitCount (code : Dart ↪ ℕ) (inside : Finset Vertex) (v : ℕ) :
    Measurable fun ω : Config ↦ (preclockCircuits code inside ω v).card := by
  let x₀ : Config := fun _ ↦ .straight
  let observe (ω : Config) (z : inside) := ω z.val
  have ho : Measurable observe := Measurable.of_eval fun z ↦ measurable_pi_apply z.val
  let count (p : inside → Pairing) := (preclockCircuits code inside (fill inside x₀ p) v).card
  have he : (fun ω : Config ↦ (preclockCircuits code inside ω v).card) = count ∘ observe := by
    funext ω
    exact congrArg Finset.card (preclockCircuits_eq_of_inside_agree
      (fun x hx ↦ by simp [observe,Exposure.fill,hx]) code v).symm
  rw [he]
  exact (measurable_of_finite count).comp ho

theorem vertex_mem_square_of_dist {c x : Vertex} {r : ℕ}
    (h : dist c.toPoint x.toPoint ≤ (r : ℝ)) : x ∈ square c r := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at h
  rw [mem_square]
  simp only [Vertex.toPoint] at h
  obtain ⟨⟨a,b⟩,⟨d,e⟩⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (show (c.1 : ℝ)-(r : ℝ) ≤ (x.1 : ℝ) by linarith only [b])
  · exact_mod_cast (show (x.1 : ℝ) ≤ (c.1 : ℝ)+(r : ℝ) by linarith only [a])
  · exact_mod_cast (show (c.2 : ℝ)-(r : ℝ) ≤ (x.2 : ℝ) by linarith only [e])
  · exact_mod_cast (show (x.2 : ℝ) ≤ (c.2 : ℝ)+(r : ℝ) by linarith only [d])

theorem point_mem_trimmedWhole {trace : List Dart} {d : Dart} (hd : d ∈ trace)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    d.point t ∈ TraceSegment.trimmedPoints trace 0 1 := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hd
  exact ⟨i,t,by simpa [TraceSegment.lower,TraceSegment.upper] using ht,by rw [hi]⟩

private theorem circuitInBin_endpoint_dist {ω : Config} {tag : Dart} (hp : Periodic ω tag)
    {v : ℕ} (hb : circuitInBin (circuitTrace ω tag) v)
    {e : Dart} (he : e ∈ circuitTrace ω tag) {x : Vertex} (hx : x = e.head ∨ x = e.tail) :
    dist tag.tail.toPoint x.toPoint ≤ (2 : ℝ) * (2 : ℝ)^v := by
  have ht : tag ∈ circuitTrace ω tag := (mem_circuitTrace_iff hp).mpr ⟨0,rfl⟩
  have htag : tag.tail.toPoint ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1 := by
    simpa [Dart.point] using point_mem_trimmedWhole ht (t := 0) (by norm_num)
  have hpt : x.toPoint ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1 := by
    rcases hx with rfl | rfl
    · simpa [Dart.point] using point_mem_trimmedWhole he (t := 1) (by norm_num)
    · simpa [Dart.point] using point_mem_trimmedWhole he (t := 0) (by norm_num)
  exact ((supdist_le_euclidean _ _).trans (hb.2 _ htag _ hpt).le).trans_eq (by rw [pow_succ'])

/-- Circuits contained in the local window are covered by a deterministic
dyadic grid of smaller packing windows. Each circuit is contained in a
single small packing square chosen using its representative dart. -/
theorem preclockCircuits_card_le_localPacking (code : Dart ↪ ℕ) (c : Vertex) (r v k : ℕ)
    (hk : 0 < k) (hr : r ≤ 8 * (2^v * k) + 1) (ω : Config) :
    (preclockCircuits code (square c r) ω v).card ≤
      ∑ i : DyadicGrid k, let x := c + dyadicCenter (2^v) k i
        packingNumber ω (square x (8*2^v+1)) (squarePoints x (8*2^v)) ((2:ℝ)^v) := by
  classical
  let D := (2:ℕ)^v
  let x (i : DyadicGrid k) := c + dyadicCenter D k i
  let C (i : DyadicGrid k) := preclockCircuits code (square (x i) (3*D)) ω v
  let B := preclockCircuits code (square c r) ω v
  have hcov : B ⊆ Finset.univ.biUnion C := by
    intro tag htag
    obtain ⟨ht,hrep,hwin,hbin⟩ := Finset.mem_filter.mp htag
    have htC := (mem_square _ _ _).mp ((mem_windowDarts _ _).mp ht).1
    have ht' : tag.tail - c ∈ square 0 (8*(D*k)+1) := by
      rw [mem_square]
      simp only [Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add,Prod.fst_sub,Prod.snd_sub]
      have hr' : (r : ℤ) ≤ (8*(D*k)+1 : ℕ) := by exact_mod_cast hr
      omega
    obtain ⟨i,hi⟩ := dyadic_grid_covers D k (pow_pos (by norm_num) _) hk ht'
    have hi' : tag.tail ∈ square (x i) D := by
      rw [mem_square] at hi ⊢
      simp only [x,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hi ⊢
      omega
    have hends (e : Dart) (he : e ∈ circuitTrace ω tag) (z : Vertex) (hz : z = e.head ∨ z = e.tail) :
        z ∈ square (x i) (3*D) := by
      apply vertex_mem_square_of_dist
      have ht := dist_toPoint_le_of_mem_square hi'
      have hd := circuitInBin_endpoint_dist hrep.1 hbin he hz
      have hh := dist_triangle (x i).toPoint tag.tail.toPoint z.toPoint
      have hD : (D : ℝ) = (2 : ℝ)^v := by simp [D]
      rw [hD] at ht
      push_cast
      rw [hD]
      linarith only [hh,ht,hd]
    have hW (e : Dart) (he : e ∈ circuitTrace ω tag) : e ∈ windowDarts (square (x i) (3*D)) :=
      (mem_windowDarts _ _).mpr ⟨hends e he _ (Or.inr rfl),hends e he _ (Or.inl rfl)⟩
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨hW tag ((mem_circuitTrace_iff hrep.1).mpr ⟨0,rfl⟩),hrep,hW,hbin⟩⟩
  apply (Finset.card_le_card hcov).trans ((Finset.card_biUnion_le).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  apply (representativeCircuits_card_le_packing code (x i) (3*D) v ω (C i)
    (fun e he ↦ (Finset.mem_filter.mp he).2.1) (fun e he ↦ (Finset.mem_filter.mp he).2.2.1)
    (fun e he ↦ (Finset.mem_filter.mp he).2.2.2)).trans
  apply packingNumber_mono
  · exact square_mono _ (by omega : 3*D ≤ 8*D+1)
  · intro z hz
    change z ∈ squarePoints (x i) (8*D)
    unfold squarePoints at hz ⊢
    push_cast at hz ⊢
    have hp : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith only [hp,hz.1],by linarith only [hp,hz.2.1],
      by linarith only [hp,hz.2.2.1],by linarith only [hp,hz.2.2.2]⟩
  · exact le_rfl

/-- Genuine iid upper tail for the pre-clock circuit list in a local
physical box, with the squared number of dyadic windows as prefactor. -/
theorem preclockCircuits_iid_count_tail (q : ℝ) (hq : 0 < q ∧ q < 1)
    (code : Dart ↪ ℕ) (c : Vertex) (r v k : ℕ)
    (hk : 0 < k) (hr : r ≤ 8*(2^v*k)+1) {N : ℝ} (hN : 0 < N) :
    iidLaw q hq {ω | N ≤ ((preclockCircuits code (square c r) ω v).card : ℝ)} ≤
      ENNReal.ofReal (((19 * (k : ℝ))^2 * κ q hq v) / N) := by
  classical
  let μ := iidLaw q hq
  let x (i : DyadicGrid k) := c + dyadicCenter (2^v) k i
  let P (i : DyadicGrid k) (ω : Config) : ℝ :=
    packingNumber ω (square (x i) (8*2^v+1)) (squarePoints (x i) (8*2^v)) ((2:ℝ)^v)
  let f (ω : Config) : ℝ := (∑ i : DyadicGrid k, P i ω) / N
  have hi (i : DyadicGrid k) : Integrable (P i) μ := integrable_squarePacking μ _ _ _
  have hf : Integrable f μ :=
    (integrable_finsetSum Finset.univ (fun i _ ↦ hi i)).div_const N
  have hmean (i : DyadicGrid k) : ∫ ω, P i ω ∂μ ≤ κ q hq v := by
    unfold P μ
    rw [mean_squarePacking_translate]
    exact le_add_of_nonneg_left zero_le_one
  have he : ∫ ω, f ω ∂μ ≤ ((19*(k : ℝ))^2 * κ q hq v) / N := by
    rw [show f = fun ω ↦ (∑ i : DyadicGrid k, P i ω) / N from rfl,
      integral_div, integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
    apply div_le_div_of_nonneg_right _ hN.le
    exact (Finset.sum_le_sum (fun i _ ↦ hmean i)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,pow_two])
  apply le_trans _ (ENNReal.ofReal_le_ofReal he)
  apply hf.measure_le_integral (ae_of_all _ (fun ω ↦ div_nonneg (Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)) hN.le))
  intro ω hω
  apply (le_div_iff₀ hN).mpr
  rw [one_mul]
  have hnum := Nat.cast_le (α := ℝ).2 (preclockCircuits_card_le_localPacking code c r v k hk hr ω)
  push_cast at hnum
  exact (show N ≤ ((preclockCircuits code (square c r) ω v).card : ℝ) from hω).trans hnum


/-- The count tail transfers to the actual finite exposure law whenever
the local physical window is contained in the sampled domain. -/
theorem preclockCircuits_exposure_count_tail_of_window {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (p : sites → Pairing) i, (∑ x ∈ (tile i).sites,
      (tile i).siteMass q mass (Exposure.fill sites exterior p) x) ≤ 1)
    (code : Dart ↪ ℕ) (c : Vertex) (r v k : ℕ) (W : Finset Vertex) (hW : W ⊆ square c r)
    (hsite : W ⊆ sites)
    (hk : 0 < k) (hr : r ≤ 8*(2^v*k)+1) {N : ℝ} (hN : 0 < N) :
    finiteExposureLaw sites exterior tile q hq mass hcap {a |
      N ≤ ((preclockCircuits code W (Exposure.fill sites exterior a.1) v).card : ℝ)} ≤
      ENNReal.ofReal (((19*(k : ℝ))^2 * κ q hq v) / N) := by
  classical
  let E : Set (sites → Pairing) := {p |
    N ≤ ((preclockCircuits code W (Exposure.fill sites exterior p) v).card : ℝ)}
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  change μ (Prod.fst ⁻¹' E) ≤ _
  rw [← Measure.map_apply measurable_fst hE,finiteExposureLaw_physical_marginal,
    Measure.map_apply (Measurable.of_eval (fun x ↦ measurable_pi_apply x.val)) hE]
  have he : sites.restrict ⁻¹' E = {ω | N ≤ ((preclockCircuits code W ω v).card : ℝ)} := by
    ext ω
    change (N ≤ ((preclockCircuits code W (Exposure.fill sites exterior (sites.restrict ω)) v).card : ℝ)) ↔ _
    rw [preclockCircuits_eq_of_inside_agree (ω := ω)
      (fun x hx ↦ by simp [Exposure.fill,hsite hx]) code v]
    rfl
  rw [he]
  refine (measure_mono fun ω hω ↦ ?_).trans (preclockCircuits_iid_count_tail q hq code c r v k hk hr hN)
  change N ≤ ((preclockCircuits code W ω v).card : ℝ) at hω
  change N ≤ ((preclockCircuits code (square c r) ω v).card : ℝ)
  exact hω.trans (by exact_mod_cast Finset.card_le_card (preclockCircuits_mono_window code hW ω v))

theorem preclockCircuits_exposure_count_tail {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (p : sites → Pairing) i, (∑ x ∈ (tile i).sites,
      (tile i).siteMass q mass (Exposure.fill sites exterior p) x) ≤ 1)
    (code : Dart ↪ ℕ) (c : Vertex) (r v k : ℕ) (hsite : square c r ⊆ sites)
    (hk : 0 < k) (hr : r ≤ 8*(2^v*k)+1) {N : ℝ} (hN : 0 < N) :
    finiteExposureLaw sites exterior tile q hq mass hcap {a |
      N ≤ ((preclockCircuits code (square c r) (Exposure.fill sites exterior a.1) v).card : ℝ)} ≤
      ENNReal.ofReal (((19*(k : ℝ))^2 * κ q hq v) / N) :=
  preclockCircuits_exposure_count_tail_of_window sites exterior tile q hq mass hcap code c r v k
    (square c r) Finset.Subset.rfl hsite hk hr hN

end Lorentz.Transport
