module

public import Lorentz.Transport.ChosenLocal
public import Lorentz.ExposureAnchorCrowding
public import Lorentz.Transport.ChosenBand
public import Lorentz.Transport.CircuitCost

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry ScaleParameterBudget ArmCollisionSums MeasureTheory ProbabilityTheory
  Network.PhysicalEnergy Surgery UniqueRay
open scoped Classical ENNReal Topology
open Filter

/-- Both clocks of one surviving center are tested before any
nomination is read. The mark retains its independent exponential tail. -/
theorem clockLaw_potential_mark_tail {ι : Type*} [Fintype ι] (i : ι) {s z : ℝ}
    (hs : 0 ≤ s) (hz : 0 ≤ z) :
    clockLaw ι {v | s < v (.inl i) ∧ z < v (.inr i)} =
      ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (Real.exp (-4000 * z)) := by
  let _ : ∀ k : ι ⊕ ι, IsProbabilityMeasure (expMeasure (exposureClockRate k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (by cases k <;> norm_num [exposureClockRate])
  have hi : iIndepFun (fun k : ι ⊕ ι ↦ Function.eval k) (clockLaw ι) :=
    iIndepFun_pi (X := fun _ : ι ⊕ ι ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  have hindep := hi.indepFun (show (.inl i : ι ⊕ ι) ≠ .inr i from by intro h; cases h)
  have hp := hindep.measure_inter_preimage_eq_mul (Set.Ioi s) (Set.Ioi z) measurableSet_Ioi measurableSet_Ioi
  have hmark : clockLaw ι (Function.eval (.inr i) ⁻¹' Set.Ioi z) =
      ENNReal.ofReal (Real.exp (-4000 * z)) := by
    let _ : IsProbabilityMeasure (expMeasure 4000) := isProbabilityMeasure_expMeasure (by norm_num)
    have hm : (clockLaw ι).map (Function.eval (.inr i)) = expMeasure 4000 :=
      (measurePreserving_eval (fun k : ι ⊕ ι ↦ expMeasure (exposureClockRate k)) (.inr i)).map_eq
    rw [← Measure.map_apply (measurable_pi_apply (.inr i : ι ⊕ ι)) measurableSet_Ioi, hm]
    have h := expMeasure_tail (show (0 : ℝ) < 4000 by norm_num) hz
    have h' : (expMeasure 4000).real (Set.Ioi z) = Real.exp (-4000 * z) := by
      rw [h]
      congr 1
      ring
    rw [← h',measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hp.trans (congrArg₂ (· * ·) (clockLaw_lifetime_tail i hs) hmark)

/-- The large-mark event on the actual finite exposure law, including
centers whose nomination outcomes are empty. -/
theorem finiteExposureLaw_potential_mark_window_le {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile) (q : ℝ)
    (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ x : sites → Pairing, ∀ i, (∑ y ∈ (tile i).sites,
      (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (window : Finset ι) {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) :
    finiteExposureLaw sites exterior tile q hq mass hcap
      {o | ∃ i ∈ window, s < o.2.2 (.inl i) ∧ z < o.2.2 (.inr i)} ≤
      ENNReal.ofReal ((window.card : ℝ) * Real.exp (-s) * Real.exp (-4000 * z)) := by
  let E : Set (ι ⊕ ι → ℝ) := ⋃ i ∈ window, {v | s < v (.inl i) ∧ z < v (.inr i)}
  have he (i : ι) : MeasurableSet {v : ι ⊕ ι → ℝ | s < v (.inl i) ∧ z < v (.inr i)} :=
    (measurableSet_Ioi.preimage (measurable_pi_apply (.inl i : ι ⊕ ι))).inter
      (measurableSet_Ioi.preimage (measurable_pi_apply (.inr i : ι ⊕ ι)))
  have hE : MeasurableSet E := MeasurableSet.biUnion window.finite_toSet.countable (fun i _ ↦ he i)
  have hmap : Measurable (fun o : ExposureOutcome ι sites ↦ o.2.2) := measurable_snd.comp measurable_snd
  have heq : {o : ExposureOutcome ι sites | ∃ i ∈ window, s < o.2.2 (.inl i) ∧ z < o.2.2 (.inr i)} =
      (fun o : ExposureOutcome ι sites ↦ o.2.2) ⁻¹' E := by
    ext o
    change (∃ i ∈ window, s < o.2.2 (.inl i) ∧ z < o.2.2 (.inr i)) ↔ o.2.2 ∈ E
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
    tauto
  rw [heq, ← Measure.map_apply hmap hE, finiteExposureLaw_clock_marginal]
  refine (measure_biUnion_finset_le window _).trans_eq ?_
  simp_rw [clockLaw_potential_mark_tail _ hs hz, Finset.sum_const, nsmul_eq_mul,
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  ring

/-- Count every potential center in a chosen box by its actual grid
location. This count includes empty tiles, since their lifetime and
mark still enter separation tests. -/
noncomputable def chosenCentersInBox (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ) (j : ℕ)
    (anchor center : Vertex) (R : ℝ) : Finset (Center q hq n j) :=
  Finset.univ.filter fun i ↦ dist center.toPoint
    (tileCenter anchor (selectedMeshIndex q hq n j) i.val).toPoint ≤ R

theorem chosenCentersInBox_potential_mark_le {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) (center : Vertex) {W s : ℝ}
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hM : 1 ≤ moderate q hq n j)
    (hcap : ∀ ω i, (∑ x ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω x) ≤ 1) :
    let M := moderate q hq n j
    let Z := chosenCentersInBox q hq n j input.anchor center (W * blockSide q hq n j s)
    finiteExposureLaw input.sites input.exterior input.tile q hq input.mass
      (fun a ↦ hcap (fill input.sites input.exterior a))
      {o | ∃ i ∈ Z, s < o.2.2 (.inl i) ∧ Real.log M / 40 < o.2.2 (.inr i)} ≤
        ENNReal.ofReal ((2 * W + 5)^2 * M ^ (-88 : ℝ)) := by
  intro M Z
  let whereAt (i : Center q hq n j) := tileCenter input.anchor (selectedMeshIndex q hq n j) i.val
  let points := Z.image whereAt
  let cell (i : Center q hq n j) : NominationTile :=
    ⟨{whereAt i},fun _ ↦ ∅,fun _ ↦ Finset.empty_subset _,fun _ ↦ rfl,by simp⟩
  have hP (y : Vertex) (hy : y ∈ points) : dist center.toPoint y.toPoint ≤ W * blockSide q hq n j s := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hi).2
  have htile (i : Center q hq n j) (y : Vertex) (hy : y ∈ (cell i).sites) :
      dist (whereAt i).toPoint y.toPoint ≤ mesh q hq n j := by
    obtain rfl := Finset.mem_singleton.mp hy
    simp [dist_self,mesh,show (0 : ℝ) ≤ 2 ^ selectedMeshIndex q hq n j from by positivity]
  have hset : resamplingRegionTiles Z cell points = Z := by
    apply Finset.filter_eq_self.mpr
    intro i hi
    refine ⟨whereAt i,Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,Finset.mem_image_of_mem _ hi⟩⟩
  have hcount := chosenRegionTiles_mean_le q hq n j input.anchor center cell Z points hW hs hM hP htile
  rw [hset] at hcount
  have htail : Real.exp (-4000 * (Real.log M / 40)) = M ^ (-100 : ℝ) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hM)]
    congr 1
    ring
  have hz : 0 ≤ Real.log M / 40 := div_nonneg (Real.log_nonneg hM) (by norm_num)
  have h := finiteExposureLaw_potential_mark_window_le input.sites input.exterior input.tile q hq input.mass
    (fun a ↦ hcap (fill input.sites input.exterior a)) Z hs hz
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [htail]
  calc
    _ ≤ ((2 * W + 5)^2 * M ^ 12) * M ^ (-100 : ℝ) :=
      mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg (zero_le_one.trans hM) _)
    _ = _ := by
      rw [mul_assoc]
      have he : M ^ (12 : ℕ) * M ^ (-100 : ℝ) = M ^ (-88 : ℝ) := by
        rw [← Real.rpow_natCast M 12, ← Real.rpow_add (zero_lt_one.trans_le hM)]
        norm_num
        rfl
      change (2 * W + 5)^2 * (M ^ (12 : ℕ) * M ^ (-100 : ℝ)) = _
      rw [he]

/-- A contained circuit supplies the actual first port-to-port return
at each of its heads. If the circuit revisits the head, use the first
of those returns and keep only its physical prefix. -/
theorem containedCircuit_returnWithin {inside : Set Vertex} (ω : Config) (tag b : Dart) {D : ℝ}
    (hp : Periodic ω tag) (hb : b ∈ circuitTrace ω tag)
    (hin : ∀ d ∈ circuitTrace ω tag, d.head ∈ inside)
    (hdiam : diameterAtMost D (circuitTrace ω tag)) :
    ReturnWithin ω b.head inside (diameterAtMost D) := by
  classical
  obtain ⟨middle,hrot,hmem,_⟩ := circuitTrace_after_contact hp hb
  let e := successor ω b
  let L := circuitTrace ω e
  have hrot' : L = (e :: middle) ++ [b] := hrot
  have hlast : L.getLast? = some b := List.getLast?_eq_some_iff.mpr ⟨e :: middle,hrot'⟩
  have hpos : 0 < L.length := by rw [hrot']; simp
  have hlastIdx : L[L.length-1]'(by omega) = b := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hlast
    exact hlast
  have hget (i : ℕ) (hi : i < L.length) : L[i] = (successor ω)^[i] e := by
    simp [L,circuitTrace]
  have hbound : ((successor ω)^[L.length-1] e).head = b.head := by
    rw [← hget (L.length-1) (by omega),hlastIdx]
  have hreturn : ∃ i, ((successor ω)^[i] e).head = b.head := ⟨_,hbound⟩
  let m := Nat.find hreturn
  have hle : m ≤ L.length-1 := Nat.find_min' hreturn hbound
  have hstop : ((successor ω)^[m] e).head = b.head := Nat.find_spec hreturn
  have hmem' (j : ℕ) (hj : j ≤ m) : (successor ω)^[j] e ∈ circuitTrace ω tag := by
    apply (hmem _).mp
    have hj' : j < L.length := by omega
    rw [← hget j hj']
    exact List.getElem_mem _
  have he : Dart.mk b.head e.direction = e := by
    apply Dart.ext
    · exact (successor_tail ω b).symm
    · rfl
  refine ⟨e.direction,m,?_⟩
  dsimp only
  rw [he]
  refine ⟨?_,?_,?_⟩
  · exact hstop
  · intro j hj
    exact ⟨hin _ (hmem' j hj.le), fun he ↦ Nat.find_min' hreturn he |>.not_gt hj⟩
  · have hprefix (d : Dart) (hd : d ∈ dartPrefix ω e m) : d ∈ circuitTrace ω tag := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
      exact hmem' j.val (by have := j.isLt; omega)
    exact fun d hd f hf x hx y hy ↦ hdiam d (hprefix d hd) f (hprefix f hf) x hx y hy

/-- A below-band circuit contributing a star in a chosen box forces a
large mark at a potential center in the enlarged box. The implication
uses the actual physical first return in the finite energy cut. -/
theorem chosenLowCircuit_has_large_mark_eventually (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (center : Vertex) (W s : ℝ)
      (_hW : 0 ≤ W) (_hs : 0 ≤ s),
      let inside := square input.anchor (energyRadius n j)
      let region := inside.filter fun y ↦ dist center.toPoint y.toPoint ≤ W * blockSide q hq n j s
      let g := proximity q hq n j
      let S := startTime q hq n j
      let α := alpha q hq n j
      let M := moderate q hq n j
      let Z := chosenCentersInBox q hq n j input.anchor center ((W+1) * blockSide q hq n j s)
      ∀ (o : ExposureOutcome (Center q hq n j) input.sites)
        (_htile : ∀ (i : Center q hq n j) y, y ∈ (input.tile i).sites →
          dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint y.toPoint ≤ mesh q hq n j)
        (_hnom : ∀ i y, o.2.1 i = some y → y ∈ (input.tile i).sites)
        (code : Dart ↪ ℕ) (cap : ℕ) (tag : Dart) (v : ℕ) (y : Vertex),
        let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
          (centerDistance q hq n input.anchor j) g S s α o
        let ω := sample.field input.exterior
        tag ∈ transportCircuits code inside sample.active ω cap →
        circuitInBin (circuitTrace ω tag) v →
        y ∈ region → y ∈ circuitActiveHeads sample.active (circuitTrace ω tag) →
        (2 : ℝ)^v < g s * M ^ (-(1 / 10 : ℝ)) →
        ∃ i ∈ Z, s < o.2.2 (.inl i) ∧ Real.log M / 40 < o.2.2 (.inr i) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [chosenBand_cutoff_le_test_eventually q hq n h,
    hM.eventually_ge_atTop 1] with j hcut hm
  intro input center W s hW hs inside region g S α M Z o htile hnom code cap tag v y sample ω
    htag hbin hy hhead hv
  obtain ⟨hyActive,b,hb,hbHead⟩ := mem_circuitActiveHeads.mp hhead
  have hrep := (Finset.mem_filter.mp htag).2
  have hin (d : Dart) (hd : d ∈ circuitTrace ω tag) : d.head ∈ inside :=
    (mem_windowDarts inside d).mp (hrep.2.1 d hd) |>.2
  have hdiam : diameterAtMost (2 * (2 : ℝ)^v) (circuitTrace ω tag) := by
    intro d hd e he u hu w hw
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hd
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp he
    have hdu : d.point u ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1 := by
      refine ⟨i,u,?_,?_⟩
      · simpa [TraceSegment.lower,TraceSegment.upper] using hu
      · rw [← hi]
    have hew : e.point w ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1 := by
      refine ⟨k,w,?_,?_⟩
      · simpa [TraceSegment.lower,TraceSegment.upper] using hw
      · rw [← hk]
    simpa only [pow_succ,mul_comm] using (hbin.2 _ hdu _ hew).le
  have hreturn := containedCircuit_returnWithin ω tag b hrep.1.1 hb hin hdiam
  rw [hbHead] at hreturn
  have hact : y ∈ sample.active := hyActive
  rw [SquareSample.fromExposure_active_eq] at hact
  obtain ⟨i,hi,hyI⟩ := Finset.mem_biUnion.mp hact
  have htest := (Finset.mem_filter.mp hi).2
  have hiNom : o.2.1 i = some y := by
    cases he : o.2.1 i with
    | none => simp [he] at hyI
    | some z =>
      have heq : y = z := by simpa [he] using hyI
      exact congrArg some heq.symm
  have hraw : ReturnWithin (fill input.sites input.exterior o.1) y inside
      (diameterAtMost (2 * (2 : ℝ)^v)) := by
    apply (ReturnWithin.congr _).mp hreturn
    intro z hz _
    exact SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ _ hz
  have hmark : Real.log M / 40 < o.2.2 (.inr i) := by
    by_contra! hn
    obtain ⟨z,_,hz,hreturnTest⟩ := htest.2
    have heq := Option.some.inj (hz.symm.trans hiNom)
    subst z
    apply hreturnTest
    refine hraw.mono Set.Subset.rfl (fun _ hd e he f hf a ha b hb ↦ ?_)
    exact (hd e he f hf a ha b hb).trans
      ((mul_le_mul_of_nonneg_left hv.le (by norm_num)).trans (hcut s _ hn))
  have hmesh : mesh q hq n j ≤ blockSide q hq n j s := by
    change mesh q hq n j ≤ M ^ 6 * (mesh q hq n j * Real.exp (s / 2))
    have hd : 0 ≤ mesh q hq n j := by unfold mesh; positivity
    exact (le_mul_of_one_le_right hd (Real.one_le_exp (by positivity))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm))
  have hinBox : i ∈ Z := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have ht := dist_triangle center.toPoint y.toPoint (tileCenter input.anchor
      (selectedMeshIndex q hq n j) i.val).toPoint
    have hnear := htile i y (hnom i y hiNom)
    have hreg := (Finset.mem_filter.mp hy).2
    rw [dist_comm y.toPoint] at ht
    linarith only [ht,hnear,hreg,hmesh]
  exact ⟨i,hinBox,htest.1.1,hmark⟩

end Lorentz.Transport
