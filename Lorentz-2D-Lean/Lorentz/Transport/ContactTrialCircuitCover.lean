module

public import Lorentz.Transport.ChosenContactTrialBudget

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory ScaleParameterBudget Function Filter Network.PhysicalEnergy
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "L" => blockSide q hq n
local notation "M" => moderate q hq n
local notation "Outcome" => ExposureOutcome (Center q hq n j)

/-- The narrow window around a contributing circuit. The event is read
with the actual physical field and both physical clocks. -/
noncomputable def circuitHasBadContactBox (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) (o : Outcome input.sites) (trace : List Dart) : Prop :=
  ∃ b ∈ chosenResamplingBoxes input s,
    let center := contactTrialBoxCenter input s b
    (∀ e ∈ trace, dist center.toPoint e.head.toPoint ≤ 3 * L j s ∧
      dist center.toPoint e.tail.toPoint ≤ 3 * L j s) ∧
    o ∈ chosenContactException input code center (chosenTrialRegion input center (4*L j s))
      (energyRadius n j) v count s 8

/-- Every contributing circuit fits inside a narrow trial window
centred at a score box. When no narrow window rejects it, one such
box supplies its good local contact record. -/
theorem exists_goodContactBox_of_not_bad (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) (o : Outcome input.sites)
    (inside : Finset Vertex) (hi : inside = square input.anchor (energyRadius n j))
    (active : Finset Vertex) (ω : Config) (cap : ℕ) (tag : Dart)
    (hL : mesh q hq n j ≤ L j s) (hv : (2 : ℝ)^v ≤ L j s)
    (htag : tag ∈ transportCircuits code inside active ω cap)
    (hbin : circuitInBin (circuitTrace ω tag) v)
    (hgood : ¬ circuitHasBadContactBox input code s v count o (circuitTrace ω tag)) :
    ∃ b ∈ chosenResamplingBoxes input s,
      let center := contactTrialBoxCenter input s b
      tag ∈ preclockCircuits code (chosenTrialRegion input center (4 * L j s)) ω v ∧
      o ∉ chosenContactException input code center (chosenTrialRegion input center (4 * L j s))
        (energyRadius n j) v count s 8 := by
  subst inside
  obtain ⟨hTag,hrep,hinside,_⟩ := Finset.mem_filter.mp htag
  obtain ⟨b,hb,hnear⟩ := chosenResamplingBoxes_covers input s hL tag.tail ((mem_windowDarts _ _).mp hTag).1
  let center := contactTrialBoxCenter input s b
  change dist center.toPoint tag.tail.toPoint ≤ L j s at hnear
  have htagMem : tag ∈ circuitTrace ω tag := (mem_circuitTrace_iff hrep.1).mpr ⟨0,rfl⟩
  have htagPoint : tag.tail.toPoint ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1 := by
    simpa [Dart.point] using point_mem_trimmedWhole htagMem (t := 0) (by norm_num)
  have hdist (d : Dart) (hd : d ∈ circuitTrace ω tag) (x : Vertex) (hx : x = d.head ∨ x = d.tail) :
      dist center.toPoint x.toPoint ≤ 3 * L j s := by
    have hxPoint : x.toPoint ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1 := by
      rcases hx with rfl | rfl
      · simpa [Dart.point] using point_mem_trimmedWhole hd (t := 1) (by norm_num)
      · simpa [Dart.point] using point_mem_trimmedWhole hd (t := 0) (by norm_num)
    have hdiam := (supdist_le_euclidean _ _).trans (hbin.2 _ htagPoint _ hxPoint).le
    rw [pow_succ'] at hdiam
    linarith only [dist_triangle center.toPoint tag.tail.toPoint x.toPoint,hnear,hdiam,hv]
  have hwin (d : Dart) (hd : d ∈ circuitTrace ω tag) :
      d ∈ windowDarts (chosenTrialRegion input center (4 * L j s)) := by
    obtain ⟨ht,hh⟩ := (mem_windowDarts _ _).mp (hinside d hd)
    have hnonneg : 0 ≤ L j s := (by positivity : 0 ≤ (2 : ℝ)^v).trans hv
    exact (mem_windowDarts _ _).mpr ⟨Finset.mem_filter.mpr ⟨ht,by
      linarith only [hdist d hd d.tail (Or.inr rfl),hnonneg]⟩,Finset.mem_filter.mpr ⟨hh,by
      linarith only [hdist d hd d.head (Or.inl rfl),hnonneg]⟩⟩
  exact ⟨b,hb,Finset.mem_filter.mpr ⟨hwin tag htagMem,hrep,hwin,hbin⟩,fun h ↦
    hgood ⟨b,hb,(fun d hd ↦ ⟨hdist d hd d.head (Or.inl rfl),hdist d hd d.tail (Or.inr rfl)⟩),h⟩⟩

/-- A contained good circuit has its actual linear-sized family of
retained contacts in a chart selected away from the specified mark. -/
theorem exists_chosenRetainedContactChart (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v m cap : ℕ) (o : Outcome input.sites)
    (hanchor : input.anchor = 0) (hL : mesh q hq n j ≤ L j s) (hv : (2 : ℝ)^v ≤ L j s)
    (hm : 0 < m) (hcap : (cap : ℝ) ≤ (m : ℝ) / 4)
    (htile : Pairwise fun i a ↦ Disjoint (input.tile i).sites (input.tile a).sites)
    (active : Finset Vertex) (tag : Dart) (mark : Vertex)
    (htag : tag ∈ transportCircuits code (square input.anchor (energyRadius n j)) active
      (fill input.sites input.exterior o.1) cap)
    (hbin : circuitInBin (circuitTrace (fill input.sites input.exterior o.1) tag) v)
    (hgood : ¬ circuitHasBadContactBox input code s v m o (circuitTrace (fill input.sites input.exterior o.1) tag)) :
    ∃ (C : RetainedContactChart (fill input.sites input.exterior o.1) tag mark (energyRadius n j) v)
      (u : Fin 256), (m : ℝ) / 4 ≤
      ((C.retainedReturns u (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i)) (startTime q hq n j)
        o.2.2 (active.image (rotateVertex^[C.turn.val]))).card : ℝ) := by
  let ω := fill input.sites input.exterior o.1
  obtain ⟨b,_,hp,hgood⟩ := exists_goodContactBox_of_not_bad input code s v m o _ rfl active ω cap tag hL hv htag hbin hgood
  obtain ⟨_,hrep,hin,_,_,hlen⟩ := Finset.mem_filter.mp htag
  obtain ⟨C⟩ := RetainedContactChart.exists_of_circuit (mark := mark) hrep.1 hbin (fun e he ↦ by
    obtain ⟨ht,hh⟩ := (mem_windowDarts _ _).mp (hin e he)
    simpa only [hanchor] using And.intro hh ht)
  let rotated := active.image (rotateVertex^[C.turn.val])
  have hrot : (circuitActiveHeads rotated (circuitTrace C.field C.start)).length =
      (circuitActiveHeads active (circuitTrace ω tag)).length := by
    change (circuitActiveHeads rotated (circuitTrace ((rotateConfig^[C.turn.val]) ω) ((Dart.rotate^[C.turn.val]) tag))).length = _
    rw [(circuitTrace_rotate_iterate_of_periodic hrep.1 C.turn.val).2]
    simp only [circuitActiveHeads,List.map_map,Function.comp_def,iterated_rotatedDart_head,
      List.filter_map,List.length_map]
    have hmap (x : Vertex) : (rotateVertex^[C.turn.val]) x ∈ rotated ↔ x ∈ active := by
      constructor
      · intro hx
        obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hx
        exact (rotateVertex.injective.iterate C.turn.val heq) ▸ hy
      · exact Finset.mem_image_of_mem _
    simpa only [hmap,ω]
  have hc : ((circuitActiveHeads rotated (circuitTrace C.field C.start)).length : ℝ) ≤ (m : ℝ)/4 := by
    rw [hrot]
    exact (Nat.cast_le.mpr hlen).trans hcap
  obtain ⟨u,hu⟩ := chosenContactRetained_of_good input code (contactTrialBoxCenter input s b)
    (chosenTrialRegion input (contactTrialBoxCenter input s b) (4*L j s)) (energyRadius n j)
    v m s 8 o hgood hm tag hp mark C htile rotated hc
  exact ⟨C,u,hu⟩

open Network in
/-- The actual contribution from in-band circuits assigned to a bad
physical box, under the sample's actual active mask. -/
noncomputable def badContactCircuitCharge (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) (o : Outcome input.sites) : ℝ :=
  let inside := square input.anchor (energyRadius n j)
  let a := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j) o
  let ω := a.field input.exterior
  let geo := energyGeometry q hq n input.anchor j
  let cap := depthScoreCap (M j)
  ∑ tag ∈ (transportCircuits code inside a.active ω cap).filter (fun tag ↦
    circuitInBin (circuitTrace ω tag) v ∧ circuitHasBadContactBox input code s v count o (circuitTrace ω tag)),
    ∑ y ∈ (Finset.univ : Finset (Active inside a.active)).filter
      (fun x ↦ x.val ∈ circuitActiveHeads a.active (circuitTrace ω tag)), H geo ω y

private theorem headStar_nonneg {inside active : Finset Vertex} (geo : Network.PhysicalEnergy.Geometry)
    (ω : Config) (y : Active inside active) : 0 ≤ H geo ω y := by
  unfold H activeStar stepSq
  positivity

set_option maxHeartbeats 700000 in
/-- A bad input circuit's entire star charge is covered by the enlarged
bad event at each score box that sees an active visit. This uses
physical distance and never compares the different stars on a circuit. -/
theorem badContactCircuitCharge_le_boxStars (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) (o : Outcome input.sites)
    (hL : mesh q hq n j ≤ L j s) (hcount : 0 < count) :
    let inside := square input.anchor (energyRadius n j)
    let a := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
      (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j) o
    let geo := energyGeometry q hq n input.anchor j
    badContactCircuitCharge input code s v count o ≤
      ∑ b ∈ chosenResamplingBoxes input s,
        let center := contactTrialBoxCenter input s b
        if o ∈ chosenContactException input code center (chosenTrialRegion input center (14*L j s))
            (energyRadius n j) v count s 16 then
          2 * physicalRegionalStar geo input.exterior (chosenTrialRegion input center (L j s)) a
        else 0 := by
  classical
  intro inside a geo
  let ω := a.field input.exterior
  let cap := depthScoreCap (M j)
  let boxes := chosenResamplingBoxes input s
  let center := contactTrialBoxCenter input s
  let B := (transportCircuits code inside a.active ω cap).filter (fun tag ↦
    circuitInBin (circuitTrace ω tag) v ∧ circuitHasBadContactBox input code s v count o (circuitTrace ω tag))
  let F (y : Active inside a.active) := B.filter (fun tag ↦ y.val ∈ circuitActiveHeads a.active (circuitTrace ω tag))
  let E (b : Vertex) := chosenContactException input code (center b) (chosenTrialRegion input (center b) (14*L j s))
    (energyRadius n j) v count s 16
  let score (b : Vertex) := chosenTrialRegion input (center b) (L j s)
  let cost (y : Active inside a.active) := H geo ω y
  have hL₀ : 0 ≤ L j s := (by unfold mesh; positivity : 0 ≤ mesh q hq n j).trans hL
  have hcard (y : Active inside a.active) : (F y).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (transportCircuits_at_head_card_le code inside a.active ω cap y.val)
  have hLhs : badContactCircuitCharge input code s v count o =
      ∑ y : Active inside a.active, ((F y).card : ℝ) * cost y := by
    change (∑ tag ∈ B, ∑ y ∈ Finset.univ.filter
      (fun x : Active inside a.active ↦ x.val ∈ circuitActiveHeads a.active (circuitTrace ω tag)), cost y) = _
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hRhs (b) : (if o ∈ E b then 2 * physicalRegionalStar geo input.exterior (score b) a else 0) =
      ∑ y : Active inside a.active, if o ∈ E b ∧ y.val ∈ score b then 2 * cost y else 0 := by
    by_cases h : o ∈ E b
    · simp only [h,if_true,true_and]
      unfold physicalRegionalStar
      rw [Finset.mul_sum,Finset.sum_filter]
    · simp [h]
  change badContactCircuitCharge input code s v count o ≤
    ∑ b ∈ boxes, (if o ∈ E b then 2 * physicalRegionalStar geo input.exterior (score b) a else 0)
  rw [hLhs]
  simp_rw [hRhs]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : (F y).Nonempty
  · obtain ⟨e,he⟩ := hy
    obtain ⟨he,hy⟩ := Finset.mem_filter.mp he
    obtain ⟨he,hb,hbad⟩ := Finset.mem_filter.mp he
    obtain ⟨b,hb',htrace,hevent⟩ := hbad
    obtain ⟨d,hd,hD⟩ := (mem_circuitActiveHeads.mp hy).2
    obtain ⟨b',hB,hnear⟩ := chosenResamplingBoxes_covers input s hL y.val (Finset.mem_inter.mp y.property).1
    change dist (center b').toPoint y.val.toPoint ≤ L j s at hnear
    have hy' : y.val ∈ score b' := Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp y.property).1,hnear⟩
    have hc : dist (center b').toPoint (center b).toPoint ≤ 4 * L j s := by
      have h := dist_triangle (center b').toPoint y.val.toPoint (center b).toPoint
      have hD' := (htrace d hd).1
      rw [hD,dist_comm (center b).toPoint] at hD'
      linarith only [h,hnear,hD']
    have hwin : chosenTrialRegion input (center b) (4*L j s) ⊆
        chosenTrialRegion input (center b') (14*L j s) := by
      intro x hx
      obtain ⟨hi,hx⟩ := Finset.mem_filter.mp hx
      have ht := dist_triangle (center b').toPoint (center b).toPoint x.toPoint
      exact Finset.mem_filter.mpr ⟨hi,by linarith only [hL₀,hc,hx,ht]⟩
    have hmark : chosenCentersInBox q hq n j input.anchor (center b) (8*L j s) ⊆
        chosenCentersInBox q hq n j input.anchor (center b') (16*L j s) := by
      intro i hi
      have hnear' := (Finset.mem_filter.mp hi).2
      have ht := dist_triangle (center b').toPoint (center b).toPoint
        (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [hL₀,hc,hnear',ht]⟩
    have hE : o ∈ E b' := chosenContactException_mono input code (center b) (center b') _ _ _
      v count s 8 16 hcount hwin hmark hevent
    have hycard : ((F y).card : ℝ) ≤ 2 := by exact_mod_cast hcard y
    apply (mul_le_mul_of_nonneg_right hycard (headStar_nonneg geo ω y)).trans
    have h := Finset.single_le_sum (f := fun b ↦ if o ∈ E b ∧ y.val ∈ score b then 2 * cost y else 0)
      (fun b _ ↦ by split
                    · exact mul_nonneg (by norm_num) (headStar_nonneg geo ω y)
                    · exact le_rfl) hB
    have hscore : o ∈ E b' ∧ y.val ∈ score b' := ⟨hE,hy'⟩
    rw [if_pos hscore] at h
    exact h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hy,Finset.card_empty,Nat.cast_zero,zero_mul]
    apply Finset.sum_nonneg
    intro b _
    split
    · exact mul_nonneg (by norm_num) (headStar_nonneg geo ω y)
    · rfl

/-- Under the same actual finite input law, all the bad assigned
circuit charges are dominated by twice the total box trial charge. -/
theorem badContactCircuitCharge_expected_le_trial (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) (hcount : 0 < count)
    (hL : mesh q hq n j ≤ L j s) (hM : 0 < M j) (hS : startTime q hq n j ≤ s) :
    (∫⁻ o, ENNReal.ofReal (badContactCircuitCharge input code s v count o)
      ∂finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap) ≤
      2 * ∑ b ∈ chosenResamplingBoxes input s, contactTrialBoxBudget input code b v count s := by
  classical
  let inside := square input.anchor (energyRadius n j)
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
  let geo := energyGeometry q hq n input.anchor j
  let boxes := chosenResamplingBoxes input s
  let center := contactTrialBoxCenter input s
  let E (b : Vertex) := chosenContactException input code (center b) (chosenTrialRegion input (center b) (14*L j s))
    (energyRadius n j) v count s 16
  let score (b : Vertex) := chosenTrialRegion input (center b) (L j s)
  let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let star (b : Vertex) (o : Outcome input.sites) := physicalRegionalStar geo input.exterior (score b) (sample o)
  let cost (b : Vertex) (o : Outcome input.sites) := (E b).indicator (fun p ↦ ENNReal.ofReal (star b p)) o
  have hstar (b : Vertex) (o : Outcome input.sites) : 0 ≤ star b o := by
    unfold star physicalRegionalStar
    exact Finset.sum_nonneg fun _ _ ↦ headStar_nonneg _ _ _
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hS (proximity_mono q hq n hM) (proximity_nonneg q hq n hM s) (alpha_nonneg q hq n j)
  have hMeas (b : Vertex) : Measurable (cost b) :=
    ((measurable_of_finite (fun a ↦ ENNReal.ofReal (physicalRegionalStar geo input.exterior (score b) a))).comp
      hsample).indicator (measurableSet_chosenContactException _ _ _ _ _ _ _ _ _)
  have hf (b : Vertex) (o : Outcome input.sites) :
      ENNReal.ofReal (if o ∈ E b then 2*star b o else 0) = 2 * cost b o := by
    unfold cost
    by_cases h : o ∈ E b
    · rw [if_pos h,Set.indicator_of_mem h,ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),ENNReal.ofReal_ofNat]
    · simp [h]
  change (∫⁻ o, ENNReal.ofReal (badContactCircuitCharge input code s v count o) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ o, ENNReal.ofReal (∑ b ∈ boxes, if o ∈ E b then 2 * star b o else 0) ∂μ :=
      lintegral_mono (fun o ↦ ENNReal.ofReal_le_ofReal (badContactCircuitCharge_le_boxStars input code s v count o hL hcount))
    _ = ∫⁻ o, ∑ b ∈ boxes, 2 * cost b o ∂μ := by
      apply lintegral_congr
      intro o
      have hn (b) (_ : b ∈ boxes) : 0 ≤ (if o ∈ E b then 2 * star b o else 0) := by
        split
        · exact mul_nonneg (by norm_num) (hstar b o)
        · rfl
      rw [ENNReal.ofReal_sum_of_nonneg hn]
      exact Finset.sum_congr rfl (fun b _ ↦ hf b o)
    _ = _ := by
      have hmul (o : Outcome input.sites) :
          (∑ b ∈ boxes, 2 * cost b o) = 2 * (∑ b ∈ boxes, cost b o) :=
        (Finset.mul_sum (s := boxes) (f := fun b ↦ cost b o) (2 : ℝ≥0∞)).symm
      simp_rw [hmul]
      rw [lintegral_const_mul' _ _ (by norm_num),lintegral_finsetSum boxes (fun b _ ↦ hMeas b)]
      rfl

/-- The actual in-band charge from circuits failing the local contact
test is inverse-cubic relative to the chosen expected energy. -/
theorem chosenBadContactCircuitCharge_eventually_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (hmax : ∀ j v, v ≤ n j → κ q hq v ≤ packing q hq n j)
    (input : ∀ j, EnergyInput q hq n j) (code : Dart ↪ ℕ)
    (hanchor : ∀ j, (input j).anchor = 0)
    (hpad : ∀ j, square 0 (1024 * 2^(n j)) ⊆ (input j).sites)
    (htile : ∀ j (i : Center q hq n j) x, x ∈ ((input j).tile i).sites →
      dist (ArmCollisionSums.tileCenter (input j).anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤
        mesh q hq n j)
    (hcap : ∀ j ω i, (∑ x ∈ ((input j).tile i).sites, ((input j).tile i).siteMass q (input j).mass ω x) ≤ 1)
    {Cwire cwire : ℝ} (hCwire : 0 ≤ Cwire) (hcwire : 0 < cwire)
    (hwire : ∀ᶠ j in atTop, ∀ s, startTime q hq n j ≤ s → s ≤ endTime q hq n j →
      (input j).law s (chosenWireFailure (input j).exterior (L j s / M j)) ≤
        ENNReal.ofReal (Cwire * Real.exp (-cwire * (M j)^2))) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 ≤ C ∧
      ∀ᶠ j in atTop, ∀ s, startTime q hq n j ≤ s → s ≤ endTime q hq n j →
        ∀ v ∈ chosenTransportBand q hq n j s,
          (∫⁻ o, ENNReal.ofReal (badContactCircuitCharge (input j) code s v ⌈ζ * κ q hq v⌉₊ o)
            ∂finiteExposureLaw (input j).sites (input j).exterior (input j).tile q hq (input j).mass (input j).cap) ≤
            ENNReal.ofReal (C * ((M j)^3)⁻¹ * (input j).expectedEnergy s) := by
  obtain ⟨ζ,C,hζ,hC,hbox⟩ := chosenContactTrialBoxBudget_eventually_le h hmax input code hanchor hpad
    htile hcap hCwire hcwire hwire
  refine ⟨ζ,2*C,hζ,by positivity,?_⟩
  filter_upwards [hbox,(moderate_tendsto q hq n (packing_tendsto q hq n h)).eventually_ge_atTop (1 : ℝ),
    time_order_eventually q hq n h] with j hbox hM htime
  intro s hS hT v hv
  have hL := (chosenBlockSide_bounds (htime.1.trans hS) hT hM).1
  have hm : 0 < ⌈ζ * κ q hq v⌉₊ := Nat.ceil_pos.mpr
    (mul_pos hζ (zero_lt_one.trans_le (one_le_κ q hq v)))
  refine (badContactCircuitCharge_expected_le_trial (input j) code s v _ hm hL (zero_lt_one.trans_le hM) hS).trans ?_
  refine (mul_le_mul' (show (2 : ℝ≥0∞) ≤ 2 from le_rfl) (hbox s hS hT v hv)).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

end Lorentz.Transport
