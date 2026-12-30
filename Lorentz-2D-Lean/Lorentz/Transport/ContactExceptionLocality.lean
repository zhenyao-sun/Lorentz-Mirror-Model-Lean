module

public import Lorentz.Transport.ChosenContactExceptions
public import Lorentz.Transport.ContactLocalSeed

@[expose] public section

namespace Lorentz.Transport

open ArmCollisionSums Exposure Geometry MeasureTheory ScaleParameterBudget Function Filter Network.PhysicalEnergy
open scoped Classical ENNReal

private theorem clockStartup_section_measurable {ι : Type*} [Fintype ι]
    (tile : ι → NominationTile) (code : Dart ↪ ℕ) (window : Finset Vertex)
    (N r v : ℕ) (S : ℝ) (ω : Config) :
    MeasurableSet {t | actualChartStartupFailure tile code window N r v S ω t} := by
  let C := preclockCircuits code window ω v
  let T (tag : C) (turn : Fin 4) := badTransportStartupSection
    (fun i ↦ (rotateContactTile^[turn.val]) (tile i)) ((rotateConfig^[turn.val]) ω)
    ((Dart.rotate^[turn.val]) tag.val) v ((circuitChartNear ω tag.val turn).getD 0)
    (fun k ↦ transportSupportCut r ((circuitChartNear ω tag.val turn).getD 0) (transportRouteUnit v k))
    (chartReturnSupply ω tag.val turn r v) S
  have hT : ∀ tag turn, MeasurableSet (T tag turn) := fun _ _ ↦ measurableSet_badTransportStartupSection _ _ _ _ _ _ _ _
  have he : {t | actualChartStartupFailure tile code window N r v S ω t} =
      ⋃ (_ : goodPreclockWindow code window N r v ω) (tag : C) (turn : Fin 4), T tag turn := by
    ext t
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,actualChartStartupFailure]
    constructor
    · rintro ⟨hg,e,he,turn,ht⟩
      exact ⟨hg,⟨e,he⟩,turn,ht⟩
    · rintro ⟨hg,e,turn,ht⟩
      exact ⟨hg,e.val,e.property,turn,ht⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion (hT _)

theorem measurableSet_actualChartStartupFailure {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (code : Dart ↪ ℕ) (window : Finset Vertex) (N r v : ℕ) (S : ℝ) :
    MeasurableSet {o : ExposureOutcome ι sites |
      actualChartStartupFailure tile code window N r v S (fill sites exterior o.1) o.2.2} := by
  let B (p : sites → Pairing) := {t | actualChartStartupFailure tile code window N r v S (fill sites exterior p) t}
  have he : {o : ExposureOutcome ι sites |
      actualChartStartupFailure tile code window N r v S (fill sites exterior o.1) o.2.2} =
      ⋃ p : sites → Pairing, {p} ×ˢ ((Set.univ : Set (ι → Option Vertex)) ×ˢ B p) := by
    ext o
    simp [B]
  rw [he]
  exact MeasurableSet.iUnion fun p ↦ (measurableSet_singleton p).prod
    (MeasurableSet.univ.prod (clockStartup_section_measurable tile code window N r v S (fill sites exterior p)))

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

theorem chartStartupSection_congr_at_tubes {ι : Type*} (tile : ι → NominationTile)
    {ω η : Config} (tag : Dart) (ht : circuitTrace ω tag = circuitTrace η tag)
    (near : Vertex) (r v : ℕ) (S : ℝ) (t u : ι ⊕ ι → ℝ)
    (hread : ∀ k : Fin 256, ∀ x ∈ square near (9 * transportRouteUnit v k), ω x = η x)
    (hclock : ∀ k : Fin 256, ∀ a ∈ lowerReturnStarts
      (transportSupportCut r near (transportRouteUnit v k)) near (transportRouteUnit v k) ω,
      ∀ i, transportFirstContactTile tile ω tag a = some i → t (.inl i) = u (.inl i)) :
    let cut (k : Fin 256) := transportSupportCut r near (transportRouteUnit v k)
    let R (a : Config) (k : Fin 256) := lowerReturnSupply (cut k) near (transportRouteUnit v k) a
    t ∈ badTransportStartupSection tile ω tag v near cut (R ω) S ↔
      u ∈ badTransportStartupSection tile η tag v near cut (R η) S := by
  intro cut R
  unfold badTransportStartupSection
  change (∀ k : Fin 256, (R ω k).returns.card ≤ 2 * ((R ω k).returns.filter fun a ↦
    contactTilePotential S t (transportFirstContactTile tile ω tag a)).card) ↔
    (∀ k : Fin 256, (R η k).returns.card ≤ 2 * ((R η k).returns.filter fun a ↦
      contactTilePotential S u (transportFirstContactTile tile η tag a)).card)
  apply forall_congr'
  intro k
  have hk : 0 < transportRouteUnit v k := by unfold transportRouteUnit; positivity
  have hR : (R ω k).returns = (R η k).returns := lowerReturnStarts_eq_of_tube_agree near hk (hread k)
  rw [← hR]
  have hF : ((R ω k).returns.filter fun a ↦ contactTilePotential S t (transportFirstContactTile tile ω tag a)) =
      ((R ω k).returns.filter fun a ↦ contactTilePotential S u (transportFirstContactTile tile η tag a)) := by
    apply Finset.filter_congr
    intro a ha
    have htrace := lowerReturnTrace_eq_of_tube_agree near hk (hread k) ha
    have howner : transportFirstContactTile tile ω tag a = transportFirstContactTile tile η tag a := by
      unfold transportFirstContactTile
      rw [ht,htrace]
    rw [← howner]
    cases h : transportFirstContactTile tile ω tag a with
    | none => simp [contactTilePotential]
    | some i =>
      have he := hclock k a ha i h
      simp [contactTilePotential,he]
  rw [hF]

/-- The startup failure only reads the listed local physical returns
and the lifetime of each of their actual first-contact owners. -/
theorem actualChartStartupFailure_congr {ι : Type*} (tile : ι → NominationTile)
    (code : Dart ↪ ℕ) (window : Finset Vertex) (N r v : ℕ) (S : ℝ)
    {ω η : Config} {t u : ι ⊕ ι → ℝ} (hwindow : ∀ y ∈ window, ω y = η y)
    (hread : ∀ turn : Fin 4, ∀ near ∈ window.image (rotateVertex^[turn.val]),
      ∀ k : Fin 256, ∀ y ∈ square near (9 * transportRouteUnit v k),
        (rotateConfig^[turn.val]) ω y = (rotateConfig^[turn.val]) η y)
    (hclock : ∀ turn : Fin 4, ∀ near ∈ window.image (rotateVertex^[turn.val]), ∀ k : Fin 256,
      ∀ a ∈ lowerReturnStarts (transportSupportCut r near (transportRouteUnit v k)) near
        (transportRouteUnit v k) ((rotateConfig^[turn.val]) ω), ∀ i,
      (∃ e ∈ a.trace ((rotateConfig^[turn.val]) ω),
        contactTileOwner (fun j ↦ (rotateContactTile^[turn.val]) (tile j)) e.head = some i) →
      t (.inl i) = u (.inl i)) :
    actualChartStartupFailure tile code window N r v S ω t ↔
      actualChartStartupFailure tile code window N r v S η u := by
  let C := preclockCircuits code window ω v
  have hC : preclockCircuits code window η v = C := preclockCircuits_eq_of_inside_agree hwindow code v
  have hTrace (e : Dart) (he : e ∈ C) (turn : Fin 4) :
      circuitTrace ((rotateConfig^[turn.val]) ω) ((Dart.rotate^[turn.val]) e) =
      circuitTrace ((rotateConfig^[turn.val]) η) ((Dart.rotate^[turn.val]) e) := by
    obtain ⟨_,hrep,hwin,_⟩ := Finset.mem_filter.mp he
    obtain ⟨hper,htrace⟩ := circuitTrace_eq_of_inside_agree hwindow hrep.1 hwin
    rw [(circuitTrace_rotate_iterate_of_periodic hrep.1 turn.val).2,
      (circuitTrace_rotate_iterate_of_periodic hper turn.val).2,htrace]
  have hNear (e : Dart) (he : e ∈ C) (turn : Fin 4) :
      (circuitChartNear η e turn).getD 0 = (circuitChartNear ω e turn).getD 0 := by
    unfold circuitChartNear
    dsimp only
    rw [hTrace e he turn]
  have hR (e : Dart) (he : e ∈ C) (turn : Fin 4) (k : Fin 256) :
      (chartReturnSupply ω e turn r v k).returns.Nonempty ↔
      (chartReturnSupply η e turn r v k).returns.Nonempty := by
    let x := (circuitChartNear ω e turn).getD 0
    have hx := circuitChartNear_mem_turnedWindow code window ω v e he turn
    have htube := lowerReturnStarts_eq_of_tube_agree (cut := transportSupportCut r x (transportRouteUnit v k))
      x (by unfold transportRouteUnit; positivity) (hread turn x hx k)
    change (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
      (transportRouteUnit v k) ((rotateConfig^[turn.val]) ω)).Nonempty ↔
      (lowerReturnStarts (transportSupportCut r ((circuitChartNear η e turn).getD 0) (transportRouteUnit v k))
        ((circuitChartNear η e turn).getD 0) (transportRouteUnit v k) ((rotateConfig^[turn.val]) η)).Nonempty
    rw [hNear e he turn]
    exact Iff.of_eq (congrArg Finset.Nonempty htube)
  have hG : goodPreclockWindow code window N r v ω ↔ goodPreclockWindow code window N r v η := by
    unfold goodPreclockWindow
    rw [hC]
    apply and_congr_right
    intro _
    exact forall₂_congr fun e he ↦ forall_congr' fun turn ↦ forall_congr' (hR e he turn)
  unfold actualChartStartupFailure
  rw [← hG,hC]
  apply and_congr_right
  intro _
  apply exists_congr
  intro e
  apply and_congr_right
  intro he
  apply exists_congr
  intro turn
  let zTile (i : ι) := (rotateContactTile^[turn.val]) (tile i)
  let x := (circuitChartNear ω e turn).getD 0
  have hx := circuitChartNear_mem_turnedWindow code window ω v e he turn
  have hh := chartStartupSection_congr_at_tubes zTile ((Dart.rotate^[turn.val]) e)
    (hTrace e he turn) x r v S t u (hread turn x hx)
    (fun k a ha i hi ↦ hclock turn x hx k a ha i (transportFirstContactTile_exists_on_trace _ _ _ _ _ hi))
  let F (a : Config) (y : Vertex) := badTransportStartupSection zTile ((rotateConfig^[turn.val]) a)
    ((Dart.rotate^[turn.val]) e) v y (fun k ↦ transportSupportCut r y (transportRouteUnit v k))
    (fun k ↦ lowerReturnSupply _ y (transportRouteUnit v k) ((rotateConfig^[turn.val]) a)) S
  change t ∈ F ω x ↔ u ∈ F η ((circuitChartNear η e turn).getD 0)
  rw [hNear e he turn]
  exact hh

theorem measurableSet_chosenContactException (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (center : Vertex) (window : Finset Vertex) (r₀ v m : ℕ) (s radius : ℝ) :
    MeasurableSet (chosenContactException input code center window r₀ v m s radius) := by
  unfold chosenContactException
  dsimp only
  refine MeasurableSet.union (MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_) ?_
  · change MeasurableSet (Prod.fst ⁻¹' {p : input.sites → Pairing |
      (moderate q hq n j)^52 ≤
        ((preclockCircuits code window (fill input.sites input.exterior p) v).card : ℝ)})
    exact measurable_fst ((Set.to_countable _).measurableSet)
  · apply MeasurableSet.iUnion
    intro turn
    change MeasurableSet (Prod.fst ⁻¹' {p : input.sites → Pairing |
      ∃ k : Fin 256, ∃ x ∈ window.image (rotateVertex^[turn.val]),
        (lowerReturnStarts (transportSupportCut r₀ x (transportRouteUnit v k)) x (transportRouteUnit v k)
          ((rotateConfig^[turn.val]) (fill input.sites input.exterior p))).card < m})
    exact measurable_fst ((Set.to_countable _).measurableSet)
  · exact measurableSet_actualChartStartupFailure _ _ _ _ _ _ _ _ _
  · let Z := chosenCentersInBox q hq n j input.anchor center (radius * blockSide q hq n j s)
    have he : {o : ExposureOutcome (Center q hq n j) input.sites | ∃ i ∈ Z,
        s < o.2.2 (.inl i) ∧ Real.log (moderate q hq n j) / 40 < o.2.2 (.inr i)} =
        ⋃ i : Z, {o | s < o.2.2 (.inl i.val)} ∩
          {o | Real.log (moderate q hq n j) / 40 < o.2.2 (.inr i.val)} := by
      ext o
      simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff]
      constructor
      · rintro ⟨i,hi,hS,hM⟩
        exact ⟨⟨i,hi⟩,hS,hM⟩
      · rintro ⟨i,hS,hM⟩
        exact ⟨i.val,i.property,hS,hM⟩
    change MeasurableSet {o : ExposureOutcome (Center q hq n j) input.sites | ∃ i ∈ Z,
      s < o.2.2 (.inl i) ∧ Real.log (moderate q hq n j) / 40 < o.2.2 (.inr i)}
    rw [he]
    exact MeasurableSet.iUnion fun i ↦
      (measurableSet_lt measurable_const ((measurable_pi_apply (Sum.inl i.val :
        Center q hq n j ⊕ Center q hq n j)).comp
        (measurable_snd.comp measurable_snd))).inter
        (measurableSet_lt measurable_const ((measurable_pi_apply (Sum.inr i.val :
          Center q hq n j ⊕ Center q hq n j)).comp
          (measurable_snd.comp measurable_snd)))

/-- The chosen exception is determined inside the resampling block.
The one-block margin beyond the circuit window pays for the rounded
tubes, and the second margin pays for their actual clock owners. -/
theorem chosenContactException_local (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (center : Vertex) (window : Finset Vertex) (r₀ v m : ℕ) (s radius W : ℝ)
    (hv : v ∈ chosenTransportBand q hq n j s) (hv₀ : 530 ≤ v)
    (hM : 1 ≤ moderate q hq n j) (hs : 0 ≤ s)
    (hr : radius ≤ W) (hW : 2 ≤ W)
    (hwindow : ∀ w ∈ window, dist center.toPoint w.toPoint ≤ (W-2) * blockSide q hq n j s)
    (htile : ∀ (i : Center q hq n j) p, p ∈ (input.tile i).sites →
      dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint p.toPoint ≤ mesh q hq n j)
    (o o' : ExposureOutcome (Center q hq n j) input.sites)
    (hphys : ∀ x, dist center.toPoint x.toPoint ≤ W * blockSide q hq n j s →
      fill input.sites input.exterior o.1 x = fill input.sites input.exterior o'.1 x)
    (hclock : ∀ i, dist center.toPoint
        (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint ≤ W * blockSide q hq n j s →
      o.2.2 (.inl i) = o'.2.2 (.inl i) ∧ o.2.2 (.inr i) = o'.2.2 (.inr i)) :
    o ∈ chosenContactException input code center window r₀ v m s radius ↔
      o' ∈ chosenContactException input code center window r₀ v m s radius := by
  let L := blockSide q hq n j s
  let d := mesh q hq n j
  let ω := fill input.sites input.exterior o.1
  let η := fill input.sites input.exterior o'.1
  let P (i : Center q hq n j) := tileCenter input.anchor (selectedMeshIndex q hq n j) i.val
  have hL : 0 ≤ L := by unfold L blockSide lambda scale mesh; positivity
  have hDL : (2 : ℝ)^v ≤ L := by
    have h := (Finset.mem_filter.mp hv).2.2
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] at h
    exact h
  have hd : d ≤ L := by
    have hLambda : d ≤ lambda q hq n j s := by
      unfold lambda scale
      exact le_mul_of_one_le_right (by unfold d mesh; positivity)
        (Real.one_le_exp (by linarith only [hs]))
    have hl : 0 ≤ lambda q hq n j s := by unfold lambda scale mesh; positivity
    exact hLambda.trans (le_mul_of_one_le_left hl (one_le_pow₀ hM))
  have hw (x : Vertex) (hx : x ∈ window) : ω x = η x := hphys x
    ((hwindow x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hL))
  have hTube (turn : Fin 4) (near : Vertex) (hn : near ∈ window.image (rotateVertex^[turn.val]))
      (k : Fin 256) (y : Vertex) (hy : y ∈ square near (9 * transportRouteUnit v k)) :
      dist center.toPoint ((rotateVertex.symm^[turn.val]) y).toPoint ≤ (W-1) * L := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨b,rfl⟩ := ((Equiv.surjective rotateVertex).iterate turn.val) y
    have hV : Function.LeftInverse (rotateVertex.symm^[turn.val]) (rotateVertex^[turn.val]) :=
      Function.LeftInverse.iterate (Equiv.symm_apply_apply rotateVertex) _
    rw [hV]
    have hr' := dist_toPoint_le_of_mem_square hy
    rw [rotateVertex_dist_iterate,Nat.cast_mul,Nat.cast_ofNat] at hr'
    have hu := transportCircuit_unit_le_span v hv₀ k
    have htriangle := dist_triangle center.toPoint a.toPoint b.toPoint
    linarith only [hL,hDL,hu,hr',htriangle,hwindow a ha]
  have hread (turn : Fin 4) (near : Vertex) (hn : near ∈ window.image (rotateVertex^[turn.val]))
      (k : Fin 256) (y : Vertex) (hy : y ∈ square near (9 * transportRouteUnit v k)) :
      (rotateConfig^[turn.val]) ω y = (rotateConfig^[turn.val]) η y :=
    rotatedConfig_eq_at_of_inverse_agree _ _ (hphys _ ((hTube turn near hn k y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) hL)))
  have hC := preclockCircuits_eq_of_inside_agree hw code v
  have hCat (turn : Fin 4) := badLocalTransportReturns_congr
    (window.image (rotateVertex^[turn.val])) r₀ v m (fun k x hx y hy ↦ hread turn x hx k y hy)
  have hStart := actualChartStartupFailure_congr input.tile code window ⌈(moderate q hq n j)^52⌉₊
    r₀ v (startTime q hq n j) (t := o.2.2) (u := o'.2.2) hw hread (fun turn near hn k a ha i howner ↦ by
      obtain ⟨e,he,hei⟩ := howner
      have hsite : e.head ∈ ((rotateContactTile^[turn.val]) (input.tile i)).sites :=
        (contactTileOwner_eq_some (iteratedRotateContactTile_disjoint turn.val _
          (chosenRemovalLayout input htile).pairwise_disjoint) e.head i).mp hei
      have hBox := lowerReturnTrace_head_mem_tubeBox near (by unfold transportRouteUnit; positivity) ha he
      let y := (rotateVertex.symm^[turn.val]) e.head
      have hV : Function.RightInverse (rotateVertex.symm^[turn.val]) (rotateVertex^[turn.val]) :=
        Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
      have hy : y ∈ (input.tile i).sites := by
        apply (mem_iteratedRotateContactTile_sites turn.val _ y).mp
        rw [show (rotateVertex^[turn.val]) y = e.head from hV e.head]
        exact hsite
      have hi := htile i y hy
      have ht := dist_triangle center.toPoint y.toPoint (P i).toPoint
      rw [dist_comm y.toPoint] at ht
      exact (hclock i (by linarith only [ht,hi,hd,hTube turn near hn k e.head hBox])).1)
  have hMark (i : Center q hq n j) (hi : i ∈ chosenCentersInBox q hq n j input.anchor center (radius * L)) :
      o.2.2 (.inl i) = o'.2.2 (.inl i) ∧ o.2.2 (.inr i) = o'.2.2 (.inr i) :=
    hclock i ((Finset.mem_filter.mp hi).2.trans (mul_le_mul_of_nonneg_right hr hL))
  unfold chosenContactException
  simp only [Set.mem_union,Set.mem_iUnion,Set.mem_setOf_eq]
  exact or_congr (or_congr (or_congr (by rw [hC]) (exists_congr hCat)) hStart)
    (exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [(hMark i hi).1,(hMark i hi).2])

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local trial compares the actual exceptional circuit stars to
the ordinary regional budget. The seed event is the complete physical
pre-clock, catalog, startup and mark exception. -/
theorem chosenContactException_trial_le (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (center : Vertex) (window : Finset Vertex)
    (patch r₀ v count : ℕ) (s radius W : ℝ)
    (hv : v ∈ chosenTransportBand q hq n j s) (hv₀ : 530 ≤ v)
    (hM : 2 ≤ moderate q hq n j) (hs : 0 ≤ s) (hstart : startTime q hq n j ≤ s)
    (hr : radius ≤ W) (hW : 2 ≤ W)
    (hwindow : ∀ w ∈ window, dist center.toPoint w.toPoint ≤ (W-2) * blockSide q hq n j s)
    (hbudget : 4 * (2 * (W + 2) + 5)^2 ≤ (moderate q hq n j)^2)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j)
    (hcap : ∀ ω i, (∑ x ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω x) ≤ 1)
    (hmesh : (energyGeometry q hq n input.anchor j).mesh ≤ (energyGeometry q hq n input.anchor j).side)
    (hreach : (W+1) * blockSide q hq n j s + blockSide q hq n j s / moderate q hq n j ≤
      mesh q hq n j * (patch : ℝ))
    (η ξ : ℝ≥0∞)
    (hwire : input.law s (chosenWireFailure input.exterior (blockSide q hq n j s / moderate q hq n j)) ≤ η)
    (hξ : finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
      (chosenContactException input code center window r₀ v count s radius) ≤ ξ) :
    let M := moderate q hq n j
    let L := blockSide q hq n j s
    let region := chosenTrialRegion input center ((W+1) * L + L / M)
    let score := chosenTrialRegion input center L
    let inside := square input.anchor (energyRadius n j)
    let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
      (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
    let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
    let geo := energyGeometry q hq n input.anchor j
    let coarse := Network.PhysicalGrid.cellOf geo.origin geo.mesh center
    let T := 3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (patch + 2) : ℕ) : ℝ) + 1) + 24))
    let K := max 1 (12 * (⌈M^14⌉₊ : ℝ) * T)
    (∫⁻ o, (chosenContactException input code center window r₀ v count s radius).indicator
      (fun p ↦ ENNReal.ofReal (physicalRegionalStar geo input.exterior score (sample p))) o ∂μ) ≤
      (ENNReal.ofReal (4 + 20 * K) * ξ) *
        (∫⁻ o, ENNReal.ofReal (physicalRegionalTrialBudget geo input.exterior region coarse (patch + 2)
          (sample o)) ∂μ) +
      ENNReal.ofReal (128 * (Fintype.card (Center q hq n j) : ℝ)) *
        (2 * (ENNReal.ofReal (Real.exp (-(M^2))) + η)) := by
  intro M L region score inside sample μ geo coarse T K
  let event := chosenContactException input code center window r₀ v count s radius
  have he : MeasurableSet event := measurableSet_chosenContactException _ _ _ _ _ _ _ _ _
  have hloc : ∀ o o' : ExposureOutcome (Center q hq n j) input.sites,
      (∀ x, dist center.toPoint x.toPoint ≤ W * L →
        fill input.sites input.exterior o.1 x = fill input.sites input.exterior o'.1 x) →
      (∀ i, dist center.toPoint (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint ≤ W * L →
        o.2.2 (.inl i) = o'.2.2 (.inl i) ∧ o.2.2 (.inr i) = o'.2.2 (.inr i)) →
      (o ∈ event ↔ o' ∈ event) :=
    chosenContactException_local input code center window r₀ v count s radius W hv hv₀
      (by linarith only [hM]) hs hr hW hwindow htile
  obtain ⟨bad,hbad,hmap,hdecode⟩ := chosenPhysicalClockEvent_localSeed input center (W*L) hcap event he hloc
  have hprob := hmap.trans_le hξ
  exact chosenTrial_local_le input center patch (by linarith only [hW] : 0 ≤ W) hs hstart hM hbudget
    htile hcap hmesh hreach η hwire bad hbad ξ hprob event he hdecode

end Lorentz.Transport
