module

public import Lorentz.Transport.ChosenStartupChart
public import Lorentz.Transport.ChosenMarkTail

@[expose] public section

namespace Lorentz.Transport

open ArmCollisionSums Exposure Geometry MeasureTheory ScaleParameterBudget Function Filter
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ}

local notation "M" => moderate q hq n
local notation "L" => blockSide q hq n

/-- The physical input exceptions for the local two-output comparison.
The window is clipped to the energy square before the circuits are read. -/
noncomputable def chosenContactException {j : ℕ} (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (center : Vertex) (window : Finset Vertex) (r₀ v m : ℕ) (s radius : ℝ) :
    Set (ExposureOutcome (Center q hq n j) input.sites) :=
  let ω (o : ExposureOutcome (Center q hq n j) input.sites) := fill input.sites input.exterior o.1
  let countBad := {o | (M j)^52 ≤ ((preclockCircuits code window (ω o) v).card : ℝ)}
  let returnBad := ⋃ turn : Fin 4, {o | ∃ k : Fin 256, ∃ x ∈ window.image (rotateVertex^[turn.val]),
    (lowerReturnStarts (transportSupportCut r₀ x (transportRouteUnit v k)) x (transportRouteUnit v k)
      ((rotateConfig^[turn.val]) (ω o))).card < m}
  let startupBad := {o | actualChartStartupFailure input.tile code window ⌈(M j)^52⌉₊ r₀ v
    (startTime q hq n j) (ω o) o.2.2}
  let markBad := {o | ∃ i ∈ chosenCentersInBox q hq n j input.anchor center (radius * L j s),
    s < o.2.2 (.inl i) ∧ Real.log (M j) / 40 < o.2.2 (.inr i)}
  countBad ∪ returnBad ∪ startupBad ∪ markBad

set_option maxHeartbeats 650000 in
/-- The full local exception has probability of order inverse-34 in
the exact chosen input law. The catalogue includes every rotated
vertex of the clipped window, so its probability bound is independent
of which extreme and mark are subsequently selected. -/
theorem chosenContactException_eventually_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (hmax : ∀ j v, v ≤ n j → κ q hq v ≤ packing q hq n j)
    {A radius : ℝ} (hA : 0 ≤ A) (hradius : 0 ≤ radius) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 ≤ C ∧
      ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (center : Vertex)
        (window : Finset Vertex) (r v : ℕ) (s : ℝ), v ∈ chosenTransportBand q hq n j s →
        input.anchor = 0 → square 0 (1024 * 2^(n j)) ⊆ input.sites →
        window ⊆ square 0 (energyRadius n j) → window ⊆ square center r → (r : ℝ) ≤ A * L j s + 1 →
        0 ≤ s → 0 ≤ startTime q hq n j →
        (∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
          dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j) →
        (∀ ω i, (∑ x ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω x) ≤ 1) →
        finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
          (chosenContactException input code center window (energyRadius n j) v ⌈ζ * κ q hq v⌉₊ s radius) ≤
          ENNReal.ofReal (C * ((M j)^34)⁻¹) := by
  classical
  obtain ⟨ζ,B,hζ,hB,hreturn⟩ := chosenRotatedLocalTransportCatalog_tail_eventually h hA
  let C₀ : ℝ := (19 * (A+2))^2 * 2892
  let C₁ : ℝ := (2 * radius + 5)^2
  refine ⟨ζ,C₀+4*B+1+C₁,hζ,by positivity,?_⟩
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [chosenPreclockCircuits_count_tail_of_window h hmax hA,hreturn,
    chosenActualChartStartupFailure_eventually q hq n h,chosenTransportRouteUnits_eventually q hq n h 0,
    hM.eventually_ge_atTop 1] with j hCount hReturn hStart hUnit hm
  intro input code center window r v s hv hanchor hpad hwindow hlocal hr hs hS htile hcap
  let r₀ := energyRadius n j
  let m := ⌈ζ * κ q hq v⌉₊
  let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let ω (o : ExposureOutcome (Center q hq n j) input.sites) := fill input.sites input.exterior o.1
  have hu := (hUnit s v (Finset.mem_filter.mp hv).2.1).1
  have hv' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
  have hr₀ : (r₀ : ℝ) ≤ (2 : ℝ)^(n j) := by
    unfold r₀ energyRadius
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hwindow' : window ⊆ input.sites := by
    apply (Finset.Subset.trans hwindow ?_).trans hpad
    apply square_mono
    have hNat : r₀ ≤ 2^(n j) := by
      unfold r₀ energyRadius
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact hNat.trans (by omega)
  have hread (turn : Fin 4) (k : Fin 256) (x : Vertex) (hx : x ∈ window.image (rotateVertex^[turn.val]))
      (y : Vertex) (hy : y ∈ square x (9 * transportRouteUnit v k)) :
      (rotateVertex.symm^[turn.val]) y ∈ input.sites := by
    apply hpad
    obtain ⟨x,hxWindow,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,rfl⟩ := ((Equiv.surjective rotateVertex).iterate turn.val) y
    have hl : Function.LeftInverse (rotateVertex.symm^[turn.val]) (rotateVertex^[turn.val]) :=
      Function.LeftInverse.iterate (Equiv.symm_apply_apply rotateVertex) _
    rw [hl]
    apply vertex_mem_square_of_dist
    have hy' := dist_toPoint_le_of_mem_square hy
    rw [rotateVertex_dist_iterate,Nat.cast_mul,Nat.cast_ofNat] at hy'
    have hx' := dist_toPoint_le_of_mem_square (hwindow hxWindow)
    have hd := transportCircuit_unit_le_span v hu k
    have h4 : (2 : ℝ)^v ≤ 4 * (2 : ℝ)^(n j) := by
      refine (pow_le_pow_right₀ (by norm_num) hv').trans_eq ?_
      rw [pow_add]
      ring
    have htriangle := dist_triangle (0 : Vertex).toPoint x.toPoint y.toPoint
    push_cast
    linarith only [hy',hx',hd,h4,hr₀,htriangle,show (0 : ℝ) ≤ 2^(n j) by positivity]
  let E (turn : Fin 4) : Set (ExposureOutcome (Center q hq n j) input.sites) :=
    {o | ∃ k : Fin 256, ∃ x ∈ window.image (rotateVertex^[turn.val]),
      (lowerReturnStarts (transportSupportCut r₀ x (transportRouteUnit v k)) x (transportRouteUnit v k)
        ((rotateConfig^[turn.val]) (ω o))).card < m}
  have hE (turn : Fin 4) : μ (E turn) ≤ ENNReal.ofReal (B * ((M j)^34)⁻¹) := by
    have hc : window.image (rotateVertex^[turn.val]) ⊆ square ((rotateVertex^[turn.val]) center) r := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      apply vertex_mem_square_of_dist
      rw [rotateVertex_dist_iterate]
      exact dist_toPoint_le_of_mem_square (hlocal hy)
    have hcenter : window.image (rotateVertex^[turn.val]) ⊆ square 0 r₀ := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact (iterated_rotateVertex_mem_centered_square y r₀ turn.val).mpr (hwindow hy)
    obtain ⟨m',hm',hE'⟩ := hReturn input _ _ r r₀ v turn.val s hv hc hcenter hr (hread turn)
    have hmm : m ≤ m' := Nat.ceil_le.mpr hm'
    refine (measure_mono (fun o ho ↦ ?_)).trans hE'
    obtain ⟨k,x,hx,hl⟩ := ho
    exact ⟨k,x,hx,hl.trans_le hmm⟩
  have hUnion : μ (⋃ turn : Fin 4, E turn) ≤ 4 * ENNReal.ofReal (B * ((M j)^34)⁻¹) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hE).trans_eq ?_)
    simp [tsum_fintype,nsmul_eq_mul]
  have hStart' := hStart input code window r₀ v s hv hS htile
  have hCount' := hCount input code center r v s window hlocal hv hr hwindow'
  have hMarks := chosenCentersInBox_potential_mark_le input center hradius hs hm hcap
  have hPow : ((M j)^60)⁻¹ ≤ ((M j)^34)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hm (by decide))
  have hBase : 0 < M j := zero_lt_one.trans_le hm
  have hMarkPow : (M j)^(-88 : ℝ) ≤ ((M j)^34)⁻¹ := by
    rw [← Real.rpow_natCast (M j) 34,← Real.rpow_neg hBase.le]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  change μ (chosenContactException input code center window r₀ v m s radius) ≤ _
  unfold chosenContactException
  refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hCount' hUnion)) hStart')) hMarks) |>.trans ?_
  refine (add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hPow))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMarkPow (by positivity)))).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold C₀ C₁
  ring

/-- On a good input the chosen chart keeps a linear supply of real
contacts. Clock testing is performed at that chart's canonical
supporting vertex, and the earlier union has already bounded all
possible choices of its normal. -/
theorem chosenContactRetained_of_good {j : ℕ} (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (center : Vertex) (window : Finset Vertex) (r₀ v m : ℕ) (s radius : ℝ)
    (o : ExposureOutcome (Center q hq n j) input.sites)
    (hgood : o ∉ chosenContactException input code center window r₀ v m s radius)
    (hm : 0 < m) (tag : Dart)
    (htag : tag ∈ preclockCircuits code window (fill input.sites input.exterior o.1) v)
    (mark : Vertex) (C : RetainedContactChart (fill input.sites input.exterior o.1) tag mark r₀ v)
    (htile : Pairwise fun i k ↦ Disjoint (input.tile i).sites (input.tile k).sites)
    (active : Finset Vertex)
    (hcap : ((circuitActiveHeads active (circuitTrace C.field C.start)).length : ℝ) ≤ (m : ℝ)/4) :
    ∃ k : Fin 256, (m : ℝ)/4 ≤
      ((C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
        (startTime q hq n j) o.2.2 active).card : ℝ) := by
  let ω := fill input.sites input.exterior o.1
  let tags := preclockCircuits code window ω v
  let S := startTime q hq n j
  have hcount : tags.card ≤ ⌈(M j)^52⌉₊ := by
    have hN : ¬ (M j)^52 ≤ (tags.card : ℝ) := fun h ↦
      hgood (Or.inl (Or.inl (Or.inl h)))
    exact Nat.cast_le.mp ((lt_of_not_ge hN).le.trans (Nat.le_ceil _))
  have hreturn (e : Dart) (he : e ∈ tags) (turn : Fin 4) (k : Fin 256) :
      m ≤ (chartReturnSupply ω e turn r₀ v k).returns.card := by
    apply le_of_not_gt
    intro h
    apply hgood
    apply Or.inl
    apply Or.inl
    refine Or.inr (Set.mem_iUnion.mpr ⟨turn, k, (circuitChartNear ω e turn).getD 0, ?_, h⟩)
    exact circuitChartNear_mem_turnedWindow code window ω v e he turn
  have hG : goodPreclockWindow code window ⌈(M j)^52⌉₊ r₀ v ω := ⟨hcount,fun e he turn k ↦
    Finset.card_pos.mp (hm.trans_le (hreturn e he turn k))⟩
  let zTile (i : Center q hq n j) := (rotateContactTile^[C.turn.val]) (input.tile i)
  have hclock : o.2.2 ∉ badTransportStartupSection zTile C.field C.start v C.near C.cut C.returns S := by
    intro hz
    apply hgood
    apply Or.inl
    apply Or.inr
    refine ⟨hG,tag,htag,C.turn,?_⟩
    have hn : (circuitChartNear (fill input.sites input.exterior o.1) tag C.turn).getD 0 = C.near := by
      rw [C.near_canonical]
      rfl
    unfold chartReturnSupply
    rw [hn]
    exact hz
  have hcounts (k : Fin 256) : (m : ℝ) ≤ ((C.returns k).returns.card : ℝ) := by
    have hn : (circuitChartNear ω tag C.turn).getD 0 = C.near := by rw [C.near_canonical]; rfl
    have hh := hreturn tag htag C.turn k
    unfold chartReturnSupply at hh
    have hc : m ≤ (C.returns k).returns.card := by
      change m ≤ (lowerReturnSupply (transportSupportCut r₀ ((circuitChartNear ω tag C.turn).getD 0)
        (transportRouteUnit v k)) ((circuitChartNear ω tag C.turn).getD 0)
          (transportRouteUnit v k) C.field).returns.card at hh
      rw [hn] at hh
      exact hh
    exact_mod_cast hc
  exact C.retainedReturns_card_of_good zTile (iteratedRotateContactTile_disjoint C.turn.val _ htile)
    S o.2.2 active hcounts hclock hcap

/-- Enlarging both the circuit window and the mark window preserves
the exception. If the enlargement violates a pre-clock condition,
that enlarged condition itself supplies the exception. -/
theorem chosenContactException_mono {j : ℕ} (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (c c' : Vertex) (window window' : Finset Vertex) (r₀ v m : ℕ)
    (s radius radius' : ℝ) (hm : 0 < m) (hw : window ⊆ window')
    (hmark : chosenCentersInBox q hq n j input.anchor c (radius * L j s) ⊆
      chosenCentersInBox q hq n j input.anchor c' (radius' * L j s)) :
    chosenContactException input code c window r₀ v m s radius ⊆
      chosenContactException input code c' window' r₀ v m s radius' := by
  intro o ho
  let ω := fill input.sites input.exterior o.1
  let K := (M j)^52
  have hCW := preclockCircuits_mono_window code hw ω v
  have hR (turn : Fin 4) : window.image (rotateVertex^[turn.val]) ⊆ window'.image (rotateVertex^[turn.val]) :=
    Finset.image_subset_image hw
  by_contra hgood
  have hcount : ¬ K ≤ ((preclockCircuits code window' ω v).card : ℝ) := fun h ↦
    hgood (Or.inl (Or.inl (Or.inl h)))
  have hret (turn : Fin 4) (k : Fin 256) (x : Vertex) (hx : x ∈ window'.image (rotateVertex^[turn.val])) :
      m ≤ (lowerReturnStarts (transportSupportCut r₀ x (transportRouteUnit v k)) x (transportRouteUnit v k)
        ((rotateConfig^[turn.val]) ω)).card := by
    apply le_of_not_gt
    intro ht
    exact hgood (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨turn,k,x,hx,ht⟩))))
  rcases ho with ((hc | hr) | hs) | hz
  · exact hcount (hc.trans (by exact_mod_cast Finset.card_le_card hCW))
  · obtain ⟨turn,k,x,hx,h⟩ := Set.mem_iUnion.mp hr
    exact (not_lt_of_ge (hret turn k x (hR turn hx))) h
  · obtain ⟨_,e,he,turn,h⟩ := hs
    have hG : goodPreclockWindow code window' ⌈K⌉₊ r₀ v ω := by
      refine ⟨Nat.cast_le.mp ((lt_of_not_ge hcount).le.trans (Nat.le_ceil _)),?_⟩
      intro e' he' turn' k
      refine Finset.card_pos.mp (hm.trans_le (hret turn' k _ ?_))
      exact circuitChartNear_mem_turnedWindow code window' ω v e' he' turn'
    exact hgood (Or.inl (Or.inr ⟨hG,e,hCW he,turn,h⟩))
  · obtain ⟨i,hi,hL,hM⟩ := hz
    exact hgood (Or.inr ⟨i,hmark hi,hL,hM⟩)

end Lorentz.Transport
