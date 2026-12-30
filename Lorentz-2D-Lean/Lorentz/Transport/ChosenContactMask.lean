module

public import Lorentz.Transport.ContactClearing
public import Lorentz.Transport.ChosenRemovalLayout

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery ArmCollisionSums ScaleParameterBudget MeasureTheory Filter Set Function
open scoped Classical Topology

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "M" => moderate q hq n
local notation "g" => proximity q hq n
local notation "d" => mesh q hq n
local notation "α" => alpha q hq n
local notation "S" => startTime q hq n

/-- The exact chosen activity test on the physical exposure coordinates
before or after a retained switch. -/
noncomputable def chosenContactClockTest (input : EnergyInput q hq n j) (s : ℝ)
    (o : ExposureOutcome (Center q hq n j) input.sites) : ClockTest (Center q hq n j) :=
  ⟨centerDistance q hq n input.anchor j,g j,S j,s,α j,o.2.1,
    fill input.sites input.exterior o.1,square input.anchor (energyRadius n j)⟩

noncomputable def chosenContactCenter (input : EnergyInput q hq n j) (i : Center q hq n j) : Point :=
  (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint

private theorem chosenContactClock_distance (input : EnergyInput q hq n j) (s : ℝ)
    (o : ExposureOutcome (Center q hq n j) input.sites) :
    (chosenContactClockTest input s o).distance = fun i k ↦
      dist (chosenContactCenter input i) (chosenContactCenter input k) :=
  chosenCenterDistance_eq_dist input.anchor

private theorem chosenContact_mark_lower {s z : ℝ} (hM : 0 < M j)
    (hz : z ≤ Real.log (M j) / 40) :
      g j s * (M j)^(-(1/40 : ℝ)) ≤ g j s * Real.exp (-z) := by
  have hh : (M j)^(-(1/40 : ℝ)) ≤ Real.exp (-z) := by
    rw [Real.rpow_def_of_pos hM]
    exact Real.exp_le_exp.mpr (by linarith only [hz])
  exact mul_le_mul_of_nonneg_left hh (proximity_nonneg q hq n hM s)

private theorem chosenContact_mark_upper {s z : ℝ} (hM : 0 < M j) (hz : 0 ≤ z) :
    (α j) * (g j s * Real.exp (-z)) ≤ (α j) * g j s := by
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (proximity_nonneg q hq n hM s) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)))
    (alpha_nonneg q hq n j)

/-- In the chosen small-circuit case only a peer capable of reading
the physical switch needs a good mark. The actual local halo is
`alpha * proximity + mesh`. -/
theorem chosenSmallInsertion_activity_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (s : ℝ) (o : ExposureOutcome (Center q hq n j) input.sites),
      let D := chosenContactClockTest input s o
      let lifetime := fun k ↦ o.2.2 (.inl k)
      let mark := fun k ↦ o.2.2 (.inr k)
      ∀ (i : Center q hq n j) (x w : Vertex) (p : Pairing) (diam : ℝ),
        S j ≤ s → 0 < diam → 2*diam ≤ g j s * (M j)^(-(1/40 : ℝ)) / 10 →
        D.nomination i = some x → D.active lifetime mark i →
        ReturnWithin D.field x D.inside (diameterAtMost (2*diam)) →
        (∀ k y, D.nomination k = some y → dist (chosenContactCenter input k) y.toPoint ≤ d j) →
        (∀ k, 0 ≤ mark k) →
        (∀ k, s < lifetime k → dist (chosenContactCenter input k) w.toPoint ≤ α j * g j s + d j →
          mark k ≤ Real.log (M j)/40) →
        diam/4 ≤ dist x.toPoint w.toPoint → dist x.toPoint w.toPoint ≤ 2*diam →
        ∀ k, ({D with field := switch D.field w p} : ClockTest (Center q hq n j)).active lifetime
          (Function.update mark i (mark i + Real.log 32)) k ↔ D.active lifetime mark k := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hAlpha := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/20)).comp hM
  filter_upwards [hM.eventually_ge_atTop 1,hAlpha.eventually_ge_atTop 4,
    chosenContact_smallBudget_eventually q hq n h] with j hm hA hB
  intro input s o D lifetime mark i x w p diam hs hd hsmall hnom hactive hreturn hnear hn hgood hfar hreach k
  have hm₀ := zero_lt_one.trans_le hm
  have hα₁ : α j ≤ 1/4 := by
    unfold alpha
    rw [Real.rpow_neg hm₀.le,inv_eq_one_div,div_le_div_iff_of_pos_left one_pos
      (Real.rpow_pos_of_pos hm₀ _) (by norm_num)]
    exact hA
  apply smallInsertion_activeMask_iff_of_local_peers D lifetime mark (chosenContactCenter input)
    (chosenContactClock_distance input s o) i x w p hs
    (fun t _ ↦ proximity_nonneg q hq n hm₀ t) (alpha_nonneg q hq n j)
    hα₁ hd hnom hactive hreturn hnear hfar hreach (hB s diam hsmall) ?_ k
  intro l _ helig y hnomY hread
  have hhalo : dist (chosenContactCenter input l) w.toPoint ≤ α j * g j s + d j := by
    have ht := dist_triangle (chosenContactCenter input l) y.toPoint w.toPoint
    have hr := hread.trans (chosenContact_mark_upper (q := q) (hq := hq) hm₀ (hn l))
    change dist y.toPoint w.toPoint ≤ α j * g j s at hr
    linarith only [ht,hr,hnear l y hnomY]
  exact chosenContact_mark_lower hm₀ (hgood l helig.1 hhalo)

/-- The large-contact clearing radius has the required pairwise
separation for every potential center with a good local mark. -/
theorem chosenLargeContact_clearingBudget_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ s, 2 * (α j * g j s + d j) ≤ g j s * (M j)^(-(1/40 : ℝ)) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hRoot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/40)).comp hM
  filter_upwards [hM.eventually_ge_atTop 1,hRoot.eventually_ge_atTop 4,
    chosenContact_peerSeparation_eventually q hq n h 4] with j hM' hRoot' hsep
  intro s
  have hm := zero_lt_one.trans_le hM'
  have hw : (M j)^(-(1/40 : ℝ)) ≤ 1/4 := by
    rw [Real.rpow_neg hm.le,inv_eq_one_div,div_le_div_iff_of_pos_left one_pos
      (Real.rpow_pos_of_pos hm _) (by norm_num)]
    exact hRoot'
  have hα : α j = (M j)^(-(1/40 : ℝ)) * (M j)^(-(1/40 : ℝ)) := by
    unfold alpha
    rw [← Real.rpow_add hm]
    norm_num
  have hpos := mul_nonneg (proximity_nonneg q hq n hm s) (Real.rpow_nonneg hm.le (-(1/40 : ℝ)))
  have hb := mul_le_mul_of_nonneg_right hw hpos
  rw [hα]
  nlinarith only [hb,hsep s]


theorem terminalTrace_head_of_inside_tail {cut : Finset Vertex} (stub : CutStub cut)
    (ω : Config) {e : Dart} (he : e ∈ stub.trace ω) (h : e.tail ∈ cut) :
    ∃ a ∈ stub.trace ω, a.head = e.tail := by
  obtain ⟨i,hi,heq⟩ := List.getElem_of_mem he
  cases i with
  | zero =>
    rw [stub.trace_getElem _ _ _,iterate_zero_apply] at heq
    exact (stub.tail_outside (heq.symm ▸ h)).elim
  | succ i =>
    let b := (stub.trace ω)[i]'(by omega)
    have hstep := List.isChain_iff_getElem.mp (stub.trace_follows ω) i hi
    rw [heq] at hstep
    exact ⟨b,List.getElem_mem _,(successor_tail ω b).symm.trans (congrArg Dart.tail hstep)⟩

set_option maxHeartbeats 500000 in
/-- The actual four stopped rays of a registered large contact preserve
the active mask, after clearing the unique possible nearby rejected
nomination. The two exits of the returning passage are its fixed
supporting-row endpoints. -/
theorem largeRegisteredInsertion_active_of_local_peers {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (lifetime mark : ι → ℝ) (center : ι → Point)
    (hDist : D.distance = fun i k ↦ dist (center i) (center k))
    {cut : Finset Vertex} {near : Vertex} {u : ℕ} (hu : 0 < u)
    (R : LowerGridReturns cut D.field near u) (ret : R.returns)
    (tag a b : Dart) (pre post middle : List Dart) (p : Pairing) (depth : CutLine)
    (hs : D.start ≤ D.time) {tileRadius radius : ℝ}
    (hnear : ∀ i x, D.nomination i = some x → dist (center i) x.toPoint ≤ tileRadius)
    (hradius : ∀ i, Eligible lifetime D.distance D.threshold mark D.start D.time i →
      D.alpha * (D.threshold D.time * Real.exp (-mark i)) + tileRadius ≤ radius)
    (hseparate : ∀ i, Eligible lifetime D.distance D.threshold mark D.start D.time i →
      dist (center i) a.head.toPoint ≤ radius → 2*radius ≤ D.threshold D.time * Real.exp (-mark i))
    (hwidth : ∀ i, D.active lifetime mark i →
      2*(D.alpha * (D.threshold D.time * Real.exp (-mark i))) < (u : ℝ))
    (hp : p ≠ D.field a.head) (hper : Periodic D.field tag)
    (hcut : ∀ e ∈ circuitTrace D.field tag, e.head ∈ cut)
    (hsub : ∀ e ∈ (successor D.field b :: middle) ++ [b], e ∈ circuitTrace D.field tag)
    (havoid : ∀ i x, D.active lifetime mark i → D.nomination i = some x →
      x ∉ ((circuitTrace D.field tag).map Dart.head).toFinset ∩ ((ret.val.trace D.field).map Dart.head).toFinset)
    (htrace : ret.val.trace D.field = pre ++ a :: successor D.field a :: post)
    (hcycle : TraceSegment.follows D.field ((successor D.field b :: middle) ++ [b]))
    (hcycleN : (((successor D.field b :: middle) ++ [b]).map Dart.bond).Nodup)
    (hsame : a.head = b.head) (hmin : near.2 ≤ b.head.2)
    (hdis : Disjoint (TraceSegment.support (ret.val.trace D.field))
      (TraceSegment.support ((successor D.field b :: middle) ++ [b])))
    (haxis : depth.axis = .vertical)
    (hlevel : depth.level = (lowerSupportRow near.2 u : ℝ) + 12 * (u : ℝ) + 1/2)
    (hdeep : ∃ e ∈ middle, depth.Straddles e) :
    let E := rejectedContactNominees D lifetime mark a.head
    E.card ≤ 1 ∧
    (∀ i ∈ E, insertionClearCenter D.time lifetime center a.head.toPoint radius = some i) ∧
    ∀ i, ({D with
      field := switch D.field a.head p
      nomination := fun l ↦ if l ∈ E then none else D.nomination l} : ClockTest ι).active
        lifetime mark i ↔ D.active lifetime mark i := by
  let C := (successor D.field b :: middle) ++ [b]
  let L := ret.val.trace D.field
  let cr := (C.map Dart.head).toFinset ∪ (C.map Dart.tail).toFinset
  let rr := (L.map Dart.head).toFinset ∪ (L.map Dart.tail).toFinset
  have hcr (x : Vertex) (hx : x ∈ cr) : x ∈ ((circuitTrace D.field tag).map Dart.head).toFinset := by
    have hh : ∃ e ∈ circuitTrace D.field tag, e.tail = x ∨ e.head = x := by
      rcases Finset.mem_union.mp hx with hh | hh
      · obtain ⟨e,he,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
        exact ⟨e,hsub _ he,Or.inr heq⟩
      · obtain ⟨e,he,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
        exact ⟨e,hsub _ he,Or.inl heq⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr (circuitTrace_head_of_incident hper hh))
  have hrr (x : Vertex) (hx : x ∈ rr) (hin : x ∈ cut) : x ∈ (L.map Dart.head).toFinset := by
    rcases Finset.mem_union.mp hx with hh | hh
    · exact hh
    · obtain ⟨e,he,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
      obtain ⟨f,hf,hfq⟩ := terminalTrace_head_of_inside_tail ret.val D.field he (heq.symm ▸ hin)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hf,hfq.trans heq⟩)
  have hprotect (i : ι) (x : Vertex)
      (ha : D.active lifetime mark i) (hx : D.nomination i = some x) :
      x ∉ cr ∩ rr ∧ Nonempty (ContactPortPrefixes D.field a.head
        (D.alpha * (D.threshold D.time * Real.exp (-mark i))) b.direction.opposite cr rr) := by
    refine ⟨?_,?_⟩
    · intro hc
      obtain ⟨hc,hr⟩ := Finset.mem_inter.mp hc
      have hc' := hcr x hc
      obtain ⟨e,he,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hc')
      have hx' := heq ▸ hcut e he
      exact havoid i x ha hx (Finset.mem_inter.mpr ⟨hc',hrr x hr hx'⟩)
    · exact contactPortPrefixes_of_registeredReturn R hu ret a b pre post middle _ (hwidth i ha)
        htrace hcycle hcycleN hsame hmin hdis depth haxis hlevel hdeep
  exact largeInsertion_rejectedContactNominees_active_of_local_peers D lifetime mark a.head p
    b.direction.opposite cr rr center hDist hs tileRadius radius hnear
    hradius hseparate hp hprotect


/-- The actual chosen large-circuit parameters give all three numerical
bounds read by the registered mask theorem. Good marks are needed only
at eligible centers in the contact's halo. -/
theorem chosenLargeRegisteredContact_budgets_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (s : ℝ) (v : ℕ) (k : Fin 256)
      (o : ExposureOutcome (Center q hq n j) input.sites) (w : Vertex),
      let D := chosenContactClockTest input s o
      let lifetime := fun i ↦ o.2.2 (.inl i)
      let mark := fun i ↦ o.2.2 (.inr i)
      let radius := α j * g j s + d j
      g j s * (M j)^(-(1/10 : ℝ)) ≤ (2 : ℝ)^v →
      g j s * (M j)^(-(1/40 : ℝ)) / 20 ≤ (2 : ℝ)^v →
      (∀ i, 0 ≤ mark i) →
      (∀ i, s < lifetime i → dist (chosenContactCenter input i) w.toPoint ≤ radius →
        mark i ≤ Real.log (M j)/40) →
      (∀ i, D.alpha * (D.threshold D.time * Real.exp (-mark i)) + d j ≤ radius) ∧
      (∀ i, Eligible lifetime D.distance D.threshold mark D.start D.time i →
        dist (chosenContactCenter input i) w.toPoint ≤ radius →
        2*radius ≤ D.threshold D.time * Real.exp (-mark i)) ∧
      (∀ i, 2*(D.alpha * (D.threshold D.time * Real.exp (-mark i))) < (transportRouteUnit v k : ℝ)) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [hM.eventually_ge_atTop 1,chosenLargeContact_clearingBudget_eventually h,
    chosenContact_largeRadius_eventually q hq n h 3] with j hm hclear hsmall
  intro input s v k o w D lifetime mark radius hlo hbig hn hgood
  have hm₀ := zero_lt_one.trans_le hm
  have hunit : (0 : ℝ) < (transportRouteUnit v k : ℝ) := by
    unfold transportRouteUnit
    positivity
  have hR (i : Center q hq n j) :
      D.alpha * (D.threshold D.time * Real.exp (-mark i)) ≤ α j * g j s :=
    chosenContact_mark_upper (s := s) hm₀ (hn i)
  refine ⟨fun i ↦ add_le_add (hR i) le_rfl,?_ ,?_⟩
  · exact fun i hi hh ↦ (hclear s).trans (chosenContact_mark_lower hm₀ (hgood i hi.1 hh))
  · intro i
    linarith only [hR i,hsmall s v hlo hbig k,hunit]

end Lorentz.Transport
