module

public import Lorentz.Transport.DepthOutput
public import Lorentz.Adaptive.ProductInspection

public section

namespace Lorentz.Transport

open Function Adaptive Geometry

private theorem exists_depthStop {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (ω : Config) :
    ∃ k : ℕ, let e := (successor ω)^[k] a.dart
      e.head ∉ cut ∨ depth.Straddles e :=
  ⟨a.exitIndex ω, Or.inl (a.head_exitIndex ω)⟩

/-- Stop before reading the head pairing of the first depth-crossing dart,
or at the outward dart of the physical cut if the crossing never occurs. -/
noncomputable def depthStopIndex {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (ω : Config) : ℕ := by
  classical
  exact Nat.find (exists_depthStop a depth ω)

theorem depthStopIndex_le_exitIndex {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (ω : Config) :
    depthStopIndex a depth ω ≤ a.exitIndex ω := by
  classical
  exact Nat.find_min' (exists_depthStop a depth ω) (Or.inl (a.head_exitIndex ω))

theorem depthStopIndex_stops {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (ω : Config) :
    let e := (successor ω)^[depthStopIndex a depth ω] a.dart
    e.head ∉ cut ∨ depth.Straddles e := by
  classical
  exact Nat.find_spec (exists_depthStop a depth ω)

theorem before_depthStopIndex {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (ω : Config) {k : ℕ} (hk : k < depthStopIndex a depth ω) :
    let e := (successor ω)^[k] a.dart
    e.head ∈ cut ∧ ¬depth.Straddles e := by
  classical
  have h := Nat.find_min (exists_depthStop a depth ω) hk
  exact ⟨not_not.mp (fun hn => h (Or.inl hn)), fun hc => h (Or.inr hc)⟩

/-- A split at the first crossing of a terminal trace identifies the
actual prefix stopping index and its crossing dart. -/
theorem depthStopIndex_eq_of_first_crossing {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (ω : Config) (before after : List Dart) (hit : Dart)
    (htrace : a.trace ω = before ++ hit :: after) (hbefore : ∀ e ∈ before, ¬depth.Straddles e)
    (hcross : depth.Straddles hit) :
    depthStopIndex a depth ω = before.length ∧ (successor ω)^[before.length] a.dart = hit := by
  classical
  have hk : before.length < (a.trace ω).length := by simp [htrace]
  have hhit : (successor ω)^[before.length] a.dart = hit := by
    rw [← a.trace_getElem ω before.length hk]
    simp [htrace]
  have hle : depthStopIndex a depth ω ≤ before.length := by
    apply Nat.find_min' (exists_depthStop a depth ω)
    exact Or.inr (hhit.symm ▸ hcross)
  have hge : before.length ≤ depthStopIndex a depth ω := by
    by_contra! hh
    let j := depthStopIndex a depth ω
    have hj : j < before.length := hh
    have hlen : j < (a.trace ω).length := hj.trans hk
    have he : (successor ω)^[j] a.dart = before[j] := by
      rw [← a.trace_getElem ω j hlen]
      simp [htrace, List.getElem_append_left hj]
    have hjExit : j < a.exitIndex ω := by
      rw [CutStub.trace_length] at hk
      omega
    exact (depthStopIndex_stops a depth ω).elim
      (fun h => h (a.head_before_exitIndex ω hjExit))
      (fun h => hbefore _ (List.getElem_mem hj) (he ▸ h))
  exact ⟨le_antisymm hle hge, hhit⟩

/-- The actual inspected pairing sites strictly before the stop dart. -/
noncomputable def depthPrefixSites {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (ω : Config) : Finset Vertex :=
  (Finset.range (depthStopIndex a depth ω)).image
    (fun k => ((successor ω)^[k] a.dart).head)

theorem depthPrefixSites_subset {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (ω : Config) : depthPrefixSites a depth ω ⊆ a.readSites ω := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr
    ((Finset.mem_range.mp hk).trans_le (depthStopIndex_le_exitIndex a depth ω)))

/-- The prefix replays through its final dart under agreement only on the
sites queried strictly before the stop. -/
theorem depthPrefix_replay {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) {ω η : Config}
    (h : ∀ x ∈ depthPrefixSites a depth ω, ω x = η x) (k : ℕ)
    (hk : k ≤ depthStopIndex a depth ω) :
    (successor ω)^[k] a.dart = (successor η)^[k] a.dart := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsite : ((successor ω)^[k] a.dart).head ∈ depthPrefixSites a depth ω :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have he := h _ hsite
    rw [iterate_succ_apply', iterate_succ_apply', ← ih (by omega)]
    let d := (successor ω)^[k] a.dart
    change (⟨d.head, (ω d.head).mate d.direction.opposite⟩ : Dart) =
      ⟨d.head, (η d.head).mate d.direction.opposite⟩
    rw [he]

theorem depthStopIndex_eq_of_agree_on_prefix {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) {ω η : Config}
    (h : ∀ x ∈ depthPrefixSites a depth ω, ω x = η x) :
    depthStopIndex a depth ω = depthStopIndex a depth η := by
  classical
  have hle : depthStopIndex a depth η ≤ depthStopIndex a depth ω := by
    apply Nat.find_min' (exists_depthStop a depth η)
    rw [← depthPrefix_replay a depth h _ le_rfl]
    exact depthStopIndex_stops a depth ω
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) hle
  have hb := before_depthStopIndex a depth ω hlt
  have he := depthPrefix_replay a depth h _ hle
  exact (depthStopIndex_stops a depth η).elim
    (fun hn => hn (he ▸ hb.1)) (fun hc => hb.2 (he.symm ▸ hc))

theorem depthPrefixSites_eq_of_agree_on_prefix {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) {ω η : Config}
    (h : ∀ x ∈ depthPrefixSites a depth ω, ω x = η x) :
    depthPrefixSites a depth ω = depthPrefixSites a depth η := by
  unfold depthPrefixSites
  rw [← depthStopIndex_eq_of_agree_on_prefix a depth h]
  exact Finset.image_congr fun k hk =>
    congrArg Dart.head (depthPrefix_replay a depth h k (Finset.mem_range.mp hk).le)

/-- On a crossing, the scanner's remembered active vertices are exactly
the active pairings inspected before the geometric depth stop. -/
theorem depthPreHitHeads_eq_inter_prefixSites {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (ω : Config) (active : Finset Vertex)
    (hcross : depth.Straddles ((successor ω)^[depthStopIndex a depth ω] a.dart)) :
    depthPreHitHeads depth active (a.trace ω) = active ∩ depthPrefixSites a depth ω := by
  classical
  let path := a.trace ω
  let k := depthStopIndex a depth ω
  let keep (d : Dart) : Bool := !decide (depth.Straddles d)
  have hk : k < path.length := by
    rw [CutStub.trace_length]
    exact Nat.lt_succ_of_le (depthStopIndex_le_exitIndex a depth ω)
  have hkeep : ∀ e ∈ path.take k, keep e := by
    intro e he
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp he
    have hik : i < k := by simp only [List.length_take] at hi; omega
    rw [← h, List.getElem_take, a.trace_getElem]
    simp [keep, (before_depthStopIndex a depth ω hik).2]
  have hnot : ¬(keep path[k]) := by
    rw [a.trace_getElem]
    have hcross' : depth.Straddles ((successor ω)^[k] a.dart) := hcross
    simp [keep, hcross']
  have htake : path.takeWhile keep = path.take k := by
    conv_lhs => rw [← List.take_append_drop k path, List.takeWhile_append_of_pos hkeep,
      List.drop_eq_getElem_cons hk, List.takeWhile_cons_of_neg hnot, List.append_nil]
  change ((activeArrivals active (path.takeWhile keep)).map Dart.head).toFinset = _
  rw [htake]
  ext v
  simp only [List.mem_toFinset, List.mem_map, activeArrivals_mem, Finset.mem_inter, depthPrefixSites,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨e, ⟨he, hactive⟩, rfl⟩
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp he
    have hik : i < k := by simp only [List.length_take] at hi; omega
    rw [List.getElem_take, a.trace_getElem] at h
    exact ⟨hactive, i, hik, congrArg Dart.head h⟩
  · rintro ⟨hactive, i, hi, rfl⟩
    have hilen : i < (path.take k).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨hi, hi.trans hk⟩
    refine ⟨(path.take k)[i], ⟨List.getElem_mem _, ?_⟩, ?_⟩
    · rwa [List.getElem_take, a.trace_getElem]
    · rw [List.getElem_take, a.trace_getElem]

private theorem depthCompletion_agree_on {hidden : Finset Vertex} {base : Config}
    {x y : hidden → Pairing} {sites : Finset Vertex}
    (h : ∀ v : hidden, v.val ∈ sites → x v = y v) :
    ∀ v ∈ sites, Exposure.fill hidden base x v = Exposure.fill hidden base y v := by
  intro v hv
  by_cases hh : v ∈ hidden
  · simpa [Exposure.fill, hh] using h ⟨v, hh⟩ hv
  · simp [Exposure.fill, hh]

/-- The physical pre-depth inspection, restricted to the still-hidden sites,
is a stopped observation on their finite product law. -/
noncomputable def depthPrefixQuery {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (hidden : Finset Vertex) (base : Config) :
    StoppedSet (fun _ : hidden => Pairing) where
  sites x := Finset.univ.filter fun v =>
    v.val ∈ depthPrefixSites a depth (Exposure.fill hidden base x)
  stable {x y} h := by
    have hfield : ∀ v ∈ depthPrefixSites a depth (Exposure.fill hidden base x),
        Exposure.fill hidden base x v = Exposure.fill hidden base y v :=
      depthCompletion_agree_on fun v hv => h v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    rw [depthPrefixSites_eq_of_agree_on_prefix a depth hfield]

@[simp] theorem mem_depthPrefixQuery_sites {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (hidden : Finset Vertex) (base : Config)
    (x : hidden → Pairing) (v : hidden) :
    v ∈ (depthPrefixQuery a depth hidden base).sites x ↔
      v.val ∈ depthPrefixSites a depth (Exposure.fill hidden base x) := by
  simp [depthPrefixQuery]

/-- The prefix observation determines the depth-or-exit dart without
requiring a read of its head pairing at that occurrence. -/
theorem depthPrefixQuery_determines_stopDart {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (hidden : Finset Vertex) (base : Config) :
    (depthPrefixQuery a depth hidden base).Determines
      (fun x => (successor (Exposure.fill hidden base x))^[
        depthStopIndex a depth (Exposure.fill hidden base x)] a.dart) := by
  intro x y h
  have hfield : ∀ v ∈ depthPrefixSites a depth (Exposure.fill hidden base x),
      Exposure.fill hidden base x v = Exposure.fill hidden base y v :=
    depthCompletion_agree_on fun v hv => h v ((mem_depthPrefixQuery_sites a depth hidden base x v).mpr hv)
  dsimp only
  rw [← depthStopIndex_eq_of_agree_on_prefix a depth hfield]
  exact depthPrefix_replay a depth hfield _ le_rfl

/-- Successful depth fibers keep exactly the same pre-hit active memory.
The entry test depends on the observed stop dart, so the other completions
in that fiber cross the same depth line at the same bond. -/
theorem depthPrefixQuery_same_memory_on_crossing {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (hidden : Finset Vertex) (base : Config)
    (x y : hidden → Pairing) (active : Finset Vertex)
    (h : (depthPrefixQuery a depth hidden base).SameObservation x y)
    (hx : depth.Straddles ((successor (Exposure.fill hidden base x))^[
      depthStopIndex a depth (Exposure.fill hidden base x)] a.dart)) :
    depthPreHitHeads depth active (a.trace (Exposure.fill hidden base x)) =
      depthPreHitHeads depth active (a.trace (Exposure.fill hidden base y)) := by
  have hfield : ∀ v ∈ depthPrefixSites a depth (Exposure.fill hidden base x),
      Exposure.fill hidden base x v = Exposure.fill hidden base y v :=
    depthCompletion_agree_on fun v hv => h v ((mem_depthPrefixQuery_sites a depth hidden base x v).mpr hv)
  have he := depthPrefixQuery_determines_stopDart a depth hidden base h
  dsimp only at he
  have hy := he ▸ hx
  rw [depthPreHitHeads_eq_inter_prefixSites a depth _ active hx,
    depthPreHitHeads_eq_inter_prefixSites a depth _ active hy,
    depthPrefixSites_eq_of_agree_on_prefix a depth hfield]

/-- From the observed depth hit, a stretch of visible pairings can be
followed to the first candidate active head on the same prefix fiber. -/
theorem depthPrefixQuery_replay_visible_entry {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (hidden : Finset Vertex) (base : Config) (x y : hidden → Pairing)
    (h : (depthPrefixQuery a depth hidden base).SameObservation x y) (n : ℕ)
    (hvisible : let ω := Exposure.fill hidden base x
      let hit := (successor ω)^[depthStopIndex a depth ω] a.dart
      ∀ j < n, ((successor ω)^[j] hit).head ∉ hidden) :
    let ω := Exposure.fill hidden base x
    let η := Exposure.fill hidden base y
    let hit := (successor ω)^[depthStopIndex a depth ω] a.dart
    let hit' := (successor η)^[depthStopIndex a depth η] a.dart
    (successor ω)^[n] hit = (successor η)^[n] hit' := by
  intro ω η hit hit'
  have hhit : hit = hit' := depthPrefixQuery_determines_stopDart a depth hidden base h
  rw [← hhit]
  change ∀ j < n, ((successor ω)^[j] hit).head ∉ hidden at hvisible
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih (fun j hj => hvisible j (Nat.lt_succ_of_lt hj))]
    let e := (successor ω)^[n] hit
    have hsite : e.head ∉ hidden := hvisible n (Nat.lt_succ_self n)
    have hpair : ω e.head = η e.head := by
      change Exposure.fill hidden base x e.head = Exposure.fill hidden base y e.head
      simp [Exposure.fill_visible, hsite]
    change (⟨e.head, (ω e.head).mate e.direction.opposite⟩ : Dart) =
      ⟨e.head, (η e.head).mate e.direction.opposite⟩
    rw [hpair]

/-- A hidden coordinate never inspected by the physical depth query keeps
its reference marginal on the positive-mass prefix fiber. The reference
law is the already-conditioned product of hidden pairings. -/
theorem depthPrefixQuery_conditional_product {cut : Finset Vertex}
    (a : CutStub cut) (depth : CutLine) (hidden : Finset Vertex) (base : Config)
    (u : hidden → FiniteLaw Pairing) (x : hidden → Pairing) (v : hidden) (c : Pairing)
    (hv : v.val ∉ depthPrefixSites a depth (Exposure.fill hidden base x))
    (hpos : let Q := depthPrefixQuery a depth hidden base
      0 < ((FiniteLaw.product u).map Q.observe).mass (Q.observe x)) :
    let Q := depthPrefixQuery a depth hidden base
    ((FiniteLaw.product u).conditional Q.observe (fun y => y v) (Q.observe x)).mass c = (u v).mass c := by
  classical
  exact StoppedSet.conditional_product_mass (depthPrefixQuery a depth hidden base) u x v
    (fun h => hv ((mem_depthPrefixQuery_sites a depth hidden base x v).mp h)) c hpos

end Lorentz.Transport
