module

public import Lorentz.Transport.DepthCharge

public section

namespace Lorentz.Transport

open Adaptive Exposure Function Geometry MeasureTheory Network ProbabilityTheory
open Network.ExposedWire
open scoped ENNReal

variable {inside active : Finset Vertex}

/-- Stop at the first active head or at the first departure from the
scoring window. Before that stop the base field is already exposed. -/
private def depthEntryStops (window hidden : Finset Vertex) (e : Dart) : Prop :=
  e.head ∉ window ∨ e.head ∈ hidden

noncomputable def depthVisibleEntry (base : Config) (window hidden : Finset Vertex)
    (hit : Dart) : Option Dart := by
  classical
  exact if h : ∃ k : ℕ, depthEntryStops window hidden ((successor base)^[k] hit) then
    some ((successor base)^[Nat.find h] hit)
  else none

private theorem depthVisibleEntry_eq_some (base : Config) (window hidden : Finset Vertex)
    (hit : Dart) (k : ℕ) (hstop : depthEntryStops window hidden ((successor base)^[k] hit))
    (hbefore : ∀ j < k, ¬depthEntryStops window hidden ((successor base)^[j] hit)) :
    depthVisibleEntry base window hidden hit = some ((successor base)^[k] hit) := by
  classical
  have h : ∃ j : ℕ, depthEntryStops window hidden ((successor base)^[j] hit) := ⟨k, hstop⟩
  have hk : Nat.find h = k := le_antisymm (Nat.find_min' h hstop)
    (le_of_not_gt fun hlt => hbefore _ hlt (Nat.find_spec h))
  simp [depthVisibleEntry, h, hk]

private noncomputable def physicalDepthEntryAt (cut : Finset Vertex)
    (depth : CutLine) (region : Set Point) (base : Config) (hit : Dart) (observed : Finset Vertex) :
    Option (TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base))) := by
  classical
  exact if ∃ t ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (hit.point t) = depth.level ∧ hit.point t ∈ region then
    (depthVisibleEntry base (inside ∩ cut) (inside ∩ active) hit).bind fun e =>
      if h : e.head ∈ inside ∩ active ∧ e.head ∈ cut ∧ e.head ∉ observed then
        some ⟨depthIncomingIncidence base e h.1, depthInitialMemory inside active observed⟩
      else none
  else none

/-- At the actual observation entry the cut, energy boundary and memory
checks have passed, while the pairing at the new head remains unread. -/
noncomputable def physicalDepthEntry {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (x : ↥(inside ∩ active) → Pairing) :
    Option (TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base))) :=
  let η := fill (inside ∩ active) base x
  let hit := (successor η)^[depthStopIndex a depth η] a.dart
  physicalDepthEntryAt cut depth region base hit (depthPrefixSites a depth η)

private theorem physicalDepthEntry_eq_some_data {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (x : ↥(inside ∩ active) → Pairing)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base)))
    (h : physicalDepthEntry a depth region base x = some s) :
    let η := fill (inside ∩ active) base x
    let hit := (successor η)^[depthStopIndex a depth η] a.dart
    let observed := depthPrefixSites a depth η
    ∃ e : Dart, ∃ he : e.head ∈ inside ∩ active, e.head ∈ cut ∧
      depthVisibleEntry base (inside ∩ cut) (inside ∩ active) hit = some e ∧
      s = ⟨depthIncomingIncidence base e he, depthInitialMemory inside active observed⟩ := by
  classical
  intro η hit observed
  change physicalDepthEntryAt cut depth region base hit observed = some s at h
  unfold physicalDepthEntryAt at h
  split at h
  · cases he : depthVisibleEntry base (inside ∩ cut) (inside ∩ active) hit with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.bind_some] at h
      split at h
      · rename_i hc
        exact ⟨e, hc.1, hc.2.1, rfl, (Option.some.inj h).symm⟩
      · contradiction
  · contradiction

/-- The actual finite prefix specifies the entire entry state, including
failure. The remaining segment is evaluated in the exposed field. -/
theorem physicalDepthEntry_determined {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) :
    (depthPrefixQuery a depth (inside ∩ active) base).Determines
      (physicalDepthEntry (inside := inside) (active := active) a depth region base) := by
  classical
  intro x y h
  let hidden := inside ∩ active
  let ω := fill hidden base x
  let η := fill hidden base y
  have hfield : ∀ v ∈ depthPrefixSites a depth ω, ω v = η v := by
    intro v hv
    by_cases hh : v ∈ hidden
    · have he := h ⟨v, hh⟩ ((mem_depthPrefixQuery_sites a depth hidden base x ⟨v, hh⟩).mpr hv)
      simpa [ω, η, fill, hh] using he
    · simp [ω, η, hh]
  have hp := depthPrefixSites_eq_of_agree_on_prefix a depth hfield
  have he := depthPrefixQuery_determines_stopDart a depth hidden base h
  dsimp only at he
  unfold physicalDepthEntry
  dsimp only
  change (successor ω)^[depthStopIndex a depth ω] a.dart =
    (successor η)^[depthStopIndex a depth η] a.dart at he
  rw [he, hp]

/-- On every success fiber the state's memory is exactly the set of
hidden coordinates read by the physical pre-depth query. -/
theorem physicalDepthEntry_seen {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (x : ↥(inside ∩ active) → Pairing)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base)))
    (h : physicalDepthEntry a depth region base x = some s) :
    s.seen = depthInitialMemory inside active
      (depthPrefixSites a depth (fill (inside ∩ active) base x)) := by
  obtain ⟨_, _, _, _, rfl⟩ := physicalDepthEntry_eq_some_data a depth region base x s h
  rfl

/-- The visible continuation reaches a genuine dart of the physical stub.
The hypothetical last dart of the ordinary network is never used to
move the entry past the physical cut. -/
theorem depthVisibleEntry_mem_stub {cut : Finset Vertex} (a : CutStub cut)
    (base : Config) (x : ↥(inside ∩ active) → Pairing) (k : ℕ) (hk : k ≤ a.exitIndex (fill (inside ∩ active) base x))
    (e : Dart)
    (h : depthVisibleEntry base (inside ∩ cut) (inside ∩ active)
      ((successor (fill (inside ∩ active) base x))^[k] a.dart) = some e) :
    e ∈ a.trace (fill (inside ∩ active) base x) := by
  classical
  let η := fill (inside ∩ active) base x
  let hit := (successor η)^[k] a.dart
  let stops (d : Dart) := depthEntryStops (inside ∩ cut) (inside ∩ active) d
  have hstop (j : ℕ) (hj : j + k = a.exitIndex η) : stops ((successor η)^[j] hit) := by
    change depthEntryStops (inside ∩ cut) (inside ∩ active) ((successor η)^[j] ((successor η)^[k] a.dart))
    rw [← iterate_add_apply, hj]
    exact Or.inl (fun hc => a.head_exitIndex η (Finset.mem_inter.mp hc).2)
  have hex : ∃ j : ℕ, stops ((successor η)^[j] hit) :=
    ⟨a.exitIndex η - k, hstop _ (Nat.sub_add_cancel hk)⟩
  let n := Nat.find hex
  have hn : n ≤ a.exitIndex η - k := Nat.find_min' hex (hstop _ (Nat.sub_add_cancel hk))
  have hbefore (j : ℕ) (hj : j < n) : ¬stops ((successor η)^[j] hit) := Nat.find_min hex hj
  have hfollow (j : ℕ) (hj : j ≤ n) : (successor base)^[j] hit = (successor η)^[j] hit := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
      let d := (successor η)^[j] hit
      have hvisible : d.head ∉ inside ∩ active := fun hm => hbefore j (by omega) (Or.inr hm)
      have hpair : η d.head = base d.head := fill_visible _ _ _ hvisible
      change (⟨d.head, (base d.head).mate d.direction.opposite⟩ : Dart) =
        ⟨d.head, (η d.head).mate d.direction.opposite⟩
      rw [hpair]
  have hstopn : stops ((successor base)^[n] hit) := (hfollow n le_rfl).symm ▸ Nat.find_spec hex
  have hbaseBefore (j : ℕ) (hj : j < n) : ¬stops ((successor base)^[j] hit) := by
    rw [hfollow _ hj.le]
    exact hbefore j hj
  have he := depthVisibleEntry_eq_some base (inside ∩ cut) (inside ∩ active) hit n hstopn hbaseBefore
  change depthVisibleEntry base (inside ∩ cut) (inside ∩ active) hit = some e at h
  have hout : e = (successor base)^[n] hit := Option.some.inj (h.symm.trans he)
  rw [hout, hfollow n le_rfl, show (successor η)^[n] hit = (successor η)^[n + k] a.dart from
    (iterate_add_apply _ _ _ _).symm]
  apply List.mem_iff_getElem.mpr
  change k ≤ a.exitIndex η at hk
  have hlen : n + k < (a.trace η).length := by
    rw [CutStub.trace_length]
    omega
  exact ⟨n + k, hlen, a.trace_getElem η _ hlen⟩

theorem physicalDepthEntry_on_stub {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (x : ↥(inside ∩ active) → Pairing)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base)))
    (h : physicalDepthEntry a depth region base x = some s) :
    (endEquiv base s.dart).lastDart base ∈ a.trace (fill (inside ∩ active) base x) ∧
      ((endEquiv base s.dart).lastDart base).head ∈ cut := by
  let η := fill (inside ∩ active) base x
  obtain ⟨e, he, hc, hentry, rfl⟩ := physicalDepthEntry_eq_some_data a depth region base x s h
  rw [depthIncomingIncidence_lastDart]
  exact ⟨depthVisibleEntry_mem_stub a base x _ (depthStopIndex_le_exitIndex a depth η) e hentry, hc⟩

private theorem depthVisibleEntry_agree_on_first (base : Config) (window : Finset Vertex)
    (x : ↥(inside ∩ active) → Pairing) (hit : Dart) (k : ℕ)
    (hstop : depthEntryStops window (inside ∩ active)
      ((successor (fill (inside ∩ active) base x))^[k] hit))
    (hbefore : ∀ j < k, ¬depthEntryStops window (inside ∩ active)
      ((successor (fill (inside ∩ active) base x))^[j] hit)) :
    depthVisibleEntry base window (inside ∩ active) hit =
      some ((successor (fill (inside ∩ active) base x))^[k] hit) := by
  let η := fill (inside ∩ active) base x
  have hfollow (j : ℕ) (hj : j ≤ k) : (successor base)^[j] hit = (successor η)^[j] hit := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih (Nat.le_of_lt hj)]
      let d := (successor η)^[j] hit
      have hvisible : d.head ∉ inside ∩ active := fun hm => hbefore j (Nat.lt_of_succ_le hj) (Or.inr hm)
      have hpair : η d.head = base d.head := fill_visible _ _ _ hvisible
      change (⟨d.head, (base d.head).mate d.direction.opposite⟩ : Dart) =
        ⟨d.head, (η d.head).mate d.direction.opposite⟩
      rw [hpair]
  rw [← hfollow k le_rfl]
  apply depthVisibleEntry_eq_some
  · rwa [hfollow k le_rfl]
  · intro j hj
    rw [hfollow j hj.le]
    exact hbefore j hj

/-- When the physical depth list is nonempty, its first dart and its
pre-hit memory give exactly the entry used in the recombined score. -/
theorem physicalDepthEntry_eq_first_scan {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (x : ↥(inside ∩ active) → Pairing)
    (n : ℕ) (e : Dart) (rest : List Dart)
    (hscan : depthFreshHeads depth region active (inside ∩ cut) n
      (a.trace (fill (inside ∩ active) base x)) = e :: rest) :
    let η := fill (inside ∩ active) base x
    ∃ he : e.head ∈ inside ∩ active,
      physicalDepthEntry a depth region base x = some
        ⟨depthIncomingIncidence base e he, depthInitialMemory inside active
          (depthPreHitHeads depth active (a.trace η))⟩ := by
  classical
  intro η
  let path := a.trace η
  let keep (d : Dart) := !decide (depth.Straddles d)
  let before := path.takeWhile keep
  let seen := ((activeArrivals active before).map Dart.head).toFinset
  let success (d : Dart) : Prop := ∃ t ∈ Set.Ioo (0 : ℝ) 1,
    depth.axis.coord (d.point t) = depth.level ∧ d.point t ∈ region
  have hmatch : (match path.dropWhile keep with
    | [] => []
    | d :: tail => if success d then listFreshHeads active (inside ∩ cut) n seen (d :: tail) else []) =
      e :: rest := hscan
  cases hdrop : path.dropWhile keep with
  | nil => simp [hdrop] at hmatch
  | cons hit tail =>
    rw [hdrop] at hmatch
    change (if success hit then listFreshHeads active (inside ∩ cut) n seen (hit :: tail) else []) = e :: rest at hmatch
    have hsuccess : success hit := by
      by_contra h
      simp [h] at hmatch
    have hscan' : listFreshHeads active (inside ∩ cut) n seen (hit :: tail) = e :: rest := by
      simpa [hsuccess] using hmatch
    have htrace : path = before ++ hit :: tail := by
      rw [← hdrop]
      exact List.takeWhile_append_dropWhile.symm
    have hb (d : Dart) (hd : d ∈ before) : ¬depth.Straddles d := by
      have hk := List.mem_takeWhile_imp hd
      simpa [keep] using hk
    have hc : depth.Straddles hit := by
      obtain ⟨t, ht, htline, _⟩ := hsuccess
      exact (depth.straddles_iff_exists_crossing hit).mpr ⟨t, ht, htline⟩
    obtain ⟨hindex, hhit⟩ := depthStopIndex_eq_of_first_crossing a depth η before tail hit htrace hb hc
    have hstopDart : (successor η)^[depthStopIndex a depth η] a.dart = hit := hindex.symm ▸ hhit
    have hfollow : TraceSegment.follows η (hit :: tail) :=
      (a.trace_follows η).suffix (hdrop ▸ List.dropWhile_suffix keep)
    obtain ⟨first, hfirst, k, hd, hbetween⟩ :=
      listFreshHeads_first η (inside ∩ cut) active (hit :: tail) hfollow n seen e rest hscan'
    have hf : first = hit := by simpa using hfirst.symm
    subst first
    have hhead := (freshHeads_trace_properties active (inside ∩ cut) n seen (hit :: tail)).2.2.1 e
      (hscan'.symm ▸ List.mem_cons_self)
    have he : e.head ∈ inside ∩ active := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hhead.2.2).1, hhead.2.1⟩
    have hcut : e.head ∈ cut := (Finset.mem_inter.mp hhead.2.2).2
    have hmem : seen = depthPreHitHeads depth active path := rfl
    have hp := depthPreHitHeads_eq_inter_prefixSites a depth η active (hstopDart.symm ▸ hc)
    have hfresh : e.head ∉ depthPrefixSites a depth η := fun hx =>
      hhead.1 ((hmem.trans hp).symm ▸ Finset.mem_inter.mpr ⟨hhead.2.1, hx⟩)
    have hentry : depthVisibleEntry base (inside ∩ cut) (inside ∩ active) hit = some e := by
      rw [hd]
      apply depthVisibleEntry_agree_on_first
      · exact Or.inr (hd ▸ he)
      · intro j hj hstop
        obtain ⟨hin, hn⟩ := Finset.mem_sdiff.mp (hbetween j hj)
        exact hstop.elim (fun h => h hin) (fun h => hn (Finset.mem_inter.mp h).2)
    have hm : depthInitialMemory inside active (depthPrefixSites a depth η) =
        depthInitialMemory inside active (depthPreHitHeads depth active path) := by
      rw [hp]
      ext v
      cases v with
      | inl v => simp [active_mem_depthInitialMemory_iff, (Finset.mem_inter.mp v.property).2]
      | inr v => simp [depthInitialMemory]
    refine ⟨he, ?_⟩
    unfold physicalDepthEntry
    dsimp only
    rw [hstopDart, physicalDepthEntryAt, ite_eq_left hsuccess, hentry]
    simp only [Option.bind_some]
    have he' : e.head ∈ inside ∩ active ∧ e.head ∈ cut ∧ e.head ∉ depthPrefixSites a depth η :=
      ⟨he, hcut, hfresh⟩
    rw [dite_eq_left he', hm]

/-- Read the hidden pairings from the active network coordinates. The
dummy terminal coordinates never enter the physical filling. -/
@[expose] def pairingFillingOfColors (color : ExposedVertex inside active → Fin 3) :
    ↥(inside ∩ active) → Pairing :=
  fun v => pairingColor (color (.inl v))

/-- Entry on the finite product of network colors. Dummy boundary colors
can be integrated with mass one without affecting the physical entry. -/
noncomputable def physicalDepthColorEntry {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (color : ExposedVertex inside active → Fin 3) :
    Option (TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base))) :=
  physicalDepthEntry a depth region base (pairingFillingOfColors color)

theorem physicalDepthColorEntry_fiber {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (color color' : ExposedVertex inside active → Fin 3)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base)))
    (h : physicalDepthColorEntry a depth region base color = some s)
    (hag : AgreeOn s.seen color color') :
    physicalDepthColorEntry a depth region base color' = some s := by
  let x := pairingFillingOfColors color
  let y := pairingFillingOfColors color'
  have hs := physicalDepthEntry_seen a depth region base x s h
  have he : (depthPrefixQuery a depth (inside ∩ active) base).SameObservation x y := by
    intro v hv
    have hp := (mem_depthPrefixQuery_sites a depth (inside ∩ active) base x v).mp hv
    have hm := (active_mem_depthInitialMemory_iff _ v).mpr hp
    exact congrArg pairingColor (hag (.inl v) (hs.symm ▸ hm))
  exact (physicalDepthEntry_determined (inside := inside) (active := active) a depth region base he).symm.trans h

/-- The indicator of a particular successful entry depends only on that
entry's memory. This also holds on completions outside its fiber. -/
theorem physicalDepthColorEntry_indicator_determined {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base))) :
    open Classical in
    (StoppedSet.fixed s.seen).Determines
      (fun color => (if physicalDepthColorEntry a depth region base color = some s then (1 : ℝ) else 0)) := by
  classical
  intro color color' h
  have hag : AgreeOn s.seen color color' := h
  have he : physicalDepthColorEntry a depth region base color = some s ↔
      physicalDepthColorEntry a depth region base color' = some s :=
    ⟨fun hs => physicalDepthColorEntry_fiber a depth region base color color' s hs hag,
      fun hs => physicalDepthColorEntry_fiber a depth region base color' color s hs hag.symm⟩
  simp [he]

/-- The quantities charged by one depth walk. Failure contributes zero to
all three quantities. -/
structure DepthScoreCharge where
  score : ℝ
  stars : ℝ
  biasSq : ℝ

noncomputable def depthScoreChargeAt (base : Config) (cut : Finset Vertex)
    (u : ExposedVertex inside active → ℝ) (n : ℕ)
    (entry : Option (TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base))))
    (color : ExposedVertex inside active → Fin 3) : DepthScoreCharge :=
  match entry with
  | none => ⟨0, 0, 0⟩
  | some s =>
    let T := depthCutPortTrace base cut s.dart
    let run := T.trace.run s color
    ⟨depthCutScore base cut s u n color,
      ∑ k ∈ Finset.range n, T.stepStar u (run k),
      ∑ k ∈ Finset.range n, T.stepDrift u (run k) ^ 2⟩

theorem depthScoreChargeAt_nonneg (base : Config) (cut : Finset Vertex)
    (u : ExposedVertex inside active → ℝ) (n : ℕ)
    (entry : Option (TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base))))
    (color : ExposedVertex inside active → Fin 3) :
    0 ≤ (depthScoreChargeAt base cut u n entry color).score := by
  cases entry with
  | none => exact le_rfl
  | some s => exact depthCutScore_nonneg base cut s u n color

/-- Each pair physically registered by the clipped list is scored by the
same random entry used in the completed-output expectation. -/
theorem physicalDepthEntry_pair_le_score {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (x : ↥(inside ∩ active) → Pairing)
    (u : ExposedVertex inside active → ℝ) (cap n : ℕ)
    (hlen : (depthFreshHeads depth region active (inside ∩ cut) cap
      (a.trace (fill (inside ∩ active) base x))).length = n + 1) :
    let η := fill (inside ∩ active) base x
    let out := depthFreshHeads depth region active (inside ∩ cut) cap (a.trace η)
    let hit (j : Fin (n + 1)) := out[j.val]'(by simpa only [out, η, hlen] using j.isLt)
    let hin (j : Fin (n + 1)) : (hit j).head ∈ inside ∩ active := by
      have h := Finset.mem_inter.mp
        ((depthFreshHeads_trace_properties depth region active (inside ∩ cut) cap (a.trace η)).2.2.2
          (hit j) (List.getElem_mem _))
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h.2).1, h.1⟩
    let head (j : Fin (n + 1)) : ExposedVertex inside active := Sum.inl ⟨(hit j).head, hin j⟩
    ∀ i j : Fin (n + 1), (u (head i) - u (head j)) ^ 2 ≤
      (depthScoreChargeAt base cut u cap (physicalDepthEntry a depth region base x) (completionColors η)).score := by
  intro η out hit hin head i j
  have hfield : ∀ v ∈ spliceInterior inside active, base v = η v := by
    intro v hv
    exact (fill_visible _ _ _ (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp h).2)).symm
  let memory := depthInitialMemory inside active (depthPreHitHeads depth active (a.trace η))
  let start : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base)) :=
    ⟨depthIncomingIncidence base (hit 0) (hin 0), memory⟩
  have hn : out ≠ [] := List.length_pos_iff.mp (by rw [show out.length = n + 1 from hlen]; omega)
  obtain ⟨e, rest, he⟩ := List.exists_cons_of_ne_nil hn
  have hfirst : hit 0 = e := by
    change out[0]'(by have h : out.length = n + 1 := hlen; omega) = e
    simp [he]
  obtain ⟨ha, hs⟩ := physicalDepthEntry_eq_first_scan a depth region base x cap e rest he
  have hincoming : depthIncomingIncidence base (hit 0) (hin 0) = depthIncomingIncidence base e ha := by
    have heq : depthHeadEnd (inside := inside) (active := active) (hit 0) (hin 0) = depthHeadEnd e ha :=
      WireEnd.dart_injective (congrArg Dart.reverse hfirst)
    simp only [depthIncomingIncidence, heq]
  have hentry : physicalDepthEntry a depth region base x = some start := by
    rw [hs]
    exact congrArg some (congrArg₂ TraceNetwork.State.mk hincoming.symm rfl)
  rw [hentry]
  exact depthFreshHeads_pair_le_cutScore a base η depth region hfield u cap n hlen i j

theorem depthScoreChargeAt_congr_active (base : Config) (cut : Finset Vertex)
    (u : ExposedVertex inside active → ℝ) (n : ℕ)
    (entry : Option (TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base))))
    (color color' : ExposedVertex inside active → Fin 3)
    (hcolor : ∀ a : ↥(inside ∩ active), color (.inl a) = color' (.inl a)) :
    depthScoreChargeAt base cut u n entry color = depthScoreChargeAt base cut u n entry color' := by
  cases entry with
  | none => rfl
  | some s =>
    simp only [depthScoreChargeAt, depthCutScore_congr_active base cut s u n color color' hcolor,
      depthCut_run_congr_active base cut s color color' hcolor]

private theorem completionColors_fill_active (base : Config) (color : ExposedVertex inside active → Fin 3)
    (a : ↥(inside ∩ active)) :
    completionColors (fill (inside ∩ active) base (pairingFillingOfColors color)) (.inl a) = color (.inl a) := by
  classical
  change pairingColorEquiv.symm (fill (inside ∩ active) base (pairingFillingOfColors color) a.val) = color (.inl a)
  rw [show fill (inside ∩ active) base (pairingFillingOfColors color) a.val = pairingColor (color (.inl a)) by
    simp [fill, a.property, pairingFillingOfColors]]
  exact pairingColorEquiv.symm_apply_apply _

private theorem sum_entry_partition {X I : Type*} [Fintype X] [DecidableEq I] (entry : X → I) (f : I → X → ℝ) :
    (∑ x, f (entry x) x) = ∑ i ∈ Finset.univ.image entry,
      weightedMean (fun x => if entry x = i then 1 else 0) (f i) := by
  classical
  rw [show (∑ x, f (entry x) x) = ∑ x, ∑ i ∈ Finset.univ.image entry, (if entry x = i then 1 else 0) * f i x by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (entry x)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · exact fun h => (h (Finset.mem_image_of_mem entry (Finset.mem_univ x))).elim]
  rw [Finset.sum_comm]
  rfl

/-- Recombine all actual physical entry fibers in the finite color product.
The stars and biases remain inside the completion average, allowing them
to be summed over all stubs before using the energy budget. -/
theorem physicalDepthColorEntry_score_sum_le {cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config)
    (u : ExposedVertex inside active → ℝ) (n : ℕ) :
    let score (color : ExposedVertex inside active → Fin 3) :=
      depthScoreChargeAt base cut u n (physicalDepthColorEntry a depth region base color) color
    (∑ color, (score color).score) ≤
      75 * (∑ color, (score color).stars) + 12 * n * ∑ color, (score color).biasSq := by
  classical
  intro score
  let entry := physicalDepthColorEntry (inside := inside) (active := active) a depth region base
  let mass (s : Option (TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active base))))
      (color : ExposedVertex inside active → Fin 3) : ℝ := if entry color = s then 1 else 0
  let charge := depthScoreChargeAt base cut u n
  let states := Finset.univ.image entry
  have hpart (field : DepthScoreCharge → ℝ) :
      (∑ color, field (score color)) = ∑ s ∈ states, weightedMean (mass s) (fun color => field (charge s color)) := by
    simpa only [score, states, mass, charge, entry] using
      (sum_entry_partition entry (fun s color => field (charge s color)))
  rw [hpart DepthScoreCharge.score, hpart DepthScoreCharge.stars, hpart DepthScoreCharge.biasSq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro state _
  cases state with
  | none => simp [charge, depthScoreChargeAt, weightedMean]
  | some s =>
    exact depthCutScore_weighted_le base cut s u n (mass (some s))
      (fun color => by dsimp [mass]; split <;> positivity)
      (physicalDepthColorEntry_indicator_determined a depth region base s)

open Network.PhysicalEnergy in
/-- For every completion, all entries combined spend only the fourfold
physical head budget. This is the cost side of the recombined inequality. -/
theorem physicalDepthAllEntries_local_cost_le (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point) (base : Config) (n : ℕ)
    (color : ExposedVertex inside active → Fin 3) :
    let u := minimizer (inside := inside) (active := active) geo axis base
    let charge (a : CutStub cut) := depthScoreChargeAt base cut (fun v => u (.inl v)) n
      (physicalDepthColorEntry a depth region base color) color
    (∑ a : CutStub cut, (75 * (charge a).stars + 12 * (n : ℝ) * (charge a).biasSq)) ≤
      300 * ∑ y ∈ inside ∩ active ∩ cut, physicalDepthHeadCost (inside := inside) (active := active) geo base n y := by
  classical
  intro u charge
  let x := pairingFillingOfColors color
  let η := fill (inside ∩ active) base x
  let entry (a : CutStub cut) := physicalDepthColorEntry a depth region base color
  let reads (a : CutStub cut) := (entry a).elim [] (fun s => depthCutReadDarts base η cut s n)
  let cost := physicalDepthHeadCost (inside := inside) (active := active) geo base n
  have hentry (a : CutStub cut) s (h : entry a = some s) :
      (endEquiv base s.dart).lastDart base ∈ a.trace η ∧ ((endEquiv base s.dart).lastDart base).head ∈ cut :=
    physicalDepthEntry_on_stub a depth region base x s h
  have hfield : ∀ v ∈ spliceInterior inside active, base v = η v := by
    intro v hv
    exact (fill_visible _ _ _ (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp h).2)).symm
  calc
    _ ≤ ∑ a : CutStub cut, 75 * ∑ y ∈ ((reads a).map Dart.head).toFinset, cost y := by
      apply Finset.sum_le_sum
      intro a _
      change 75 * (depthScoreChargeAt base cut (fun v => u (.inl v)) n (entry a) color).stars + _ ≤ _
      have hcongr := depthScoreChargeAt_congr_active base cut (fun v => u (.inl v)) n (entry a)
        (completionColors η) color (completionColors_fill_active base color)
      change 75 * (depthScoreChargeAt base cut (fun v => u (.inl v)) n (entry a) color).stars +
        12 * (n : ℝ) * (depthScoreChargeAt base cut (fun v => u (.inl v)) n (entry a) color).biasSq ≤ _
      rw [← hcongr]
      cases hs : entry a with
      | none => simp [depthScoreChargeAt, reads, hs]
      | some s =>
        simpa only [depthScoreChargeAt, reads, hs, Option.elim_some] using
          physicalDepthCutStepCost_le_readCharge geo axis base η cut s n
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := depthCutReadDarts_local_charge_le base η cut entry hfield hentry n cost
        (physicalDepthHeadCost_nonneg geo base n)
      linarith only [h]

open Network.PhysicalEnergy in
theorem physicalDepthAllEntries_cost_le (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point) (base : Config) (n : ℕ)
    (color : ExposedVertex inside active → Fin 3) :
    let u := minimizer (inside := inside) (active := active) geo axis base
    let charge (a : CutStub cut) := depthScoreChargeAt base cut (fun v => u (.inl v)) n
      (physicalDepthColorEntry a depth region base color) color
    (∑ a : CutStub cut, (75 * (charge a).stars + 12 * (n : ℝ) * (charge a).biasSq)) ≤
      75 * ((8 + (n : ℝ) * geo.weak) * D (inside := inside) (active := active) geo base) := by
  refine (physicalDepthAllEntries_local_cost_le geo axis cut depth region base n color).trans ?_
  have ha := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.inter_subset_left : (inside ∩ active ∩ cut) ⊆ inside ∩ active)
    (fun y _ _ ↦ physicalDepthHeadCost_nonneg (inside := inside) (active := active) geo base n y)
  have hg := physicalDepthHeadCost_sum_active_le (inside := inside) (active := active) geo base n
  linarith only [ha,hg]

open Network.PhysicalEnergy in
/-- The expected score summed over the actual random entries of every
inward stub. The bound pays the energy budget once for the whole cut. -/
theorem physicalDepthAllEntries_local_expectation_le (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point) (base : Config) (n : ℕ) :
    let u := minimizer (inside := inside) (active := active) geo axis base
    let score (a : CutStub cut) (color : ExposedVertex inside active → Fin 3) :=
      depthScoreChargeAt base cut (fun v => u (.inl v)) n (physicalDepthColorEntry a depth region base color) color
    (∑ color, ∑ a, (score a color).score) / (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) ≤
      300 * ∑ y ∈ inside ∩ active ∩ cut, physicalDepthHeadCost (inside := inside) (active := active) geo base n y := by
  classical
  intro u score
  have hcard : 0 < (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩)
  apply (div_le_iff₀ hcard).2
  calc
    _ = ∑ a : CutStub cut, ∑ color, (score a color).score := Finset.sum_comm
    _ ≤ ∑ a : CutStub cut, (75 * (∑ color, (score a color).stars) +
        12 * (n : ℝ) * ∑ color, (score a color).biasSq) :=
      Finset.sum_le_sum fun a _ => physicalDepthColorEntry_score_sum_le a depth region base (fun v => u (.inl v)) n
    _ = ∑ color, ∑ a : CutStub cut, (75 * (score a color).stars + 12 * (n : ℝ) * (score a color).biasSq) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_comm
    _ ≤ _ := by
      let C := 300 * ∑ y ∈ inside ∩ active ∩ cut,
        physicalDepthHeadCost (inside := inside) (active := active) geo base n y
      calc
        _ ≤ ∑ _color : ExposedVertex inside active → Fin 3, C :=
          Finset.sum_le_sum fun color _ => physicalDepthAllEntries_local_cost_le geo axis cut depth region base n color
        _ = _ := by simp [C, nsmul_eq_mul, mul_comm]

open Network.PhysicalEnergy in
theorem physicalDepthAllEntries_expectation_le (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point) (base : Config) (n : ℕ) :
    let u := minimizer (inside := inside) (active := active) geo axis base
    let score (a : CutStub cut) (color : ExposedVertex inside active → Fin 3) :=
      depthScoreChargeAt base cut (fun v => u (.inl v)) n (physicalDepthColorEntry a depth region base color) color
    (∑ color, ∑ a, (score a color).score) / (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) ≤
      75 * ((8 + (n : ℝ) * geo.weak) * D (inside := inside) (active := active) geo base) := by
  refine (physicalDepthAllEntries_local_expectation_le geo axis cut depth region base n).trans ?_
  have ha := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.inter_subset_left : (inside ∩ active ∩ cut) ⊆ inside ∩ active)
    (fun y _ _ ↦ physicalDepthHeadCost_nonneg (inside := inside) (active := active) geo base n y)
  have hg := physicalDepthHeadCost_sum_active_le (inside := inside) (active := active) geo base n
  linarith only [ha,hg]

theorem color_average_eq_active_average (f : (↥(inside ∩ active) → Pairing) → ℝ) :
    (∑ color : ExposedVertex inside active → Fin 3, f (pairingFillingOfColors color)) /
        (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) =
      (∑ x : ↥(inside ∩ active) → Pairing, f x) / (Fintype.card (↥(inside ∩ active) → Pairing) : ℝ) := by
  classical
  let A := ↥(inside ∩ active)
  let B := {a : WireEnd inside active // a.dart.tail ∉ inside}
  let terminals : Fintype B := Fintype.ofFinite _
  let E : (ExposedVertex inside active → Fin 3) ≃ (A → Pairing) × (B → Fin 3) :=
    (Equiv.sumArrowEquivProdArrow A B (Fin 3)).trans
      ((Equiv.arrowCongr (Equiv.refl A) pairingColorEquiv).prodCongr (Equiv.refl (B → Fin 3)))
  have hproj (color : ExposedVertex inside active → Fin 3) : (E color).1 = pairingFillingOfColors color := rfl
  have hsum : (∑ color : ExposedVertex inside active → Fin 3, f (pairingFillingOfColors color)) =
      (Fintype.card (B → Fin 3) : ℝ) * ∑ x, f x := by
    calc
      _ = ∑ y : (A → Pairing) × (B → Fin 3), f y.1 := by
        simpa only [hproj] using E.sum_comp (fun y => f y.1)
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  have hcard := Fintype.card_congr E
  rw [Fintype.card_prod] at hcard
  rw [hsum, hcard, Nat.cast_mul, mul_comm (Fintype.card (A → Pairing) : ℝ)]
  have hB : (Fintype.card (B → Fin 3) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := B → Fin 3))
  exact mul_div_mul_left _ _ hB

theorem integral_uniformFinite_eq_average {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (f : X → ℝ) :
    (∫ x, f x ∂(uniformOn (Set.univ : Set X))) = (∑ x, f x) / (Fintype.card X : ℝ) := by
  have h (x : X) : (uniformOn Set.univ : Measure X).real {x} = (1 : ℝ) / Fintype.card X := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast]
  rw [integral_fintype (Integrable.of_finite (f := f))]
  simp_rw [h, smul_eq_mul]
  rw [← Finset.mul_sum, one_div, div_eq_mul_inv, mul_comm]

open Network.PhysicalEnergy in
/-- The entry score as a statistic of the actual hidden physical
pairings. It does not depend on any dummy terminal color. -/
@[expose] noncomputable def physicalDepthFillingScore (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point) (base : Config) (n : ℕ)
    (x : ↥(inside ∩ active) → Pairing) : ℝ :=
  let u := minimizer (inside := inside) (active := active) geo axis base
  let color := completionColors (fill (inside ∩ active) base x)
  ∑ a : CutStub cut, (depthScoreChargeAt base cut (fun v => u (.inl v)) n
    (physicalDepthEntry a depth region base x) color).score

open Network.PhysicalEnergy in
theorem physicalDepthFillingScore_uniform_local_le (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point) (base : Config) (n : ℕ) :
    (∫ x, physicalDepthFillingScore (inside := inside) (active := active) geo axis cut depth region base n x
      ∂(uniformOn Set.univ : Measure (↥(inside ∩ active) → Pairing))) ≤
      300 * ∑ y ∈ inside ∩ active ∩ cut, physicalDepthHeadCost (inside := inside) (active := active) geo base n y := by
  let f := physicalDepthFillingScore (inside := inside) (active := active) geo axis cut depth region base n
  have : Nonempty (↥(inside ∩ active) → Pairing) := ⟨fun _ => .straight⟩
  change (∫ x, f x ∂(uniformOn Set.univ)) ≤ _
  rw [integral_uniformFinite_eq_average f, ← color_average_eq_active_average f]
  have hstat (color : ExposedVertex inside active → Fin 3) :
      f (pairingFillingOfColors color) = ∑ a : CutStub cut,
        (depthScoreChargeAt base cut (fun v => minimizer geo axis base (.inl v)) n
          (physicalDepthColorEntry a depth region base color) color).score := by
    unfold f physicalDepthFillingScore
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg DepthScoreCharge.score (depthScoreChargeAt_congr_active base cut _ n _ _ _
      (completionColors_fill_active base color))
  simp_rw [hstat]
  exact physicalDepthAllEntries_local_expectation_le geo axis cut depth region base n

open Network.PhysicalEnergy in
private theorem physicalDepth_local_budget_le (geo : Geometry) (base : Config) (cut : Finset Vertex) (n : ℕ) :
    300 * (∑ y ∈ inside ∩ active ∩ cut, physicalDepthHeadCost (inside := inside) (active := active) geo base n y) ≤
      75 * ((8 + (n : ℝ) * geo.weak) * D (inside := inside) (active := active) geo base) := by
  have ha := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.inter_subset_left : (inside ∩ active ∩ cut) ⊆ inside ∩ active)
    (fun y _ _ ↦ physicalDepthHeadCost_nonneg (inside := inside) (active := active) geo base n y)
  have hg := physicalDepthHeadCost_sum_active_le (inside := inside) (active := active) geo base n
  linarith only [ha,hg]

open Network.PhysicalEnergy in
theorem physicalDepthFillingScore_uniform_le (geo : Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point) (base : Config) (n : ℕ) :
    (∫ x, physicalDepthFillingScore (inside := inside) (active := active) geo axis cut depth region base n x
      ∂(uniformOn Set.univ : Measure (↥(inside ∩ active) → Pairing))) ≤
      75 * ((8 + (n : ℝ) * geo.weak) * D (inside := inside) (active := active) geo base) :=
  (physicalDepthFillingScore_uniform_local_le geo axis cut depth region base n).trans
    (physicalDepth_local_budget_le geo base cut n)

section RecordLaw

open Network.PhysicalEnergy

variable {ι : Type*} [Fintype ι]

/-- Evaluate the clipped depth scores on the physical filling of an
actual output record. The record's hidden sites are the active energy sites. -/
noncomputable def physicalDepthRecordScore (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point)
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active) (n : ℕ) (x : R.Filling) : ℝ :=
  physicalDepthFillingScore (inside := inside) (active := active) geo axis cut depth region R.test.field n
    (fun a => x ⟨a.val, hhidden.symm ▸ a.property⟩)

private theorem physicalDepthRecordScore_uniform_local_le (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point)
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active) (n : ℕ) :
    (∫ x, physicalDepthRecordScore geo axis cut depth region R hhidden n x ∂R.uniformFilling) ≤
      300 * ∑ y ∈ inside ∩ active ∩ cut,
        physicalDepthHeadCost (inside := inside) (active := active) geo R.test.field n y := by
  classical
  let f := physicalDepthFillingScore (inside := inside) (active := active) geo axis cut depth region R.test.field n
  let E : R.Filling ≃ (↥(inside ∩ active) → Pairing) :=
    (Equiv.subtypeEquivRight (fun v => by rw [hhidden])).arrowCongr (Equiv.refl Pairing)
  have hscore (x : R.Filling) : physicalDepthRecordScore geo axis cut depth region R hhidden n x = f (E x) := rfl
  rw [FreshExposureRecord.uniformFilling, integral_uniformFinite_eq_average]
  simp_rw [hscore]
  rw [E.sum_comp f, Fintype.card_congr E]
  have : Nonempty (↥(inside ∩ active) → Pairing) := ⟨fun _ => .straight⟩
  rw [← integral_uniformFinite_eq_average f]
  exact physicalDepthFillingScore_uniform_local_le geo axis cut depth region R.test.field n

/-- Recombined score expectation on the actual fixed output record,
jointly with the clocks. This is an unnormalized expected charge:
the energy budget is multiplied by the mass of the record. -/
theorem physicalDepthRecord_joint_local_expected_le (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point)
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active) (n : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1) :
    let μ := R.jointLaw q hq c hcap
    (∫ z, physicalDepthRecordScore geo axis cut depth region R hhidden n z.1 ∂μ) ≤
      (μ Set.univ).toReal * (300 * ∑ y ∈ inside ∩ active ∩ cut,
        physicalDepthHeadCost (inside := inside) (active := active) geo R.test.field n y) := by
  let ν := R.visibleWeight q c • R.clockBranch
  have : IsFiniteMeasure ν := by
    constructor
    rw [show ν Set.univ = R.visibleWeight q c * R.clockBranch Set.univ by rfl]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R.visibleWeight_ne_top q hq c hcap)) (measure_lt_top _ _)
  let f := physicalDepthRecordScore geo axis cut depth region R hhidden n
  change (∫ z, f z.1 ∂R.jointLaw q hq c hcap) ≤ _
  rw [R.jointLaw_eq_product q hq c hcap]
  change (∫ z, f z.1 ∂R.uniformFilling.prod ν) ≤
    ((R.uniformFilling.prod ν) Set.univ).toReal * _
  have hf : Measurable f := measurable_of_finite f
  have hm : (R.uniformFilling.prod ν) Set.univ = ν Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    simp only [show R.uniformFilling Set.univ = 1 from measure_univ, one_mul]
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    Measure.map_fst_prod, integral_smul_measure, hm, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (physicalDepthRecordScore_uniform_local_le geo axis cut depth region R hhidden n)
    ENNReal.toReal_nonneg

theorem physicalDepthRecord_joint_expected_le (geo : Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point)
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active) (n : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1) :
    let μ := R.jointLaw q hq c hcap
    (∫ z, physicalDepthRecordScore geo axis cut depth region R hhidden n z.1 ∂μ) ≤
      (μ Set.univ).toReal * (75 * ((8 + (n : ℝ) * geo.weak) *
        D (inside := inside) (active := active) geo R.test.field)) :=
  (physicalDepthRecord_joint_local_expected_le geo axis cut depth region R hhidden n q hq c hcap).trans
    (mul_le_mul_of_nonneg_left (physicalDepth_local_budget_le geo R.test.field cut n) ENNReal.toReal_nonneg)

/-- The same expected score directly under the restriction of the
completed finite exposure law to its actual record event. -/
theorem physicalDepthRecord_output_local_expected_le (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point)
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active) (n : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1) :
    let μ := R.law q hq c hcap
    (∫ z, physicalDepthRecordScore geo axis cut depth region R hhidden n (R.readHidden z.1)
        ∂μ.restrict R.event) ≤
      (μ R.event).toReal * (300 * ∑ y ∈ inside ∩ active ∩ cut,
        physicalDepthHeadCost (inside := inside) (active := active) geo R.test.field n y) := by
  intro μ
  let f (z : R.Filling × (ι ⊕ ι → ℝ)) := physicalDepthRecordScore geo axis cut depth region R hhidden n z.1
  have hf : Measurable f := (measurable_of_finite (physicalDepthRecordScore geo axis cut depth region R hhidden n)).comp
    (measurable_fst : Measurable (Prod.fst : R.Filling × (ι ⊕ ι → ℝ) → R.Filling))
  have hmap : (∫ z, f (R.hiddenAndClock z) ∂μ.restrict R.event) = ∫ z, f z ∂R.jointLaw q hq c hcap :=
    (integral_map R.measurable_hiddenAndClock.aemeasurable hf.aestronglyMeasurable).symm
  have hmass : R.jointLaw q hq c hcap Set.univ = μ R.event := by
    rw [FreshExposureRecord.jointLaw, Measure.map_apply R.measurable_hiddenAndClock MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  change (∫ z, f (R.hiddenAndClock z) ∂μ.restrict R.event) ≤ _
  rw [hmap, ← hmass]
  exact physicalDepthRecord_joint_local_expected_le geo axis cut depth region R hhidden n q hq c hcap

theorem physicalDepthRecord_output_expected_le (geo : Geometry) (axis : Bool)
    (cut : Finset Vertex) (depth : CutLine) (region : Set Point)
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active) (n : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1) :
    let μ := R.law q hq c hcap
    (∫ z, physicalDepthRecordScore geo axis cut depth region R hhidden n (R.readHidden z.1)
        ∂μ.restrict R.event) ≤
      (μ R.event).toReal * (75 * ((8 + (n : ℝ) * geo.weak) *
        D (inside := inside) (active := active) geo R.test.field)) :=
  (physicalDepthRecord_output_local_expected_le geo axis cut depth region R hhidden n q hq c hcap).trans
    (mul_le_mul_of_nonneg_left (physicalDepth_local_budget_le geo R.test.field cut n) ENNReal.toReal_nonneg)

end RecordLaw

/-- The prescribed radius for the centered switch forest. -/
noncomputable def depthSwitchRadius (M : ℝ) : ℕ := ⌈2 * Real.log M / Real.log 3⌉₊

/-- The source depth cap is twice the switch radius plus three. -/
@[expose] noncomputable def depthScoreCap (M : ℝ) : ℕ := 2 * depthSwitchRadius M + 3

theorem depthScoreCap_log_le {M : ℝ} (hM : 1 ≤ M) :
    (depthScoreCap M : ℝ) ≤ (4 / Real.log 3) * Real.log M + 5 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log M / Real.log 3 by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hM)) hlog.le)).le
  unfold depthScoreCap depthSwitchRadius
  push_cast
  ring_nf at hceil ⊢
  linarith only [hceil]

theorem depthScoreCap_mul_weak_le {M : ℝ} (hM : 1 ≤ M) :
    (depthScoreCap M : ℝ) * (M ^ 2)⁻¹ ≤ (4 / Real.log 3 + 5) / M := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hz : 0 ≤ 2 * Real.log M / Real.log 3 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hM)) hlog3.le
  have hlog : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  have hceil := (Nat.ceil_lt_add_one hz).le
  have hcap : (depthScoreCap M : ℝ) ≤ (4 / Real.log 3 + 5) * M := by
    unfold depthScoreCap depthSwitchRadius
    push_cast
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2)) hlog3.le
    have hfive := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 5)
    ring_nf at hceil hdiv ⊢
    linarith only [hceil, hdiv, hfive]
  calc
    _ ≤ ((4 / Real.log 3 + 5) * M) * (M ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right hcap (by positivity)
    _ = _ := by field_simp

/-- The actual switch radius makes the residual variance at most `M⁻²`,
the same order as the chosen weak conductance. -/
theorem depthSwitchRadius_residual_le {M : ℝ} (hM : 1 ≤ M) :
    (1 / 3 : ℝ) ^ depthSwitchRadius M ≤ (M ^ 2)⁻¹ := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hceil : 2 * Real.log M / Real.log 3 ≤ (depthSwitchRadius M : ℝ) := Nat.le_ceil _
  have hlog := (div_le_iff₀ hlog3).mp hceil
  have hpow : M ^ 2 ≤ (3 : ℝ) ^ depthSwitchRadius M := by
    calc
      _ = Real.exp (2 * Real.log M) := by
        rw [two_mul, Real.exp_add, Real.exp_log hpos, pow_two]
      _ ≤ Real.exp ((depthSwitchRadius M : ℝ) * Real.log 3) := Real.exp_le_exp.mpr hlog
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) hpow

open Network.PhysicalEnergy in
/-- At the source cap and weak conductance the completed-record
oscillation bound has a constant independent of the chosen scale. -/
theorem physicalDepthRecord_output_sourceCap_le {ι : Type*} [Fintype ι]
    (geo : Network.PhysicalEnergy.Geometry) (axis : Bool) {M : ℝ} (hM : 1 ≤ M)
    (hweak : geo.weak = (M ^ 2)⁻¹) (cut : Finset Vertex) (depth : CutLine) (region : Set Point)
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1) :
    let μ := R.law q hq c hcap
    (∫ z, physicalDepthRecordScore geo axis cut depth region R hhidden (depthScoreCap M) (R.readHidden z.1)
      ∂μ.restrict R.event) ≤
      (μ R.event).toReal * (75 * ((13 + 4 / Real.log 3) * D (inside := inside) (active := active) geo R.test.field)) := by
  intro μ
  have h := physicalDepthRecord_output_expected_le geo axis cut depth region R hhidden
    (depthScoreCap M) q hq c hcap
  have hc : 0 ≤ 4 / Real.log 3 + 5 := by
    have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hn := (depthScoreCap_mul_weak_le hM).trans (div_le_self hc hM)
  rw [← hweak] at hn
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (D_nonneg geo R.test.field)
  linarith only [hn]

end Lorentz.Transport
