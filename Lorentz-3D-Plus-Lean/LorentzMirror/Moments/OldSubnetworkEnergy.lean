import LorentzMirror.Moments.PhysicalAxialInterval
import LorentzMirror.Moments.OldCoreRestriction

namespace LorentzMirror.Moments.CutVolume

open scoped Classical BigOperators

variable {d : ℕ} {V : CutVolume d} {ω : Environment d} {core : Finset (Site d)}

/-- The raw outward port determines the physical site of an active
tail, independently of the proof of activity. -/
theorem activeTail_of_port (e : V.Jump ω core) (a : V.PortAt) (ha : e.val.val = .inl a) :
    ∃ x : V.Interior ω core, V.activeTail ω core e = .inl x ∧ x.val = a.1 := by
  have ht : V.tail ω core e = .inl a.1 := by simp [tail, endpoint, ha]
  have he : V.activeTail ω core e = .inl ⟨a.1, e, ht⟩ := by
    unfold activeTail
    split
    · rename_i z hz
      exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (hz.symm.trans ht)))
    · rename_i t hbad
      cases hbad.symm.trans ht
  exact ⟨_, he, rfl⟩

theorem activeTail_of_terminal_dart (e : V.Jump ω core) (t : V.Terminal)
    (ht : e.val.val = .inr t) : V.activeTail ω core e = .inr t := by
  rw [V.terminalJump_unique ω core t e ht, V.activeTail_terminalJump]

private theorem port_mem_of_stop (e : V.Jump ω core) (a : V.PortAt) (ha : e.val.val = .inl a) :
    a.1.val ∈ core := by
  have h := congrArg (fun t : V.ActiveDart ω => t.val) e.property
  change V.exposedTurn ω core e.val.val = e.val.val at h
  rw [ha] at h
  by_contra hn
  simp only [exposedTurn, ite_eq_right hn, scatter, Sum.inl.injEq] at h
  exact (ω a.1.val).apply_ne a.2 (congrArg Prod.snd h)

/-- Geometry of an old straight edge in the subnetwork used to
represent the old cell means. Axial blank intervals may run across
a common face. A ground interval may be read in either orientation. -/
inductive OldSubnetworkEdge (mark : Site d → Bool) (e : V.Jump ω core) : Prop
  | interval (x : ℕ → {a : Site d // a ∈ V.sites}) (v : Port d) (N : ℕ)
      (start : e.val.val = .inl (x 0, v))
      (finish : (V.reverseJump ω core e).val.val = .inl (x (N + 1), v.opposite))
      (step : ∀ j ≤ N, (x (j + 1)).val = (x j).val + v.displacement)
      (blank : ∀ j < N, mark (x (j + 1)).val = false)
  | ground (flip : Bool) (x : ℕ → {a : Site d // a ∈ V.sites}) (v : Port d) (N : ℕ)
      (t : V.Terminal)
      (start : (if flip then V.reverseJump ω core e else e).val.val = .inl (x 0, v))
      (finish : (if flip then e else V.reverseJump ω core e).val.val = .inr t)
      (step : ∀ j < N, (x (j + 1)).val = (x j).val + v.displacement)
      (blank : ∀ j < N, mark (x (j + 1)).val = false)
      (exit : V.IsTerminated (x N, v))

section
variable {B : ℕ} (sites : Finset (Site d)) (ω : Environment d) (mark : Site d → Bool)
variable (cut cut' : PhysicalBond d → Bool) (hcut : ∀ b, cut b = true → cut' b = true)
variable (old new : Finset (Site d)) (hrooms : old ⊆ new)
variable (hold : ∀ c ∈ old, cellSites c B ⊆ sites)
variable (hnew : ∀ c ∈ new, cellSites c B ⊆ sites)

local notation "V₀" => (CutVolume.mk sites cut)
local notation "V₁" => (CutVolume.mk sites cut')
local notation "core₀" => retainedCore V₀ ω mark old hold
local notation "core₁" => retainedCore V₁ ω mark new hnew

include hcut hrooms

/-- Retain the signed physical dart at an old core port. New stops
may alter the other endpoint without changing this label. -/
noncomputable def oldPortLift (e : (V₀).Jump ω core₀) (a : (V₀).PortAt)
    (ha : e.val.val = .inl a) : (V₁).Jump ω core₁ := by
  have hactive : (V₀).Active ω (.inl a) := by simpa only [ha] using e.val.property
  have hmem := retainedCore_mono_cuts sites ω mark cut cut' hcut old new hrooms hold hnew
    (port_mem_of_stop e a ha)
  refine ⟨⟨.inl a, active_mono_cuts ω sites cut cut' hcut _ hactive⟩, Subtype.ext ?_⟩
  change (V₁).exposedTurn ω core₁ (.inl a) = .inl a
  simp [exposedTurn, hmem]

theorem oldPortLift_raw (e : (V₀).Jump ω core₀) (a : (V₀).PortAt) (ha : e.val.val = .inl a) :
    (oldPortLift sites ω mark cut cut' hcut old new hrooms hold hnew e a ha).val.val = .inl a := rfl

/-- Lift just the core ends of old jumps. The old terminals already
have prescribed value zero in the old energy. -/
noncomputable def oldJumpIncidenceLift (e : (V₀).Jump ω core₀) :
    Option ((V₁).Jump ω core₁) :=
  if ha : ∃ a : (V₀).PortAt, e.val.val = .inl a then
    some (oldPortLift sites ω mark cut cut' hcut old new hrooms hold hnew e ha.choose ha.choose_spec)
  else none

private theorem oldJumpIncidenceLift_port (e : (V₀).Jump ω core₀)
    (a : (V₀).PortAt) (ha : e.val.val = .inl a) :
    oldJumpIncidenceLift sites ω mark cut cut' hcut old new hrooms hold hnew e =
      some (oldPortLift sites ω mark cut cut' hcut old new hrooms hold hnew e a ha) := by
  have hex : ∃ p : (V₀).PortAt, e.val.val = .inl p := ⟨a, ha⟩
  unfold oldJumpIncidenceLift
  rw [dite_eq_left hex]
  congr 1
  have he := Sum.inl.inj (hex.choose_spec.symm.trans ha)
  subst a
  rfl

private theorem oldJumpIncidenceLift_terminal (e : (V₀).Jump ω core₀)
    (t : (V₀).Terminal) (ht : e.val.val = .inr t) :
    oldJumpIncidenceLift sites ω mark cut cut' hcut old new hrooms hold hnew e = none := by
  have hn : ¬∃ p : (V₀).PortAt, e.val.val = .inl p := by
    rintro ⟨p, hp⟩
    cases ht.symm.trans hp
  unfold oldJumpIncidenceLift
  rw [dite_eq_right hn]

theorem oldJumpIncidenceLift_raw (e : (V₀).Jump ω core₀) (f : (V₁).Jump ω core₁)
    (hf : oldJumpIncidenceLift sites ω mark cut cut' hcut old new hrooms hold hnew e = some f) :
    ∃ a : (V₀).PortAt, e.val.val = .inl a ∧ f.val.val = .inl a := by
  unfold oldJumpIncidenceLift at hf
  split at hf
  · rename_i hex
    have he := Option.some.inj hf
    exact ⟨hex.choose, hex.choose_spec, he ▸ rfl⟩
  · cases hf

local notation "pull" => oldCoreVertexEmbedding sites ω mark cut cut' hcut old new hrooms hold hnew

private theorem oldPortLift_value (e : (V₀).Jump ω core₀) (a : (V₀).PortAt)
    (ha : e.val.val = .inl a) (u : (V₁).Interior ω core₁ → ℝ) :
    DirectedNetwork.zeroExtend (u ∘ pull) ((V₀).activeTail ω core₀ e) =
      DirectedNetwork.zeroExtend u ((V₁).activeTail ω core₁
        (oldPortLift sites ω mark cut cut' hcut old new hrooms hold hnew e a ha)) := by
  obtain ⟨x₀, h₀, hx₀⟩ := activeTail_of_port e a ha
  obtain ⟨x₁, h₁, hx₁⟩ := activeTail_of_port
    (oldPortLift sites ω mark cut cut' hcut old new hrooms hold hnew e a ha) a rfl
  rw [h₀, h₁, DirectedNetwork.zeroExtend_inl, DirectedNetwork.zeroExtend_inl]
  exact congrArg u (Subtype.ext (hx₀.trans hx₁.symm))

/-- The post-cut drop paid by one old internal incidence. -/
noncomputable def oldIncidenceCost (u : (V₁).Interior ω core₁ → ℝ) (e : (V₀).Jump ω core₀) : ℝ :=
  (oldJumpIncidenceLift sites ω mark cut cut' hcut old new hrooms hold hnew e).elim
    0 (fun f => ((V₁).jumpDrop ω core₁ u f)^2)

omit hcut hrooms in
private theorem blank_not_newCore {z : Site d} (hz : mark z = false) : z ∉ core₁ := by
  intro h
  have hmark := (Finset.mem_filter.mp h).2.1
  rw [hz] at hmark
  contradiction

private theorem oldGround_side (e : (V₀).Jump ω core₀)
    (x : ℕ → {a : Site d // a ∈ sites}) (v : Port d) (N : ℕ) (t : (V₀).Terminal)
    (hstart : e.val.val = .inl (x 0, v))
    (hfinish : ((V₀).reverseJump ω core₀ e).val.val = .inr t)
    (hnext : ∀ j < N, (x (j + 1)).val = (x j).val + v.displacement)
    (hmark : ∀ j < N, mark (x (j + 1)).val = false)
    (exit : (V₀).IsTerminated (x N, v))
    (hblank : ∀ z, mark z = false → ω z = Matching.straight d)
    (u : (V₁).Interior ω core₁ → ℝ) :
    ((V₀).jumpDrop ω core₀ (u ∘ pull) e)^2 =
      oldIncidenceCost sites ω mark cut cut' hcut old new hrooms hold hnew u e := by
  let f := oldPortLift sites ω mark cut cut' hcut old new hrooms hold hnew e (x 0, v) hstart
  have hexit : (V₁).IsTerminated (x N, v) := exit.imp id (hcut _)
  obtain ⟨t', ht'⟩ := (V₁).axial_interval_to_terminal ω core₁ f x v N rfl hnext
    (fun j hj => ⟨blank_not_newCore sites ω mark cut' new hnew (hmark j hj), hblank _ (hmark j hj)⟩) hexit
  unfold oldIncidenceCost
  rw [oldJumpIncidenceLift_port sites ω mark cut cut' hcut old new hrooms hold hnew e _ hstart]
  change ((V₀).jumpDrop ω core₀ (u ∘ pull) e)^2 = ((V₁).jumpDrop ω core₁ u f)^2
  rw [jumpDrop, jumpDrop, activeTail_of_terminal_dart _ _ hfinish, ht',
    (V₁).activeTail_terminalJump, DirectedNetwork.zeroExtend_inr, DirectedNetwork.zeroExtend_inr]
  rw [oldPortLift_value sites ω mark cut cut' hcut old new hrooms hold hnew e _ hstart u]

/-- Each selected old edge costs at most two times the sum of the
post-cut energies of its lifted core incidences. Interior marks of
the old interval are blank, so they introduce no new core stops. -/
theorem oldSubnetworkEdge_gradient_le (e : (V₀).Jump ω core₀)
    (h : OldSubnetworkEdge mark e) (hblank : ∀ z, mark z = false → ω z = Matching.straight d)
    (u : (V₁).Interior ω core₁ → ℝ) :
    ((V₀).jumpDrop ω core₀ (u ∘ pull) e)^2 ≤
      2 * (oldIncidenceCost sites ω mark cut cut' hcut old new hrooms hold hnew u e +
        oldIncidenceCost sites ω mark cut cut' hcut old new hrooms hold hnew u ((V₀).reverseJump ω core₀ e)) := by
  rcases h with ⟨x, v, N, hstart, hfinish, hnext, hm⟩ |
    ⟨flip, x, v, N, t, hstart, hfinish, hnext, hm, hexit⟩
  · let f := oldPortLift sites ω mark cut cut' hcut old new hrooms hold hnew e (x 0, v) hstart
    let g := oldPortLift sites ω mark cut cut' hcut old new hrooms hold hnew
      ((V₀).reverseJump ω core₀ e) (x (N+1), v.opposite) hfinish
    have hval₁ := oldPortLift_value sites ω mark cut cut' hcut old new hrooms hold hnew
      e (x 0, v) hstart u
    have hval₂ := oldPortLift_value sites ω mark cut cut' hcut old new hrooms hold hnew
      ((V₀).reverseJump ω core₀ e) (x (N+1), v.opposite) hfinish u
    unfold oldIncidenceCost
    rw [oldJumpIncidenceLift_port sites ω mark cut cut' hcut old new hrooms hold hnew e _ hstart,
      oldJumpIncidenceLift_port sites ω mark cut cut' hcut old new hrooms hold hnew _ _ hfinish]
    change ((V₀).jumpDrop ω core₀ (u ∘ pull) e)^2 ≤
      2 * (((V₁).jumpDrop ω core₁ u f)^2 + ((V₁).jumpDrop ω core₁ u g)^2)
    rw [jumpDrop, hval₁, hval₂, sub_sq_comm]
    rcases (V₁).axial_interval_jumps ω core₁ f g x v N rfl rfl hnext
      (fun j hj => ⟨blank_not_newCore sites ω mark cut' new hnew (hm j hj), hblank _ (hm j hj)⟩)
      with he | ⟨a, b, ha, hb⟩
    · have hh : (DirectedNetwork.zeroExtend u ((V₁).activeTail ω core₁ f) -
          DirectedNetwork.zeroExtend u ((V₁).activeTail ω core₁ g))^2 =
          ((V₁).jumpDrop ω core₁ u f)^2 := by rw [jumpDrop, he, sub_sq_comm]
      rw [hh]
      nlinarith only [sq_nonneg ((V₁).jumpDrop ω core₁ u f), sq_nonneg ((V₁).jumpDrop ω core₁ u g)]
    · exact (V₁).split_drop_le_grounding_jumps ω core₁ u f g a b ha hb
  · cases flip with
    | false =>
      have h := oldGround_side sites ω mark cut cut' hcut old new hrooms hold hnew e
        x v N t hstart hfinish hnext hm hexit hblank u
      have hz : oldIncidenceCost sites ω mark cut cut' hcut old new hrooms hold hnew
          u ((V₀).reverseJump ω core₀ e) = 0 := by
        unfold oldIncidenceCost
        have hf : ((V₀).reverseJump ω core₀ e).val.val = .inr t := hfinish
        rw [oldJumpIncidenceLift_terminal sites ω mark cut cut' hcut old new hrooms hold hnew _ _ hf]
        rfl
      rw [hz, add_zero, ← h]
      nlinarith only [sq_nonneg ((V₀).jumpDrop ω core₀ (u ∘ pull) e)]
    | true =>
      have h := oldGround_side sites ω mark cut cut' hcut old new hrooms hold hnew
        ((V₀).reverseJump ω core₀ e) x v N t hstart
        (by simpa only [ite_true, reverseJump_reverseJump] using hfinish)
        hnext hm hexit hblank u
      have hsq : ((V₀).jumpDrop ω core₀ (u ∘ pull) ((V₀).reverseJump ω core₀ e))^2 =
          ((V₀).jumpDrop ω core₀ (u ∘ pull) e)^2 := by rw [(V₀).jumpDrop_reverse, neg_sq]
      have hz : oldIncidenceCost sites ω mark cut cut' hcut old new hrooms hold hnew u e = 0 := by
        unfold oldIncidenceCost
        rw [oldJumpIncidenceLift_terminal sites ω mark cut cut' hcut old new hrooms hold hnew e _ hfinish]
        rfl
      rw [hz, zero_add, ← h, hsq]
      nlinarith only [sq_nonneg ((V₀).jumpDrop ω core₀ (u ∘ pull) e)]


set_option maxHeartbeats 1200000 in
/-- The total energy of the old straight subnetwork, evaluated on a
post-cut potential, is controlled by the common post-cut energy.
Each old signed core incidence lifts to a distinct physical label,
even when both ends of an old edge now stop at different cuts. -/
theorem oldSubnetwork_energy_le (O₀ : (V₀).Orientation ω core₀) (O₁ : (V₁).Orientation ω core₁)
    (oldEdges : Finset ((V₀).Arrow ω core₀ O₀))
    (hgeom : ∀ e ∈ oldEdges, OldSubnetworkEdge mark e.val)
    (hblank : ∀ z, mark z = false → ω z = Matching.straight d)
    (u : (V₁).Interior ω core₁ → ℝ) :
    let _ : Fintype ((V₁).Arrow ω core₁ O₁) := (V₁).instFintypeArrow ω core₁ O₁
    let u₀ := u ∘ pull
    (∑ e ∈ oldEdges, (((V₀).directed ω core₀ O₀).gradient (DirectedNetwork.zeroExtend u₀) e)^2)
      ≤ 4 * ((V₁).directed ω core₁ O₁).energy u := by
  classical
  intro inst u₀
  letI : Fintype ((V₁).Arrow ω core₁ O₁) := inst
  let legs (z : oldEdges × Bool) := if z.2 then z.1.val.val else (V₀).reverseJump ω core₀ z.1.val.val
  have hside (z : oldEdges × Bool) : O₀.forward (legs z) = z.2 := by
    rcases z with ⟨e, b⟩
    cases b
    · change O₀.forward ((V₀).reverseJump ω core₀ e.val.val) = false
      rw [O₀.reverse_forward, e.val.property]
      rfl
    · exact e.val.property
  have hlegs : Function.Injective legs := by
    intro z w he
    have hb : z.2 = w.2 := (hside z).symm.trans ((congrArg O₀.forward he).trans (hside w))
    rcases z with ⟨e, b⟩
    rcases w with ⟨f, c⟩
    change b = c at hb
    subst c
    apply congrArg (fun x : oldEdges => (x, b))
    apply Subtype.ext
    apply Subtype.ext
    cases b
    · change (V₀).reverseJump ω core₀ e.val.val = (V₀).reverseJump ω core₀ f.val.val at he
      simpa only [reverseJump_reverseJump] using congrArg ((V₀).reverseJump ω core₀) he
    · exact he
  let lift (z : oldEdges × Bool) := oldJumpIncidenceLift sites ω mark cut cut' hcut old new hrooms hold hnew (legs z)
  let A := {z : oldEdges × Bool // (lift z).isSome}
  let _ : Fintype A := Fintype.ofFinite _
  let tag (z : A) := (lift z.val).get z.property
  have htag : Function.Injective tag := by
    intro z w h
    have hz : lift z.val = some (tag z) := Option.eq_some_of_isSome z.property
    have hw : lift w.val = some (tag w) := Option.eq_some_of_isSome w.property
    obtain ⟨a, ha, hza⟩ := oldJumpIncidenceLift_raw sites ω mark cut cut' hcut old new hrooms hold hnew
      (legs z.val) (tag z) hz
    obtain ⟨b, hb, hwb⟩ := oldJumpIncidenceLift_raw sites ω mark cut cut' hcut old new hrooms hold hnew
      (legs w.val) (tag w) hw
    rw [h, hwb] at hza
    have hab := Sum.inl.inj hza
    apply Subtype.ext
    apply hlegs
    apply Subtype.ext
    apply Subtype.ext
    rw [ha, hb, hab]
  let cost (z : oldEdges × Bool) := oldIncidenceCost sites ω mark cut cut' hcut old new hrooms hold hnew
    u (legs z)
  have hsum :
      (∑ z, cost z) = ∑ z : A, ((V₁).jumpDrop ω core₁ u (tag z))^2 := by
    have hs : ∀ z : A, cost z.val = ((V₁).jumpDrop ω core₁ u (tag z))^2 := by
      intro z
      change (lift z.val).elim 0 _ = _
      rw [Option.eq_some_of_isSome z.property]
      rfl
    calc
      _ = ∑ z ∈ Finset.univ.filter (fun z => (lift z).isSome), cost z := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro z _
        dsimp only [cost]
        change (lift z).elim 0 _ = if (lift z).isSome then (lift z).elim 0 _ else 0
        cases lift z <;> rfl
      _ = (∑ z : A, cost (Subtype.val z)) :=
        Finset.sum_subtype _ (by intro z; simp) cost
      _ = _ := Finset.sum_congr rfl fun z _ => hs z
  have hbound : (∑ z, cost z) ≤ 2 * ((V₁).directed ω core₁ O₁).energy u := by
    rw [hsum]
    exact (V₁).sum_distinct_jumpDrop_sq_le ω core₁ O₁ u tag htag
  have htotal := Finset.sum_le_sum (s := (Finset.univ : Finset oldEdges)) fun e _ =>
    oldSubnetworkEdge_gradient_le sites ω mark cut cut' hcut old new hrooms hold hnew e.val.val
      (hgeom _ e.property) hblank u
  have heq : (∑ e : oldEdges, (((V₀).directed ω core₀ O₀).gradient (DirectedNetwork.zeroExtend u₀) e.val)^2) =
      ∑ e ∈ oldEdges, (((V₀).directed ω core₀ O₀).gradient (DirectedNetwork.zeroExtend u₀) e)^2 :=
    (Finset.sum_subtype oldEdges (fun _ => Iff.rfl)
      (fun e => (((V₀).directed ω core₀ O₀).gradient (DirectedNetwork.zeroExtend u₀) e)^2)).symm
  calc
    _ = _ := heq.symm
    _ ≤ ∑ e : oldEdges, 2 * (oldIncidenceCost sites ω mark cut cut' hcut old new hrooms hold hnew u e.val.val +
        oldIncidenceCost sites ω mark cut cut' hcut old new hrooms hold hnew u
          ((V₀).reverseJump ω core₀ e.val.val)) := htotal
    _ = 2 * ∑ z, cost z := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp [Fintype.sum_bool, cost, legs, add_comm]
    _ ≤ _ := by linarith only [hbound]


end
end LorentzMirror.Moments.CutVolume
