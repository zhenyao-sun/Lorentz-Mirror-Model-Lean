import LorentzMirror.Moments.PathOrientation

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

private theorem core_mem_of_jump (e : V.Jump ω core) (x : V.PortAt)
    (h : e.val.val = .inl x) : x.1.val ∈ core := by
  classical
  have he := congrArg Subtype.val e.property
  change V.exposedTurn ω core e.val.val = e.val.val at he
  rw [h] at he
  by_contra hx
  simp only [exposedTurn, ite_eq_right hx, scatter, Sum.inl.injEq] at he
  exact Matching.apply_ne (ω x.1.val) x.2 (congrArg Prod.snd he)

private theorem paired_fixed (e : V.Jump ω core) :
    (V.alternating ω core).turn ((V.alternating ω ∅).turn e.val) =
      (V.alternating ω ∅).turn e.val := by
  classical
  apply Subtype.ext
  rcases h : e.val.val with x | t
  · have hx := V.core_mem_of_jump ω core e x h
    change V.exposedTurn ω core (V.exposedTurn ω ∅ e.val.val) = V.exposedTurn ω ∅ e.val.val
    simp [h, exposedTurn, scatter, hx]
  · change V.exposedTurn ω core (V.exposedTurn ω ∅ e.val.val) = V.exposedTurn ω ∅ e.val.val
    simp [h, exposedTurn]

/-- Apply the actual hidden pairing at a jump's departure vertex.
A terminal is fixed because it has no local continuation. -/
noncomputable def corePartner (e : V.Jump ω core) : V.Jump ω core :=
  ⟨(V.alternating ω ∅).turn e.val, V.paired_fixed ω core e⟩

@[simp] theorem corePartner_corePartner (e : V.Jump ω core) :
    V.corePartner ω core (V.corePartner ω core e) = e :=
  Subtype.ext ((V.alternating ω ∅).turn_involutive e.val)

theorem tail_corePartner (e : V.Jump ω core) :
    V.activeTail ω core (V.corePartner ω core e) = V.activeTail ω core e := by
  classical
  apply V.activeTail_eq_of_tail_eq
  change V.endpoint (V.exposedTurn ω ∅ e.val.val) = V.endpoint e.val.val
  cases e.val.val <;> simp [exposedTurn, scatter, endpoint]

private theorem forward_corePartner (s : V.PathSigns ω) (e : V.Jump ω core)
    {x : V.Interior ω core} (hx : V.activeTail ω core e = .inl x) :
    (V.orientationFromSigns ω core s).forward (V.corePartner ω core e) =
      !(V.orientationFromSigns ω core s).forward e := by
  have hsite : ∃ a : V.PortAt, e.val.val = .inl a := by
    rcases h : e.val.val with a | t
    · exact ⟨a, rfl⟩
    · have he := V.terminalJump_unique ω core t e h
      rw [he, V.activeTail_terminalJump] at hx
      cases hx
  obtain ⟨a, ha⟩ := hsite
  have he : e.val = (⟨.inl a, ha ▸ e.val.property⟩ : V.ActiveDart ω) := Subtype.ext ha
  change s.forward (V.pathEntry ω ((V.alternating ω ∅).turn e.val)) =
    !s.forward (V.pathEntry ω e.val)
  rw [he, V.pathEntry_scatter_site, s.opposite_forward]

/-- At an interior vertex, the physical pairing bijects departures with
arrivals when the complete terminal paths are oriented. -/
noncomputable def outgoingIncomingEquiv (s : V.PathSigns ω) (x : V.Interior ω core) :
    {e : V.Arrow ω core (V.orientationFromSigns ω core s) //
      V.activeTail ω core e.val = .inl x} ≃
    {e : V.Arrow ω core (V.orientationFromSigns ω core s) //
      V.activeTail ω core (V.reverseJump ω core e.val) = .inl x} where
  toFun e :=
    ⟨⟨V.reverseJump ω core (V.corePartner ω core e.val.val), by
      rw [(V.orientationFromSigns ω core s).reverse_forward, V.forward_corePartner ω core s _ e.property,
        e.val.property]
      rfl⟩, by rw [V.reverseJump_reverseJump, V.tail_corePartner, e.property]⟩
  invFun e :=
    ⟨⟨V.corePartner ω core (V.reverseJump ω core e.val.val), by
      rw [V.forward_corePartner ω core s _ e.property,
        (V.orientationFromSigns ω core s).reverse_forward, e.val.property]
      rfl⟩, by rw [V.tail_corePartner, e.property]⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [V.reverseJump_reverseJump, V.corePartner_corePartner]
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [V.corePartner_corePartner, V.reverseJump_reverseJump]

private theorem sum_indicator_eq [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ e : α, if p e then (1 : ℝ) else 0) = (Finset.univ.filter p).card := by
  rw [← Finset.sum_filter (s := Finset.univ) p (fun _ => (1 : ℝ))]
  simp

theorem orientationFromSigns_balanced (s : V.PathSigns ω) :
    (V.directed ω core (V.orientationFromSigns ω core s)).Balanced := by
  classical
  intro x
  let O := V.orientationFromSigns ω core s
  let G := V.directed ω core O
  have heq := Fintype.card_congr (V.outgoingIncomingEquiv ω core s x)
  change G.outDegree x = G.inDegree x
  unfold DirectedNetwork.outDegree DirectedNetwork.inDegree
    DirectedNetwork.outFlux DirectedNetwork.inFlux
  calc
    _ = ((Finset.univ.filter (fun e => G.tail e = .inl x)).card : ℝ) := by
      refine Eq.trans ?_ (sum_indicator_eq (fun e => G.tail e = .inl x))
      exact Finset.sum_congr rfl fun e _ => by by_cases h : G.tail e = .inl x <;> simp [h]
    _ = ((Finset.univ.filter (fun e => G.head e = .inl x)).card : ℝ) := by
      exact_mod_cast (Fintype.card_subtype _).symm.trans (heq.trans (Fintype.card_subtype _))
    _ = _ := by
      refine Eq.trans (sum_indicator_eq (fun e => G.head e = .inl x)).symm ?_
      exact Finset.sum_congr rfl fun e _ => by by_cases h : G.head e = .inl x <;> simp [h]

private theorem local_port_of_activeTail (e : V.Jump ω core) (x : V.Interior ω core)
    (hx : V.activeTail ω core e = .inl x) : ∃ p : Port d, e.val.val = .inl (x.val, p) := by
  cases he : e.val.val with
  | inl a =>
    have hh : V.tail ω core e = .inl a.1 := by simp [tail, endpoint, he]
    have hsite : ∀ y : V.Interior ω core,
        V.activeTail ω core e = .inl y → y.val = a.1 := by
      intro y hy
      unfold activeTail at hy
      split at hy
      · rename_i z hz
        exact (congrArg Subtype.val (Sum.inl.inj hy)).symm.trans (Sum.inl.inj (hz.symm.trans hh))
      · contradiction
    exact ⟨a.2, by rw [hsite x hx]⟩
  | inr t =>
    have ht := V.terminalJump_unique ω core t e he
    rw [ht, V.activeTail_terminalJump] at hx
    cases hx

/-- In every signed realization, outgoing degree is bounded by the number
of matched port pairs at a physical site. Incoming and outgoing incidences
occupy distinct physical ports, including the two incidences of a loop. -/
theorem orientationFromSigns_outDegree_le (s : V.PathSigns ω) (x : V.Interior ω core) :
    (V.directed ω core (V.orientationFromSigns ω core s)).outDegree x ≤ d := by
  classical
  let O := V.orientationFromSigns ω core s
  let G := V.directed ω core O
  let Out := {e : V.Arrow ω core O // V.activeTail ω core e.val = .inl x}
  let In := {e : V.Arrow ω core O // V.activeTail ω core (V.reverseJump ω core e.val) = .inl x}
  let J := {e : V.Jump ω core // V.activeTail ω core e = .inl x}
  let : Fintype Out := Fintype.ofFinite _
  let : Fintype In := Fintype.ofFinite _
  let incid : Out ⊕ In → J :=
    Sum.elim (fun e => ⟨e.val.val, e.property⟩)
      (fun e => ⟨V.reverseJump ω core e.val.val, e.property⟩)
  have hi : Function.Injective incid := by
    rintro (a | a) (b | b) h
    · have hh := congrArg (fun e : J => e.val) h
      change a.val.val = b.val.val at hh
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext hh))
    · have hh := congrArg (fun e : J => O.forward e.val) h
      change O.forward a.val.val = O.forward (V.reverseJump ω core b.val.val) at hh
      rw [a.val.property, O.reverse_forward, b.val.property] at hh
      cases hh
    · have hh := congrArg (fun e : J => O.forward e.val) h
      change O.forward (V.reverseJump ω core a.val.val) = O.forward b.val.val at hh
      rw [O.reverse_forward, a.val.property, b.val.property] at hh
      cases hh
    · have hh := congrArg (fun e : J => V.reverseJump ω core e.val) h
      change V.reverseJump ω core (V.reverseJump ω core a.val.val) =
        V.reverseJump ω core (V.reverseJump ω core b.val.val) at hh
      simp only [V.reverseJump_reverseJump] at hh
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext hh))
  let port (e : J) : Port d := (V.local_port_of_activeTail ω core e.val x e.property).choose
  have hp (e : J) : e.val.val.val = .inl (x.val, port e) :=
    (V.local_port_of_activeTail ω core e.val x e.property).choose_spec
  have hpi : Function.Injective port := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (Subtype.ext ((hp a).trans (hab ▸ (hp b).symm))))
  have h := Fintype.card_le_of_injective (port ∘ incid) (hpi.comp hi)
  have heq : Fintype.card Out = Fintype.card In :=
    Fintype.card_congr (V.outgoingIncomingEquiv ω core s x)
  have hc : Fintype.card (Port d) = d * 2 := by simp [Port]
  rw [Fintype.card_sum, ← heq, hc] at h
  have hd : Fintype.card Out ≤ d := by omega
  change G.outDegree x ≤ (d : ℝ)
  have hcard : G.outDegree x = (Fintype.card Out : ℝ) := by
    unfold DirectedNetwork.outDegree DirectedNetwork.outFlux
    trans ((Finset.univ.filter (fun e : V.Arrow ω core O =>
      V.activeTail ω core e.val = .inl x)).card : ℝ)
    · refine Eq.trans ?_ (sum_indicator_eq _)
      exact Finset.sum_congr rfl fun e _ => by
        by_cases h : V.activeTail ω core e.val = .inl x <;> simp [G, directed, h]
    · rw [← Nat.card_eq_fintype_card]
      exact_mod_cast (Nat.card_eq_fintype_card.trans (Fintype.card_subtype _)).symm
  rw [hcard]
  exact_mod_cast hd

end LorentzMirror.Moments.CutVolume
