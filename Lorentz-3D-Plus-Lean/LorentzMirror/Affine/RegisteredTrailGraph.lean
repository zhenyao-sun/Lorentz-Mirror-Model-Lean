import LorentzMirror.Affine.TrailExhaustion

namespace LorentzMirror.Affine.Raw

open Moments Affine.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (window : Finset (Site d))

local notation "J" => V.Jump ω window
local notation "rev" => V.reverseJump ω window
local notation "step" => WindowSuccessor V ω window

/-- Matching-only continuation on the registered forest ports. Its definition
does not use any exterior matching, terminals or physical path coins. -/
def registeredSuccessor (registered : V.PortAt → V.PortAt → Prop) (a c : V.PortAt) : Prop :=
  ∃ b, registered a b ∧ V.scatter ω (.inl b) = .inl c

theorem opposite_eq_of_erasedRoute {j : J} {a b : V.PortAt} (ha : j.val.val = .inl a)
    (h : ErasedRoute V ω window a b) : (rev j).val.val = .inl b := by
  obtain ⟨e, he, hb⟩ := h
  have active : V.Active ω e.val := (he.trans ha.symm).symm ▸ j.val.property
  obtain ⟨k, hk, _, hrev, _⟩ := activeJump_of_erasedTrace V ω window e active
  have heq : k = j := Subtype.ext (Subtype.ext (hk.trans (he.trans ha.symm)))
  exact heq ▸ hrev.trans hb

/-- On the successful port report, restored matching transitions on the
registered forest agree in both directions with actual jump transitions. -/
theorem registeredSuccessor_iff_physical (registered : V.PortAt → V.PortAt → Prop)
    (hcert : ∀ a b, registered a b → ErasedRoute V ω window a b)
    (hreport : selectedExteriorPorts V ω window (fun a b => ¬ registered a b) = none)
    {j k : J} {a c : V.PortAt} (ha : j.val.val = .inl a) (hc : k.val.val = .inl c) :
    registeredSuccessor V ω registered a c ↔ step j k := by
  constructor
  · rintro ⟨b, hr, hs⟩
    exact ⟨b, opposite_eq_of_erasedRoute V ω window ha (hcert a b hr), hs.trans hc.symm⟩
  · intro h
    obtain ⟨b, _, hb, hs⟩ := windowSuccessor_registered V ω window ha registered hreport h
    exact ⟨b, hb, hs.trans hc⟩

def registeredPorts := {a : V.PortAt // a.1.val ∈ window}

/-- When all discovered ports are active, the successful registered
forest graph has no directed cycles after restoring the local matching.
The proof uses the physical route clock and does not assume independent
orientations at different ports of the same trail. -/
theorem registeredSuccessor_acyclic (registered : V.PortAt → V.PortAt → Prop)
    (hcert : ∀ a b, registered a b → ErasedRoute V ω window a b)
    (hreport : selectedExteriorPorts V ω window (fun a b => ¬ registered a b) = none)
    (hactive : ∀ a : registeredPorts V window, V.Active ω (.inl a.val)) :
    ∀ a : registeredPorts V window,
      ¬ Relation.TransGen (fun (a b : registeredPorts V window) =>
        registeredSuccessor V ω registered a.val b.val) a a := by
  let j (a : registeredPorts V window) : J := coreJumpAt (ω := ω) window a.val a.property (hactive a)
  have hlt {a b : registeredPorts V window} (h : registeredSuccessor V ω registered a.val b.val) :
      V.pathPhase ω (j a).val < V.pathPhase ω (j b).val :=
    windowSuccessor_phase_lt V ω window
      ((registeredSuccessor_iff_physical V ω window registered hcert hreport
        (j := j a) (k := j b) rfl rfl).mp h)
  have hchain {a b : registeredPorts V window}
      (h : Relation.TransGen (fun (a b : registeredPorts V window) =>
        registeredSuccessor V ω registered a.val b.val) a b) :
      V.pathPhase ω (j a).val < V.pathPhase ω (j b).val := by
    induction h with
    | single h => exact hlt h
    | tail _ hs ih => exact ih.trans (hlt hs)
  exact fun a h => (lt_irrefl _ (hchain h))

theorem registeredSuccessor_rightUnique (registered : V.PortAt → V.PortAt → Prop)
    (hcert : ∀ a b, registered a b → ErasedRoute V ω window a b)
    {a b c : V.PortAt} (hb : registeredSuccessor V ω registered a b)
    (hc : registeredSuccessor V ω registered a c) : b = c := by
  obtain ⟨x,hx,hbx⟩ := hb
  obtain ⟨y,hy,hcy⟩ := hc
  have he := (hcert a x hx).endpoint_unique V (hcert a y hy)
  subst y
  exact Sum.inl.inj (hbx.symm.trans hcy)

/-- Every registered departure port leads to a unique terminal-facing
dangling port in the restored forest. Only registered edges are traversed
and the endpoint is computed from the registered graph. -/
theorem registeredTrail_unique_dangling (registered : V.PortAt → V.PortAt → Prop)
    (hcert : ∀ a b, registered a b → ErasedRoute V ω window a b)
    (hreport : selectedExteriorPorts V ω window (fun a b => ¬ registered a b) = none)
    (hactive : ∀ a : registeredPorts V window, V.Active ω (.inl a.val))
    (a : registeredPorts V window) :
    ∃! b : registeredPorts V window,
      Relation.ReflTransGen (fun (x y : registeredPorts V window) =>
        registeredSuccessor V ω registered x.val y.val) a b ∧
      ∀ c, ¬ registered b.val c := by
  let Jp := registeredPorts V window
  let r (x y : Jp) := registeredSuccessor V ω registered x.val y.val
  have hex (x : Jp) (hx : ∃ c, registered x.val c) : ∃ y : Jp, r x y := by
    obtain ⟨b,hb⟩ := hx
    let y : V.PortAt := (b.1, ω b.1.val b.2)
    have hy : y.1.val ∈ window := ((hcert _ _ hb).reverse V).departure_mem_window V ω window
    exact ⟨⟨y, hy⟩, b, hb, rfl⟩
  have huniq {x y z : Jp} (hy : r x y) (hz : r x z) : y = z :=
    Subtype.ext (registeredSuccessor_rightUnique V ω window registered hcert hy hz)
  have hdang {x y : Jp} (hx : ∀ c, ¬ registered x.val c) : ¬ r x y := by
    rintro ⟨c,hc,_⟩
    exact hx c hc
  have hac (x : Jp) : ¬ Relation.TransGen r x x :=
    registeredSuccessor_acyclic V ω window registered hcert hreport hactive x
  have hb : ∃ b : Jp, Relation.ReflTransGen r a b ∧ ∀ c, ¬ registered b.val c := by
    have hWF : WellFounded (fun x y : Jp => Relation.TransGen r y x) := by
      let _ : Finite Jp := by dsimp [Jp, registeredPorts]; infer_instance
      let _ : Std.Irrefl (fun x y : Jp => Relation.TransGen r y x) := ⟨hac⟩
      exact Finite.wellFounded_of_trans_of_irrefl _
    induction a using hWF.induction with
    | h a ih =>
      by_cases h : ∃ c, registered a.val c
      · obtain ⟨y, hy⟩ := hex a h
        obtain ⟨b, hb, hr⟩ := ih y (.single hy)
        exact ⟨b, hb.head hy, hr⟩
      · push Not at h
        exact ⟨a, .refl, h⟩
  obtain ⟨b, hpath, hend⟩ := hb
  refine ⟨b, ⟨hpath, hend⟩, ?_⟩
  intro c hc
  obtain ⟨hcpath,hcend⟩ := hc
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases Relation.ReflTransGen.cases_head hcpath with h | ⟨z,hz,_⟩
    · exact h.symm
    · exact (hdang hend hz).elim
  | head hstep htail ih =>
    rcases Relation.ReflTransGen.cases_head hcpath with h | ⟨z,hz,hrest⟩
    · subst c
      exact (hdang hcend hstep).elim
    · exact ih ((huniq hstep hz).symm ▸ hrest)

/-- Reverse the direction at a registered site using its restored
matching. The site, and hence its membership in the window, stays fixed. -/
def registeredTurn (a : registeredPorts V window) : registeredPorts V window :=
  ⟨(a.val.1, ω a.val.1.val a.val.2), a.property⟩

@[simp] theorem registeredTurn_involutive (a : registeredPorts V window) :
    registeredTurn V ω window (registeredTurn V ω window a) = a := by
  apply Subtype.ext
  exact Prod.ext rfl ((ω a.val.1.val).property.1 a.val.2)

theorem registeredSuccessor_reverse (registered : V.PortAt → V.PortAt → Prop)
    (hsym : ∀ a b, registered a b → registered b a)
    {a b : registeredPorts V window}
    (h : registeredSuccessor V ω registered a.val b.val) :
    registeredSuccessor V ω registered (registeredTurn V ω window b).val
      (registeredTurn V ω window a).val := by
  obtain ⟨c, hc, hb⟩ := h
  have he : (registeredTurn V ω window b).val = c := by
    apply Sum.inl.inj (β := V.Terminal)
    change V.scatter ω (.inl b.val) = .inl c
    rw [← hb, V.scatter_involutive]
  refine ⟨a.val, he.symm ▸ hsym a.val c hc, rfl⟩

theorem registeredTrail_reverse (registered : V.PortAt → V.PortAt → Prop)
    (hsym : ∀ a b, registered a b → registered b a)
    {a b : registeredPorts V window}
    (h : Relation.ReflTransGen (fun (x y : registeredPorts V window) =>
      registeredSuccessor V ω registered x.val y.val) a b) :
    Relation.ReflTransGen (fun (x y : registeredPorts V window) =>
      registeredSuccessor V ω registered x.val y.val)
      (registeredTurn V ω window b) (registeredTurn V ω window a) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.head (registeredSuccessor_reverse V ω window registered hsym hstep)

/-- Exhaust the actual registered graph in both directions, starting at
any departure port. The two dangling incidences are determined by this
graph and the restored matching. -/
theorem registeredTrail_both_dangling (registered : V.PortAt → V.PortAt → Prop)
    (hsym : ∀ a b, registered a b → registered b a)
    (hcert : ∀ a b, registered a b → ErasedRoute V ω window a b)
    (hreport : selectedExteriorPorts V ω window (fun a b => ¬ registered a b) = none)
    (hactive : ∀ a : registeredPorts V window, V.Active ω (.inl a.val))
    (a : registeredPorts V window) :
    let r (x y : registeredPorts V window) := registeredSuccessor V ω registered x.val y.val
    ∃ l rgt : registeredPorts V window, (∀ c, ¬ registered l.val c) ∧ (∀ c, ¬ registered rgt.val c) ∧
      Relation.ReflTransGen r (registeredTurn V ω window l) a ∧ Relation.ReflTransGen r a rgt := by
  intro r
  obtain ⟨rgt, ⟨hr, hrt⟩, _⟩ :=
    registeredTrail_unique_dangling V ω window registered hcert hreport hactive a
  obtain ⟨l, ⟨hl, hlt⟩, _⟩ := registeredTrail_unique_dangling V ω window registered hcert hreport
    hactive (registeredTurn V ω window a)
  have hstart := registeredTrail_reverse V ω window registered hsym hl
  rw [registeredTurn_involutive] at hstart
  exact ⟨l, rgt, hlt, hrt, hstart, hr⟩

/-- Restore the exact physical trail for each port of the successful
registered forest. Both exterior terminal witnesses are obtained from the
port report, and all steps between them are the registered local steps. -/
theorem registeredTrail_is_physical (registered : V.PortAt → V.PortAt → Prop)
    (hsym : ∀ a b, registered a b → registered b a)
    (hcert : ∀ a b, registered a b → ErasedRoute V ω window a b)
    (hreport : selectedExteriorPorts V ω window (fun a b => ¬ registered a b) = none)
    (hactive : ∀ a : registeredPorts V window, V.Active ω (.inl a.val))
    (a : registeredPorts V window) :
    let j := coreJumpAt (ω := ω) window a.val a.property (hactive a)
    ∃ (l r : registeredPorts V window) (P : PhysicalTrail V ω window),
      P.left.val.val = .inl l.val ∧ P.right.val.val = .inl r.val ∧
      Relation.ReflTransGen step (rev P.left) j ∧ Relation.ReflTransGen step j P.right := by
  intro j
  let Jp (x : registeredPorts V window) : J :=
    coreJumpAt (ω := ω) window x.val x.property (hactive x)
  have hlift {x y : registeredPorts V window}
      (h : Relation.ReflTransGen (fun (x y : registeredPorts V window) =>
        registeredSuccessor V ω registered x.val y.val) x y) :
      Relation.ReflTransGen step (Jp x) (Jp y) := by
    induction h with
    | refl => exact .refl
    | tail _ hs ih =>
      exact ih.tail ((registeredSuccessor_iff_physical V ω window registered hcert hreport rfl rfl).mp hs)
  obtain ⟨l, r, hleft, hright, hl, hr⟩ :=
    registeredTrail_both_dangling V ω window registered hsym hcert hreport hactive a
  have hentry : step (rev (Jp l)) (Jp (registeredTurn V ω window l)) :=
    ⟨l.val, by rw [V.reverseJump_reverseJump]; rfl, rfl⟩
  have hallL : Relation.ReflTransGen step (rev (Jp l)) (Jp a) :=
    (hlift hl).head hentry
  have hallR := hlift hr
  let P := physicalTrail_of_port_report V ω window (Jp l) (Jp r) l.val r.val rfl rfl
    (hallL.trans hallR) (fun a b => ¬registered a b) hleft hright hreport
  exact ⟨l, r, P, rfl, rfl, hallL, hallR⟩

end LorentzMirror.Affine.Raw
