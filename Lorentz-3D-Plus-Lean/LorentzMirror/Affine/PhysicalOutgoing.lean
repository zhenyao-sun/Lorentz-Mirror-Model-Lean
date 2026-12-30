import LorentzMirror.Affine.DepthComparison
import LorentzMirror.Affine.ExteriorJumpWitness

open scoped Classical

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

local notation "G" => V.directed ω core O

/-- A live physical port with forward direction at a given retained site.
Each port is kept as a separate occurrence even if its jump returns to
the same site as a different port. -/
abbrev OutPort (x : V.Interior ω core) (hx : x.val.val ∈ core) :=
  {p : Port d // ∃ h : V.Active ω (.inl (x.val,p)),
    O.forward (Raw.coreJumpAt core (x.val,p) hx h) = true}

private theorem activeTail_of_inl (e : V.Jump ω core) {x : V.Interior ω core}
    (h : V.tail ω core e = .inl x.val) : V.activeTail ω core e = .inl x := by
  unfold Moments.CutVolume.activeTail
  split
  · rename_i y he
    rw [h] at he
    exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he).symm)
  · rename_i y he
    rw [h] at he
    cases he

/-- The oriented outgoing list is exactly the list of active outgoing
ports at a retained site. This supplies exhaustiveness of the physical
local transition used in the window comparison. -/
noncomputable def outPortEquiv (x : V.Interior ω core) (hx : x.val.val ∈ core) :
    OutPort V ω core O x hx ≃ Outgoing (G) x := by
  let arrow (p : OutPort V ω core O x hx) : V.Arrow ω core O :=
    ⟨Raw.coreJumpAt core (x.val,p.val) hx p.property.choose, p.property.choose_spec⟩
  let f (p : OutPort V ω core O x hx) : Outgoing (G) x :=
    ⟨arrow p,activeTail_of_inl V ω core (arrow p).val rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro p q h
    have h' : Sum.inl (α := V.PortAt) (β := V.Terminal) (x.val,p.val) = .inl (x.val,q.val) :=
      congrArg (fun e : Outgoing (G) x => e.val.val.val.val) h
    exact Subtype.ext (congrArg Prod.snd (Sum.inl.inj h'))
  · intro e
    have ht := e.property
    change V.activeTail ω core e.val.val = .inl x at ht
    cases hz : e.val.val.val.val with
    | inr t =>
      rw [V.terminalJump_unique ω core t e.val.val hz,V.activeTail_terminalJump] at ht
      cases ht
    | inl a =>
      have hc : V.tail ω core e.val.val = .inl a.1 := congrArg V.endpoint hz
      have hsite : a.1 = x.val := by
        unfold Moments.CutVolume.activeTail at ht
        split at ht
        · rename_i y hy
          rw [hc] at hy
          exact (Sum.inl.inj hy).trans (congrArg Subtype.val (Sum.inl.inj ht))
        · cases ht
      have ha : a = (x.val,a.2) := Prod.ext hsite rfl
      have hact : V.Active ω (.inl (x.val,a.2)) := by
        rw [← ha,← hz]
        exact e.val.val.val.property
      have he : Raw.coreJumpAt core (x.val,a.2) hx hact = e.val.val := by
        apply Subtype.ext
        apply Subtype.ext
        exact (congrArg Sum.inl ha.symm).trans hz.symm
      let p : OutPort V ω core O x hx := ⟨a.2,hact,he ▸ e.val.property⟩
      refine ⟨p,Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext ?_)))⟩
      change Sum.inl (x.val,a.2) = e.val.val.val.val
      rw [← ha,hz]

/-- For an oriented ideal port matching, the full outgoing trace checks
can be supplied in physical port order. -/
theorem depthAgrees_of_portMatching {J U F : Type*} [Fintype F] (H : DirectedNetwork J U F)
    (a : V.Arrow ω core O → ℝ) (b : F → ℝ) (R : V.Interior ω core → J → Prop)
    (x : V.Interior ω core) (hx : x.val.val ∈ core) (y : J)
    (port : OutPort V ω core O x hx ≃ Outgoing H y)
    (hr : ∀ p : OutPort V ω core O x hx,
      let e := outPortEquiv V ω core O x hx p
      let f := port p
      a e.val = b f.val ∧
        ((∃ x' y', (G).head e.val = .inl x' ∧ H.head f.val = .inl y' ∧ R x' y') ∨
         (∃ t u, (G).head e.val = .inr t ∧ H.head f.val = .inr u))) :
    DepthAgrees (G) H a b R x y := by
  let E := outPortEquiv V ω core O x hx
  refine ⟨E.symm.trans port,fun e => ?_⟩
  simpa only [E,Equiv.trans_apply,Equiv.apply_symm_apply] using hr (E.symm e)

end LorentzMirror.Affine.CutVolume
