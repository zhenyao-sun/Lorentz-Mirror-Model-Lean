import LorentzMirror.Homogenization.SharedWalkCoins
import LorentzMirror.Moments.WalkMartingale

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

/-- The unique physical start dart of an oriented first-return arrow. -/
def physicalArrowName (e : V.Arrow ω core O) : PhysicalDart d :=
  finiteDartName V e.val.val.val

/-- The actual opposite dart of the first-return arrow, including the
particular terminal label at a cut. -/
noncomputable def physicalArrowEnd (e : V.Arrow ω core O) : PhysicalDart d :=
  finiteDartName V (V.reverseJump ω core e.val).val.val

theorem physicalArrowName_injective : Function.Injective (physicalArrowName V ω core O) := by
  intro a b h
  exact Subtype.ext (Subtype.ext (Subtype.ext (finiteDartName_injective V h)))

theorem physicalArrowName_tail_site (e : V.Arrow ω core O) (x : V.Interior ω core) :
    (V.directed ω core O).tail e = .inl x ↔
      ∃ p, physicalArrowName V ω core O e = .inl (x.val.val, p) := by
  classical
  change V.activeTail ω core e.val = _ ↔ _
  cases he : e.val.val.val with
  | inr t =>
    have ht := (V.activeTail_eq_inr_iff ω core e.val t).mpr (V.terminalJump_unique ω core t e.val he)
    simp [ht, physicalArrowName, he, finiteDartName]
  | inl a =>
    have ht : V.tail ω core e.val = .inl a.1 := by
      simp [CutVolume.tail, CutVolume.endpoint, he]
    let y : V.Interior ω core := ⟨a.1,⟨e.val,ht⟩⟩
    have ht' : V.activeTail ω core e.val = .inl y := by
      unfold CutVolume.activeTail
      split
      · rename_i b hb
        exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (hb.symm.trans ht)))
      · rename_i t ht'
        exact (Sum.inr_ne_inl (ht'.symm.trans ht)).elim
    rw [ht']
    simp only [physicalArrowName, he, finiteDartName, Sum.map_inl, CutVolume.PortAt.state,
      Sum.inl.injEq, Prod.mk.injEq]
    constructor
    · intro ha
      exact ⟨a.2, congrArg (fun y : V.Interior ω core => y.val.val) ha, rfl⟩
    · rintro ⟨p, hp, _⟩
      exact Subtype.ext (Subtype.ext hp)

/-- The actual outgoing ports of the retained first-return network,
described by the original lattice coordinates and port labels. -/
noncomputable def physicalOutgoingPorts (x : Site d) : Finset (Port d) :=
  Finset.univ.filter fun p => ∃ e : V.Arrow ω core O,
    physicalArrowName V ω core O e = .inl (x,p)

theorem mem_physicalOutgoingPorts_iff (x : Site d) (p : Port d) :
    p ∈ physicalOutgoingPorts V ω core O x ↔
      ∃ e : V.Arrow ω core O, physicalArrowName V ω core O e = .inl (x,p) := by
  classical
  simp only [physicalOutgoingPorts, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Reindex the outgoing physical edges at one site by its actual ports.
In particular parallel endpoint pairs remain distinct. -/
noncomputable def physicalOutgoingEquiv (x : V.Interior ω core) :
    {e : V.Arrow ω core O // (V.directed ω core O).tail e = .inl x} ≃
      {p : Port d // p ∈ physicalOutgoingPorts V ω core O x.val.val} := by
  let port (e : {e : V.Arrow ω core O // (V.directed ω core O).tail e = .inl x}) :=
    Classical.choose ((physicalArrowName_tail_site V ω core O e.val x).1 e.property)
  have spec (e : {e : V.Arrow ω core O // (V.directed ω core O).tail e = .inl x}) :
      physicalArrowName V ω core O e.val = .inl (x.val.val, port e) :=
    Classical.choose_spec ((physicalArrowName_tail_site V ω core O e.val x).1 e.property)
  refine Equiv.ofBijective (fun e => ⟨port e, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,e.val,spec e⟩⟩) ⟨?_,?_⟩
  · intro a b h
    apply Subtype.ext
    apply physicalArrowName_injective V ω core O
    have hp : port a = port b := congrArg Subtype.val h
    rw [spec a, spec b, hp]
  · intro p
    obtain ⟨e,he⟩ := (Finset.mem_filter.mp p.property).2
    let a : {e : V.Arrow ω core O // (V.directed ω core O).tail e = .inl x} :=
      ⟨e, (physicalArrowName_tail_site V ω core O e x).2 ⟨p.val,he⟩⟩
    refine ⟨a, Subtype.ext ?_⟩
    exact congrArg (Prod.snd : State d → Port d) (Sum.inl.inj ((spec a).symm.trans he))

/-- The common physical chart of the finite network. Its route readout
uses the actual opposite dart of the unique named departing arrow. -/
noncomputable def physicalPortWalkChart : PortWalkChart d where
  outgoing := physicalOutgoingPorts V ω core O
  jumpEnd a := if h : ∃ e : V.Arrow ω core O, physicalArrowName V ω core O e = .inl a then
    physicalArrowEnd V ω core O (Classical.choose h) else .inl a

theorem physicalPortWalkChart_jumpEnd (e : V.Arrow ω core O) (a : State d)
    (h : physicalArrowName V ω core O e = .inl a) :
    (physicalPortWalkChart V ω core O).jumpEnd a = physicalArrowEnd V ω core O e := by
  have he : ∃ f : V.Arrow ω core O, physicalArrowName V ω core O f = .inl a := ⟨e,h⟩
  change (if h : ∃ f : V.Arrow ω core O, physicalArrowName V ω core O f = .inl a then
    physicalArrowEnd V ω core O (Classical.choose h) else .inl a) = _
  rw [dite_eq_left he]
  exact congrArg (physicalArrowEnd V ω core O)
    (physicalArrowName_injective V ω core O ((Classical.choose_spec he).trans h.symm))

/-- Under a single uniform common coin, each outgoing physical arrow
has its exact finite outgoing-choice weight. -/
theorem physicalPortCoin_choice_weight (x : V.Interior ω core) (e : V.Arrow ω core O) (p : Port d)
    (h : physicalArrowName V ω core O e = .inl (x.val.val,p)) :
    (Nat.card {u : PortCoin d //
      selectPhysicalPort (physicalOutgoingPorts V ω core O x.val.val) u = some p} : ℝ) /
        ((2 * d).factorial : ℝ) =
      (V.directed ω core O).outgoingChoiceWeight (.some x) (.some e) := by
  classical
  let G := V.directed ω core O
  let S := physicalOutgoingPorts V ω core O x.val.val
  have hp : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,h⟩
  have htail : G.tail e = .inl x := (physicalArrowName_tail_site V ω core O e x).mpr ⟨p,h⟩
  have hc : G.outDegree x = S.card := by
    unfold DirectedNetwork.outDegree DirectedNetwork.outFlux
    let T := Finset.univ.filter (fun e : V.Arrow ω core O => G.tail e = .inl x)
    trans (T.card : ℝ)
    · refine Eq.trans ?_ (Finset.sum_boole (fun e => G.tail e = .inl x) Finset.univ)
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hs : G.tail e = .inl x <;> simp [hs]
    · have he := Fintype.card_congr (physicalOutgoingEquiv V ω core O x)
      have hleft : Fintype.card {e : V.Arrow ω core O // G.tail e = .inl x} = T.card :=
        Fintype.card_subtype _
      exact_mod_cast hleft.symm.trans (he.trans (Fintype.card_coe S))
  rw [selectPhysicalPort_probability S p hp]
  change _ = G.outgoingChoiceWeight (some x) (some e)
  rw [DirectedNetwork.outgoingChoiceWeight, ite_eq_left htail, hc]

end LorentzMirror.Homogenization
