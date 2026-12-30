module

public import Lorentz.Transport.ContactFourPorts
public import Lorentz.Transport.ContactArcStar

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

noncomputable def commonOutputDart (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing) :
    Incidence (ContactCommonWire ω x hx hopen) ↪ Incidence (Wires inside active (switch ω x p)) :=
  (contactCommonWireOutput ω x hx hnot hopen p).prodMap (Function.Embedding.refl Bool)

noncomputable def affectedOutputDart (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing)
    (d e : Direction) (i : Incidence (Fin 2)) : Incidence (Wires inside active (switch ω x p)) :=
  let j := contactOutputPort ω x hx hopen p (if i.1 = 0 then d else e)
  if i.2 then Exterior.reverseDart j else j

theorem affectedOutputDart_wire (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing)
    (d e : Direction) (i : Incidence (Fin 2)) :
    (affectedOutputDart ω x hx hopen p d e i).1 =
      (contactOutputPort ω x hx hopen p (if i.1 = 0 then d else e)).1 := by
  rcases i with ⟨k,s⟩
  cases s <;> simp [affectedOutputDart, Exterior.reverseDart]

theorem contactIncidence_eq_or_rev {E : Type*} (i j : Incidence E) (h : i.1 = j.1) :
    i = j ∨ i = Exterior.reverseDart j := by
  rcases i with ⟨e,a⟩
  rcases j with ⟨f,b⟩
  dsimp only at h
  subst f
  cases a <;> cases b <;> simp [Exterior.reverseDart]

private theorem incidence_rev_ne {E : Type*} (i : Incidence E) : Exterior.reverseDart i ≠ i := by
  rintro h
  have he := congrArg Prod.snd h
  rcases i with ⟨e,b⟩
  cases b <;> cases he

theorem affectedOutputDart_injective (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing)
    (d e : Direction) (hne : d ≠ e) (hsep : p.mate d ≠ e) :
    Function.Injective (affectedOutputDart ω x hx hopen p d e) := by
  intro i j he
  have hw := congrArg Prod.fst he
  rw [affectedOutputDart_wire,affectedOutputDart_wire] at hw
  have hk : i.1 = j.1 := by
    by_contra h
    have hde : (contactOutputPort ω x hx hopen p d).1 ≠ (contactOutputPort ω x hx hopen p e).1 := by
      intro hwire
      rcases (contactOutputPort_sameWire_iff ω x hx hnot hopen p d e).mp hwire with hh | hh
      · exact hne hh
      · exact hsep (by simpa using congrArg p.mate hh)
    have hj : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases hj i.1 with hi | hi <;> rcases hj j.1 with hj | hj
    · exact h (hi.trans hj.symm)
    · simp [hi,hj] at hw
      exact hde hw
    · simp [hi,hj] at hw
      exact hde hw.symm
    · exact h (hi.trans hj.symm)
  rcases i with ⟨ki,si⟩
  rcases j with ⟨kj,sj⟩
  change ki = kj at hk
  subst kj
  cases si <;> cases sj
  · rfl
  · exact (incidence_rev_ne _ he.symm).elim
  · exact (incidence_rev_ne _ he).elim
  · rfl

/-- Every ordinary incidence of a switched graph has exactly one name:
one unchanged oriented wire, or one of the four named changed ends. -/
noncomputable def contactIncidenceSplit (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing)
    (d e : Direction) (hne : d ≠ e) (hsep : p.mate d ≠ e) :
    (Incidence (ContactCommonWire ω x hx hopen) ⊕ Incidence (Fin 2)) ≃
      Incidence (Wires inside active (switch ω x p)) := by
  let f := commonOutputDart ω x hx hnot hopen p
  let g := affectedOutputDart ω x hx hopen p d e
  let W := contactAffectedWires ω x hx hopen p
  have hf (a : Incidence (ContactCommonWire ω x hx hopen)) : (f a).1 ∉ W := by
    have hmem : (f a).1 ∈ Finset.univ.map (contactCommonWireOutput ω x hx hnot hopen p) :=
      Finset.mem_map.mpr ⟨a.1,Finset.mem_univ _,rfl⟩
    rw [contactCommonWireOutput_range] at hmem
    exact (Finset.mem_sdiff.mp hmem).2
  have hg (a : Incidence (Fin 2)) : (g a).1 ∈ W := by
    rw [show (g a).1 = _ from affectedOutputDart_wire ω x hx hopen p d e a]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  apply Equiv.ofBijective (Sum.elim f g)
  constructor
  · intro a b he
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (f.injective he)
    · exact (hf a ((congrArg Prod.fst he).symm ▸ hg b)).elim
    · exact (hf b ((congrArg Prod.fst he) ▸ hg a)).elim
    · exact congrArg Sum.inr (affectedOutputDart_injective ω x hx hnot hopen p d e hne hsep he)
  · intro i
    by_cases hi : i.1 ∈ W
    · have hW := contactAffectedWires_eq_pair ω x hx hnot hopen p d e hne hsep
      change i.1 ∈ contactAffectedWires ω x hx hopen p at hi
      rw [hW,Finset.mem_insert,Finset.mem_singleton] at hi
      have hit : ∃ k : Fin 2, i.1 = (g (k,false)).1 := by
        rcases hi with h | h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
      obtain ⟨k,hk⟩ := hit
      rcases contactIncidence_eq_or_rev i (g (k,false)) hk with h | h
      · exact ⟨.inr (k,false),h.symm⟩
      · exact ⟨.inr (k,true),h.symm⟩
    · have hmem : i.1 ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
      rw [show W = contactAffectedWires ω x hx hopen p from rfl, ← contactCommonWireOutput_range ω x hx hnot hopen p] at hmem
      obtain ⟨e,_,he⟩ := Finset.mem_map.mp hmem
      change (contactCommonWireOutput ω x hx hnot hopen p e) = i.1 at he
      refine ⟨.inl (e,i.2),?_⟩
      change (contactCommonWireOutput ω x hx hnot hopen p e,i.2) = i
      exact Prod.ext he rfl

theorem contactIncidenceSplit_common (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing)
    (d e : Direction) (hne : d ≠ e) (hsep : p.mate d ≠ e)
    (a : Incidence (ContactCommonWire ω x hx hopen)) :
    (contactIncidenceSplit ω x hx hnot hopen p d e hne hsep) (.inl a) =
      commonOutputDart ω x hx hnot hopen p a := rfl

theorem contactIncidenceSplit_affected (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing)
    (d e : Direction) (hne : d ≠ e) (hsep : p.mate d ≠ e)
    (a : Incidence (Fin 2)) :
    (contactIncidenceSplit ω x hx hnot hopen p d e hne hsep) (.inr a) =
      affectedOutputDart ω x hx hopen p d e a := rfl

end Lorentz.Transport
