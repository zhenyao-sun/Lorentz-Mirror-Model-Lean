import LorentzMirror.Homogenization.NamedReturnReversal
import LorentzMirror.Homogenization.WeakCurrentLimit

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

abbrev NamedCurrentVertex (d : ℕ) := Site d ⊕ State d

/-- The true physical source or sink half remains a separate vertex;
only the site-end ports are joined at a retained vertex. -/
def namedCurrentVertex : PhysicalDart d → NamedCurrentVertex d :=
  Sum.elim (Sum.inl ∘ Prod.fst) Sum.inr

abbrev NamedCurrentArrow (ω : Environment d) (c : PhysicalBond d → Bool)
    (K : Set (Site d)) (forward : PhysicalDart d → Prop) :=
  {a : PhysicalDart d // forward a ∧
    (∀ t, a = .inr t → c (physicalBond t) = true) ∧
    namedTurn ω K a = a ∧ ∃ n b, namedReturn ω c K a = some (n,b)}

section Network

variable (ω : Environment d) (c : PhysicalBond d → Bool) (K : Set (Site d))
  (forward : PhysicalDart d → Prop)

local notation "E" => NamedCurrentArrow ω c K forward

noncomputable def namedCurrentHead (e : E) : PhysicalDart d :=
  e.property.2.2.2.choose_spec.choose

private theorem namedCurrentHead_spec (e : E) : ∃ n,
    namedReturn ω c K e.val = some (n, namedCurrentHead ω c K forward e) :=
  ⟨e.property.2.2.2.choose, e.property.2.2.2.choose_spec.choose_spec⟩

theorem namedCurrentHead_injective : Function.Injective (namedCurrentHead ω c K forward) := by
  intro e f h
  obtain ⟨m,hm⟩ := namedCurrentHead_spec ω c K forward e
  obtain ⟨n,hn⟩ := namedCurrentHead_spec ω c K forward f
  have he := namedReturn_reverse ω c K e.val _ m e.property.2.1 e.property.2.2.1 hm
  have hf := namedReturn_reverse ω c K f.val _ n f.property.2.1 f.property.2.2.1 hn
  rw [h,hf] at he
  exact Subtype.ext (congrArg Prod.snd (Option.some.inj he)).symm

private theorem finite_namedCurrentVertex_fibre (v : NamedCurrentVertex d) :
    {a : PhysicalDart d | namedCurrentVertex a = v}.Finite := by
  cases v with
  | inl x =>
    apply (Set.finite_range (fun p : Port d => (Sum.inl (x,p) : PhysicalDart d))).subset
    intro a h
    cases a with
    | inl q =>
      have hx : q.1 = x := Sum.inl.inj h
      exact ⟨q.2, congrArg (fun y => Sum.inl (y,q.2)) hx.symm⟩
    | inr t => exact (Sum.inr_ne_inl h).elim
  | inr t =>
    apply (Set.finite_singleton (Sum.inr t : PhysicalDart d)).subset
    intro a h
    cases a with
    | inl q => exact (Sum.inl_ne_inr h).elim
    | inr q =>
      change Sum.inr q = Sum.inr t at h
      exact Set.mem_singleton_iff.mpr (congrArg Sum.inr (Sum.inr.inj h))

/-- The physical infinite named arrows have finite stars. At a
core site the incoming star is indexed by the reversed port and the
outgoing star by the original port, even with parallel arrows. -/
noncomputable def namedCurrentNetwork : LocallyFiniteArrows (NamedCurrentVertex d) E := by
  let tail (e : E) := namedCurrentVertex e.val
  let head (e : E) := namedCurrentVertex (namedCurrentHead ω c K forward e)
  have hout (v : NamedCurrentVertex d) : {e : E | tail e = v}.Finite :=
    (finite_namedCurrentVertex_fibre v).preimage
      (Subtype.val_injective.injOn : Set.InjOn Subtype.val _)
  have hin (v : NamedCurrentVertex d) : {e : E | head e = v}.Finite :=
    (finite_namedCurrentVertex_fibre v).preimage
      (namedCurrentHead_injective ω c K forward).injOn
  exact ⟨tail, head, fun v => (hout v).toFinset, fun v => (hin v).toFinset,
    fun _ _ => Set.Finite.mem_toFinset _, fun _ _ => Set.Finite.mem_toFinset _⟩

/-- Discrete weak flux on the actual named infinite arrows, tested by
any finitely supported potential vanishing on all terminal halves. -/
theorem namedCurrentNetwork_weak (J : E → ℝ) (S : Finset (Site d)) (t : Site d → ℝ)
    (ht : ∀ x, x ∉ S → t x = 0) :
    let G := namedCurrentNetwork ω c K forward
    let test : NamedCurrentVertex d → ℝ := Sum.elim t (fun _ => 0)
    (∑ x ∈ S, G.currentDivergence J (.inl x) * t x) =
      ∑ e ∈ (S.map ⟨Sum.inl, Sum.inl_injective⟩).biUnion
        (fun x => G.inArrows x ∪ G.outArrows x), J e * (test (G.head e) - test (G.tail e)) := by
  let G := namedCurrentNetwork ω c K forward
  let test : NamedCurrentVertex d → ℝ := Sum.elim t (fun _ => 0)
  let S' : Finset (NamedCurrentVertex d) := S.map ⟨Sum.inl, Sum.inl_injective⟩
  have htest : ∀ v, v ∉ S' → test v = 0 := by
    intro v hv
    cases v with
    | inl x => exact ht x (fun hx => hv (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
    | inr a => rfl
  have hw := G.currentDivergence_weak J S' test htest
  rw [show S' = S.map ⟨Sum.inl, Sum.inl_injective⟩ from rfl, Finset.sum_map] at hw
  exact hw

end Network

end LorentzMirror.Homogenization
