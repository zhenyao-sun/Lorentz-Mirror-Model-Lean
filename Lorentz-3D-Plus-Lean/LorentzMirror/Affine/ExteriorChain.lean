import LorentzMirror.Affine.ExteriorReports
import Mathlib.Data.Fin.SuccPred

open MeasureTheory ProbabilityTheory Set

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} (V : CutVolume d)

abbrev VolumeSite := {x : Site d // x ∈ V.sites}

/-- An actual erased route between the specified ports. -/
def ErasedRoute (ω : Environment d) (erased : Finset (Site d)) (a b : V.PortAt) : Prop :=
  ∃ e : Affine.CutVolume.ErasedLink V ω erased,
    e.val = .inl a ∧ ((Affine.CutVolume.erasedAlternating V ω erased).opposite e).val = .inl b

theorem ErasedRoute.reverse {ω : Environment d} {erased : Finset (Site d)}
    {a b : V.PortAt} (h : ErasedRoute V ω erased a b) :
    ErasedRoute V ω erased b a := by
  obtain ⟨e, ha, hb⟩ := h
  exact ⟨(Affine.CutVolume.erasedAlternating V ω erased).opposite e, hb, by simpa using ha⟩

theorem ErasedRoute.endpoint_unique {ω : Environment d} {erased : Finset (Site d)}
    {a b c : V.PortAt} (h : ErasedRoute V ω erased a b)
    (h' : ErasedRoute V ω erased a c) : b = c := by
  obtain ⟨e, ha, hb⟩ := h
  obtain ⟨e', ha', hc⟩ := h'
  have he : e = e' := Subtype.ext (ha.trans ha'.symm)
  exact Sum.inl.inj (hb.symm.trans (he ▸ hc))

/-- A simple physical chain with one prescribed scatter per site. A
one-vertex chain represents an exterior arc between two ports at one mark. -/
structure ExteriorCircuit (ω : Environment d) (erased : Finset (Site d)) (n : ℕ) where
  sites : Fin n ↪ VolumeSite V
  enter : Fin n → Port d
  leave : Fin n → Port d
  next : Fin n → Fin n
  distinctPorts : ∀ i, leave i ≠ enter i
  route : ∀ i, ErasedRoute V ω erased (sites i, leave i) (sites (next i), enter (next i))

namespace ExteriorCircuit

variable {V} {ω : Environment d} {erased : Finset (Site d)} {n : ℕ}
variable (C : ExteriorCircuit V ω erased n)

noncomputable def forcedSites : Finset (Site d) :=
  Finset.univ.image fun i => (C.sites i).val

theorem forcedSites_card : C.forcedSites.card = n := by
  classical
  have hinj : Function.Injective (fun i => (C.sites i).val) :=
    Subtype.val_injective.comp C.sites.injective
  rw [forcedSites, Finset.card_image_of_injective _ hinj]
  simp

theorem forcedSites_erased : C.forcedSites ⊆ erased := by
  classical
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨e, he, _⟩ := C.route i
  have hs := e.property
  change V.exposedTurn ω erased e.val = e.val at hs
  rw [he] at hs
  by_contra hn
  simp [CutVolume.exposedTurn, CutVolume.scatter, hn] at hs
  exact (ω (C.sites i).val).property.2 (C.leave i) hs

noncomputable def index (x : C.forcedSites) : Fin n :=
  Classical.choose (Finset.mem_image.mp x.property)

theorem index_site (x : C.forcedSites) : (C.sites (C.index x)).val = x.val :=
  (Classical.choose_spec (Finset.mem_image.mp x.property)).2

def forcedSite (i : Fin n) : C.forcedSites :=
  ⟨(C.sites i).val, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

@[simp] theorem index_forcedSite (i : Fin n) : C.index (C.forcedSite i) = i :=
  C.sites.injective (Subtype.ext (C.index_site _))

noncomputable def link (i : Fin n) : Affine.CutVolume.ErasedLink V ω erased :=
  Classical.choose (C.route i)

theorem link_source (i : Fin n) : (C.link i).val = .inl (C.sites i, C.leave i) :=
  (Classical.choose_spec (C.route i)).1

theorem link_destination (i : Fin n) :
    ((Affine.CutVolume.erasedAlternating V ω erased).opposite (C.link i)).val =
      .inl (C.sites (C.next i), C.enter (C.next i)) :=
  (Classical.choose_spec (C.route i)).2

/-- The circuit certificate compiles into exactly one forced transition
per distinct physical mark, and closes the actual erased-route family. -/
theorem inactive_probability (outside : Finset (Site d))
    (hdisj : Disjoint C.forcedSites outside)
    (report : Set (outside → Bool × Matching d)) (hm : MeasurableSet report)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hpos : Retention.markedEnvironmentLaw d p (outside.restrict ⁻¹' report) ≠ 0)
    (hreport : ∀ z : Site d → Bool × Matching d, outside.restrict z ∈ report →
      ∀ x ∈ V.sites, x ∉ erased → (z x).2 = ω x)
    (i : Fin n) :
    let μ := cond (Retention.markedEnvironmentLaw d p) (outside.restrict ⁻¹' report)
    let marks : Set (Site d → Bool × Matching d) := {z | ∀ x : C.forcedSites, (z x).1 = true}
    (1 / (2 * (d : ℝ) - 1)) ^ n ≤
      ((cond μ marks) {z | ¬ V.Active (fun x => (z x).2) (.inl (C.sites i, C.leave i))}).toReal := by
  classical
  let links := Finset.univ.image C.link
  let entry (x : C.forcedSites) := C.enter (C.index x)
  let exit (x : C.forcedSites) := C.leave (C.index x)
  have hne (x : C.forcedSites) : exit x ≠ entry x := C.distinctPorts _
  have hsite (e : Affine.CutVolume.ErasedLink V ω erased) (he : e ∈ links) (t : V.Terminal) :
      e.val ≠ .inr t := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    simp [C.link_source]
  have hchain (e : Affine.CutVolume.ErasedLink V ω erased) (he : e ∈ links) :
      ∃ (x : C.forcedSites) (hx : x.val ∈ V.sites) (e' : Affine.CutVolume.ErasedLink V ω erased),
        e' ∈ links ∧
        ((Affine.CutVolume.erasedAlternating V ω erased).opposite e).val = .inl (⟨x.val, hx⟩, entry x) ∧
        e'.val = .inl (⟨x.val, hx⟩, exit x) := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    refine ⟨C.forcedSite (C.next j), (C.sites (C.next j)).property, C.link (C.next j),
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
    · change _ = (Sum.inl (C.sites (C.next j), C.enter (C.index (C.forcedSite (C.next j)))) : V.Dart)
      rw [C.index_forcedSite]
      exact C.link_destination j
    · change _ = (Sum.inl (C.sites (C.next j), C.leave (C.index (C.forcedSite (C.next j)))) : V.Dart)
      rw [C.index_forcedSite]
      exact C.link_source (C.next j)
  have hi : C.link i ∈ links := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hprob := Affine.CutVolume.inactive_incidence_probability_of_chain V ω erased
    C.forcedSites outside hdisj report hm hp hp1 hpos hreport entry exit hne links hsite hchain hi
  simpa [C.forcedSites_card, C.link_source] using hprob

end ExteriorCircuit

/-- The simple route between two boundary ports of an erased tree.
The initial entry and final exit are the ports of its exterior link.
Interior transitions are read from the actual erased graph. -/
structure ErasedTreePath (ω : Environment d) (erased : Finset (Site d)) (k : ℕ) where
  sites : Fin (k + 1) ↪ VolumeSite V
  enter : Fin (k + 1) → Port d
  leave : Fin (k + 1) → Port d
  distinctPorts : ∀ i, leave i ≠ enter i
  edges : ∀ i : Fin k, ErasedRoute V ω erased
    (sites i.castSucc, leave i.castSucc) (sites i.succ, enter i.succ)

namespace ErasedTreePath

variable {V} {ω : Environment d} {erased : Finset (Site d)} {k : ℕ}
variable (P : ErasedTreePath V ω erased k)

/-- Close the physical tree path by the selected exterior return link.
This works for a same-vertex return by taking zero internal edges. -/
def close (h : ErasedRoute V ω erased (P.sites (Fin.last k), P.leave (Fin.last k))
    (P.sites 0, P.enter 0)) : ExteriorCircuit V ω erased (k + 1) where
  sites := P.sites
  enter := P.enter
  leave := P.leave
  next i := if hi : i.val < k then (⟨i.val, hi⟩ : Fin k).succ else 0
  distinctPorts := P.distinctPorts
  route i := by
    split
    · rename_i hi
      let j : Fin k := ⟨i.val, hi⟩
      have he : j.castSucc = i := Fin.ext rfl
      simpa only [he] using P.edges j
    · rename_i hi
      have he : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
      simpa only [he] using h

end ErasedTreePath

/-- A return from one erased port to a different port of the same
physical vertex has an exact one-pair certificate. -/
def singleSiteCircuit {ω : Environment d} {erased : Finset (Site d)}
    {site : VolumeSite V} {a b : Port d} (hne : b ≠ a)
    (h : ErasedRoute V ω erased (site, b) (site, a)) : ExteriorCircuit V ω erased 1 where
  sites := ⟨fun _ => site, fun _ _ _ => Subsingleton.elim _ _⟩
  enter _ := a
  leave _ := b
  next _ := 0
  distinctPorts _ := hne
  route _ := h

end LorentzMirror.Affine.Raw
