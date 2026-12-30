import LorentzMirror.Moments.JumpLeafWitness
import LorentzMirror.Moments.RetainedCellExpansionLaw

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} [NeZero B]

/-- The transverse line through an axial offset has that exact
physical site at its transverse coordinate. -/
theorem CellLine.transverse_site (L : CellLine d B) (c : Site d)
    (k : Fin B) (j : Fin d) :
    (CellLine.atOffset j (Function.update L.base L.axis k)).site c
      ((Function.update L.base L.axis k) j) = L.site c k := by
  funext i
  simp [CellLine.atOffset, CellLine.site, Function.update_idem]

open Classical in
/-- The slice test loses at most (K) points on any specified straight
piece in one retained cell, including pieces on an incomplete axial
line. Every surviving point lies on a complete transverse line. -/
theorem transverse_piece_qualifying_count
    (V : CutVolume d) (ω : Environment d) (c : Site d) (hc : cellSites c B ⊆ V.sites)
    (L : CellLine d B) (j : Fin d) (positions : Finset (Fin B)) (K : ℕ)
    (slice : (Finset.univ.filter (fun k : Fin B =>
      CellLine.atOffset j (Function.update L.base L.axis k) ∉ V.actualCompleteLines c hc ω)).card ≤ K) :
    let qualifying := positions.filter (fun k =>
      CellLine.atOffset j (Function.update L.base L.axis k) ∈ V.actualCompleteLines c hc ω)
    positions.card ≤ qualifying.card + K ∧
      ∀ k ∈ qualifying, ∃ L' : CellLine d B, ∃ u : Fin B,
        V.CompleteLine ω hc L' ∧ L'.site c u = L.site c k := by
  classical
  intro qualifying
  refine ⟨?_, ?_⟩
  · let omitted := positions.filter fun k =>
      CellLine.atOffset j (Function.update L.base L.axis k) ∉ V.actualCompleteLines c hc ω
    have hpartition : qualifying.card + omitted.card = positions.card :=
      Finset.card_filter_add_card_filter_not (s := positions) _
    have hcount : omitted.card ≤ K := (Finset.card_le_card (fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)).trans slice
    omega
  · intro k hk
    let L' := CellLine.atOffset j (Function.update L.base L.axis k)
    refine ⟨L', (Function.update L.base L.axis k) j, ?_, L.transverse_site c k j⟩
    have h : L' ∈ V.actualCompleteLines c hc ω := (Finset.mem_filter.mp hk).2
    exact (Finset.mem_filter.mp h).2

variable (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
variable (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
local notation "core" => V.retainedCore ω mark corners hcell

open Classical in
/-- For a partition of strict interior visits into straight pieces
inside retained cells, charge at most (K) discarded indices per
piece. The remaining indices produce distinct blank witness sites
up to the physical (2d) visit multiplicity. -/
theorem markedJump_straightPieces_blank_count (e : V.Jump ω core) {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ a, corner a ∈ corners)
    (line : F → CellLine d B) (transverse : F → Fin d)
    (offsets : F → Finset (Fin B)) (K : ℕ)
    (slice : ∀ a, (Finset.univ.filter (fun k : Fin B =>
      CellLine.atOffset (transverse a) (Function.update (line a).base (line a).axis k) ∉
        V.actualCompleteLines (corner a) (hcell _ (mem a)) ω)).card ≤ K)
    (index : (Σ a, offsets a) ↪ Fin ((V.alternating ω core).length e))
    (outward : (Σ a, offsets a) → V.PortAt)
    (trace : ∀ x, V.route ω core e (index x) = .inl (outward x))
    (atSite : ∀ x, (outward x).1.val = (line x.1).site (corner x.1) x.2.val)
    (strict : ∀ x, 0 < (index x).val) :
    ∃ sites : Finset (Site d), sites ⊆ V.sites ∧
      (∑ a, (offsets a).card) ≤ 2 * d * sites.card + Fintype.card F * K ∧
      (∀ x ∈ sites, mark x = false) ∧
      ∀ x ∈ sites, ∃ j : Σ a, offsets a, x = (outward j).1.val ∧
        ∃ L : CellLine d B, ∃ k : Fin B,
          V.CompleteLine ω (hcell (corner j.1) (mem j.1)) L ∧ L.site (corner j.1) k = x := by
  classical
  let good (a : F) : Finset (Fin B) := (offsets a).filter fun k =>
    CellLine.atOffset (transverse a) (Function.update (line a).base (line a).axis k) ∈
      V.actualCompleteLines (corner a) (hcell _ (mem a)) ω
  let J := Σ a : F, good a
  let incl (x : J) : Σ a, offsets a := ⟨x.1, ⟨x.2.val, (Finset.mem_filter.mp x.2.property).1⟩⟩
  have hincl : Function.Injective incl := by
    rintro ⟨a, x⟩ ⟨b, y⟩ he
    have hab : a = b := congrArg Sigma.fst he
    subst b
    have hx : x.val = y.val := by
      have h := Sigma.mk.inj_iff.mp he
      have he : (⟨x.val, (Finset.mem_filter.mp x.property).1⟩ : offsets a) =
          ⟨y.val, (Finset.mem_filter.mp y.property).1⟩ := eq_of_heq h.2
      exact congrArg (fun t : offsets a => t.val) he
    exact congrArg (Sigma.mk a) (Subtype.ext hx)
  let f : J ↪ Fin ((V.alternating ω core).length e) :=
    (⟨incl, hincl⟩ : J ↪ Σ a, offsets a).trans index
  let indices := Finset.univ.map f
  have hf : Function.Bijective (fun x : J => (⟨f x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩ : indices)) := by
    constructor
    · intro a b h
      exact f.injective (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, _, h⟩ := Finset.mem_map.mp y.property
      exact ⟨x, Subtype.ext h⟩
  let back := (Equiv.ofBijective _ hf).symm
  let p (x : indices) := outward (incl (back x))
  have htrace (x : indices) : V.route ω core e x.val = .inl (p x) := by
    have he : f (back x) = x.val := congrArg Subtype.val ((Equiv.ofBijective _ hf).apply_symm_apply x)
    rw [← he]
    exact trace (incl (back x))
  let sites := Finset.univ.image (fun x : indices => (p x).1.val)
  have hc : (∑ a, (good a).card) ≤ 2 * d * sites.card := by
    have h := V.route_selected_sites_card ω core e indices p htrace
    have he : indices.card = ∑ a, (good a).card := by
      simp only [indices, Finset.card_map, Finset.card_univ, Fintype.card_sigma, Fintype.card_coe, J]
    rw [he] at h
    exact h
  have hqualifying (y : indices) : ∃ L : CellLine d B, ∃ k : Fin B,
      V.CompleteLine ω (hcell (corner (incl (back y)).1) (mem (incl (back y)).1)) L ∧
        L.site (corner (incl (back y)).1) k = (p y).1.val := by
    let j := back y
    obtain ⟨L, k, hL, he⟩ :=
      (transverse_piece_qualifying_count V ω (corner j.1) (hcell _ (mem j.1)) (line j.1)
        (transverse j.1) (offsets j.1) K (slice j.1)).2 _ j.2.property
    exact ⟨L, k, hL, he.trans (atSite (incl j)).symm⟩
  refine ⟨sites, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (p j).1.property
  · have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      (transverse_piece_qualifying_count V ω (corner a) (hcell _ (mem a)) (line a)
        (transverse a) (offsets a) K (slice a)).1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h.trans (add_le_add_left hc _)
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    let j := back y
    obtain ⟨L, k, hL, he⟩ := hqualifying y
    have hpos : 0 < y.val.val := by
      have hh : f (back y) = y.val := congrArg Subtype.val
        ((Equiv.ofBijective _ hf).apply_symm_apply y)
      rw [← hh]
      exact strict (incl j)
    rw [← he]
    exact V.route_interior_completeLine_blank ω mark corners hcell _ (mem j.1) L k hL
      e y.val hpos (p y) (htrace y) he.symm

  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨incl (back y), rfl, hqualifying y⟩

end LorentzMirror.Moments.CutVolume
