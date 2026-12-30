import LorentzMirror.Moments.CellMarkDeviation

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

theorem interior_site_mem_core {d : ℕ} {V : CutVolume d} {ω : Environment d}
    {core : Finset (Site d)} (x : V.Interior ω core) : x.val.val ∈ core := by
  obtain ⟨e, ht⟩ := x.property
  cases ha : e.val.val with
  | inr t => simp [tail, endpoint, ha] at ht
  | inl a =>
    have hx : a.1 = x.val := by simpa [tail, endpoint, ha] using ht
    rw [← hx]
    have hs := congrArg (fun e : V.ActiveDart ω => e.val) e.property
    change V.exposedTurn ω core e.val.val = e.val.val at hs
    rw [ha] at hs
    by_contra hm
    simp only [exposedTurn, ite_eq_right hm, scatter, Sum.inl.injEq] at hs
    exact (ω a.1.val).apply_ne a.2 (congrArg Prod.snd hs)

variable {d B : ℕ} {C : Type*} [Fintype C] {L : C → Type*} [∀ i, Fintype (L i)]

/-- Actual interior marks choose an occurrence on a complete line.
The physical site of an occurrence recovers the chosen mark, so
summing once per core vertex costs no more than summing all occurrences. -/
theorem selectCoreMarks_sum_le (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (c : C → Site d) (corners : Finset (Site d))
    (mem : ∀ i, c i ∈ corners) (hcell : ∀ x ∈ corners, cellSites x B ⊆ V.sites)
    (line : ∀ i, L i → CellLine d B)
    (complete : ∀ i j, V.CompleteLine ω (hcell (c i) (mem i)) (line i j))
    (cover : ∀ x (hx : x ∈ corners) (l : CellLine d B), V.CompleteLine ω (hcell x hx) l →
      ∃ i j, c i = x ∧ line i j = l)
    (m : ∀ i, L i → ℕ) (hcard : ∀ i j, (lineMarks (c := c i) (line i j) mark).card = m i j + 1) :
    let core := V.retainedCore ω mark corners hcell
    let _ : Fintype (V.Interior ω core) := V.instFintypeInterior ω core
    let point := fun i j => (lineMarks (c := c i) (line i j) mark).orderEmbOfFin (hcard i j)
    let vertex := fun i j k => V.markedLineVertex ω mark corners hcell (mem i) (line i j)
      (complete i j) (point i j k) (lineMarks_isMarked (line i j) mark (hcard i j) k)
    ∃ cell : V.Interior ω core → C, (∀ x, x.val.val ∈ cellSites (c (cell x)) B) ∧
      ∀ (u : V.Interior ω core → ℝ) (uCell : C → ℝ),
        (∑ x, (u x - uCell (cell x))^2) ≤ ∑ i, ∑ j, ∑ k, (u (vertex i j k) - uCell i)^2 := by
  classical
  intro core inst point vertex
  let _ : Fintype (V.Interior ω core) := inst
  let A := Σ i, Σ j : L i, Fin (m i j + 1)
  let read (a : A) := vertex a.1 a.2.1 a.2.2
  have hsurj : Function.Surjective read := by
    intro x
    obtain ⟨_, hxmark, y, hy, l, k, hl, hyx⟩ := Finset.mem_filter.mp (interior_site_mem_core x)
    obtain ⟨i, j, hiy, hij⟩ := cover y hy l hl
    have he : (line i j).site (c i) k = x.val.val := by simpa only [hiy, hij] using hyx
    have hk : k ∈ lineMarks (c := c i) (line i j) mark :=
      (mem_lineMarks (line i j) mark k).mpr (he ▸ hxmark)
    have hk' : k ∈ Set.range (point i j) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨z, hz⟩ := hk'
    refine ⟨⟨i, j, z⟩, Subtype.ext (Subtype.ext ?_)⟩
    change (line i j).site (c i) (point i j z) = x.val.val
    rw [hz, he]
  let pick (x : V.Interior ω core) : A := (hsurj x).choose
  have hread (x) : read (pick x) = x := (hsurj x).choose_spec
  have hpick : Function.Injective pick := fun a b h => (hread a).symm.trans
    ((congrArg read h).trans (hread b))
  refine ⟨fun x => (pick x).1, ?_, ?_⟩
  · intro x
    have hsite := congrArg (fun z : V.Interior ω core => z.val.val) (hread x)
    rw [← hsite]
    exact (line (pick x).1 (pick x).2.1).site_mem_cell (c (pick x).1) (point _ _ (pick x).2.2)
  · intro u uCell
    let cost (a : A) := (u (read a) - uCell a.1)^2
    calc
      _ = ∑ x, cost (pick x) := Finset.sum_congr rfl fun x _ => by simp only [cost, hread]
      _ = ∑ a ∈ Finset.univ.image pick, cost a := (Finset.sum_image (fun _ _ _ _ he => hpick he)).symm
      _ ≤ ∑ a : A, cost a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => sq_nonneg _)
      _ = _ := by simp only [A, Fintype.sum_sigma, cost, read]

/-- Compare each actual core potential to the mean of its retained
cell using the physical jump energy. -/
theorem actualCoreCellDeviations_energy (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (c : C → Site d) (inj : Function.Injective c)
    (corners : Finset (Site d)) (mem : ∀ i, c i ∈ corners)
    (hcell : ∀ x ∈ corners, cellSites x B ⊆ V.sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, L i → CellLine d B) (unique : ∀ i, Function.Injective (line i))
    (complete : ∀ i j, V.CompleteLine ω (hcell (c i) (mem i)) (line i j))
    (cover : ∀ x (hx : x ∈ corners) (l : CellLine d B), V.CompleteLine ω (hcell x hx) l →
      ∃ i j, c i = x ∧ line i j = l)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : ∀ i, L i → ℕ) (hcard : ∀ i j, (lineMarks (c := c i) (line i j) mark).card = m i j + 1)
    (M : ℕ) (hm : ∀ i j, m i j ≤ M)
    (O : V.Orientation ω (V.retainedCore ω mark corners hcell))
    (u : V.Interior ω (V.retainedCore ω mark corners hcell) → ℝ) {h : ℝ} (hh : 0 < h) :
    let core := V.retainedCore ω mark corners hcell
    let _ : Fintype (V.Interior ω core) := V.instFintypeInterior ω core
    let point := fun i j => (lineMarks (c := c i) (line i j) mark).orderEmbOfFin (hcard i j)
    let E := fun i => MarkedContact (fun _ => c i) (line i) (fun j => point i j)
    let _ : ∀ i, Fintype (E i) := fun _ => Fintype.ofFinite _
    let value := fun i j k => u (V.markedLineVertex ω mark corners hcell (mem i) (line i j)
      (complete i j) (point i j k) (lineMarks_isMarked (line i j) mark (hcard i j) k))
    let mean := fun i j => (∑ k, value i j k) / (m i j + 1 : ℝ)
    let cellMean := fun i => (∑ j, mean i j) / Fintype.card (L i)
    (∀ i (S : Finset (L i)), 2 * S.card ≤ Fintype.card (L i) →
      h * (S.card : ℝ) ≤ (contactBoundary (fun e : E i => e.val.1.1) (fun e : E i => e.val.2.1) S).card) →
    ∃ cell : V.Interior ω core → C, (∀ x, x.val.val ∈ cellSites (c (cell x)) B) ∧
      (∑ x, (u x - cellMean (cell x))^2) ≤
      (8 * (M : ℝ) * (M + 1) + 128 * (d : ℝ)^2 * M * (M + 1)^3 / h^2) *
        (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  classical
  intro core fint point E inst value mean cellMean expand
  obtain ⟨cell, hcell', hcompare⟩ := selectCoreMarks_sum_le V ω mark c corners mem hcell line
    complete cover m hcard
  refine ⟨cell, hcell', (hcompare u cellMean).trans ?_⟩
  exact actualCellMarkDeviations_energy V ω mark c inj corners mem hcell disjoint line unique
    complete blank m hcard M hm O u hh expand

end LorentzMirror.Moments.CutVolume
