import LorentzMirror.Escape.Retention.PhysicalWitnessMass

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical BigOperators

/-- The complete lattice tile support below a collection of
parents, including descendants of bad parents. -/
noncomputable def fullTileSupport {d : ℕ} (b : ℕ) (roots : Finset (Site d)) (k : ℕ) :
    Finset (Site d) :=
  physicalTileFrontier b 0 (fun _ => True) roots k

theorem fullTileSupport_zero {d b : ℕ} (s : Finset (Site d)) : fullTileSupport b s 0 = s := rfl

theorem fullTileSupport_succ {d b : ℕ} (hb : 0 < b) (s : Finset (Site d)) (k : ℕ) :
    fullTileSupport b s (k+1) =
      retainedTileChildren b (fullTileSupport b s k) (fun _ => True) := by
  ext x
  simp [fullTileSupport,physicalTileFrontier,mem_retainedTileChildren hb,physicalChildTest]

theorem fullTileSupport_succ_left {d b : ℕ} (hb : 0 < b) (s : Finset (Site d)) (k : ℕ) :
    fullTileSupport b s (k+1) = fullTileSupport b (retainedTileChildren b s (fun _ => True)) k := by
  induction k with
  | zero => rw [fullTileSupport_succ hb,fullTileSupport_zero,fullTileSupport_zero]
  | succ k ih => rw [fullTileSupport_succ hb,ih,← fullTileSupport_succ hb]

theorem fullTileSupport_mono {d b : ℕ} (hb : 0 < b) {s t : Finset (Site d)}
    (hst : s ⊆ t) (k : ℕ) :
    fullTileSupport b s k ⊆ fullTileSupport b t k := by
  induction k with
  | zero => exact hst
  | succ k ih =>
    rw [fullTileSupport_succ hb,fullTileSupport_succ hb]
    intro x hx
    obtain ⟨hp,ht⟩ := (mem_retainedTileChildren hb _ _ _).mp hx
    exact (mem_retainedTileChildren hb _ _ _).mpr ⟨ih hp,ht⟩

theorem physicalTileFrontier_subset_full {d b h : ℕ} (hb : 0 < b)
    (base : Site d → Prop) {s t : Finset (Site d)} (hst : s ⊆ t) (k : ℕ) :
    physicalTileFrontier b h base s k ⊆ fullTileSupport b t k := by
  induction k with
  | zero => exact hst
  | succ k ih =>
    rw [physicalTileFrontier,fullTileSupport_succ hb]
    intro x hx
    obtain ⟨hp,_⟩ := (mem_retainedTileChildren hb _ _ _).mp hx
    exact (mem_retainedTileChildren hb _ _ _).mpr ⟨ih hp,trivial⟩

theorem physicalTileMass_zero_off_full {d b h : ℕ} (hb : 0 < b)
    (base : Site d → Prop) {s : Finset (Site d)} {root : Site d} (hr : root ∈ s)
    (k : ℕ) (x : Site d) (hx : x ∉ fullTileSupport b s k) :
    physicalTileMass b h base root k x = 0 := by
  unfold physicalTileMass
  apply physicalDescendantWeight_eq_zero_outside hb base s
  · intro y hy
    have he : y ≠ root := fun h => hy (h.symm ▸ hr)
    simp [he]
  · exact fun h => hx (physicalTileFrontier_subset_full hb base (fun _ => id) k h)

/-- Refined witness rectangles at a given scale fit inside the
complete lattice descendants of their two parents. -/
theorem TileWitness.Split.rectangle_fits {b n h : ℕ} {base : Site (n+3) → Prop}
    {w : TileWitness b base (h+1)} (_s : w.Split) (hb : 0 < b) :
    physicalTileFrontier b h base
      (goodChildren b w.bad (physicalTileGood b base h) ∪
        goodChildren b w.good (physicalTileGood b base h)) h ⊆
      fullTileSupport b {w.bad,w.good} (h+1) := by
  rw [fullTileSupport_succ_left hb]
  apply physicalTileFrontier_subset_full hb base _ h
  intro x hx
  obtain ha | hc := Finset.mem_union.mp hx
  · have hh := (mem_physicalChildren hb w.bad _).mp (Finset.mem_filter.mp ha).1
    exact (mem_retainedTileChildren hb _ _ _).mpr ⟨by simp [hh],trivial⟩
  · have hh := (mem_physicalChildren hb w.good _).mp (Finset.mem_filter.mp hc).1
    exact (mem_retainedTileChildren hb _ _ _).mpr ⟨by simp [hh],trivial⟩

/-- Both child witness supports fit in the parent rectangle at the
elementary scale. -/
theorem TileWitness.Split.child_support_fits {b n h : ℕ} {base : Site (n+3) → Prop}
    {w : TileWitness b base (h+1)} (s : w.Split) (hb : 0 < b) (i : Bool) :
    fullTileSupport b {(s.witness i).bad,(s.witness i).good} h ⊆
      fullTileSupport b {w.bad,w.good} (h+1) := by
  rw [fullTileSupport_succ_left hb]
  apply fullTileSupport_mono hb _ h
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  apply (mem_retainedTileChildren hb _ _ _).mpr
  rcases hx with h | h
  · subst x
    refine ⟨?_,trivial⟩
    change tileParent b (s.child i).dead ∈ _
    simp [(s.child i).deadParent]
  · subst x
    refine ⟨?_,trivial⟩
    change tileParent b (s.child i).live ∈ _
    simpa [(s.child i).liveParent]

/-- The supports used by recursive currents from separate children
are disjoint, so their energies add exactly. -/
theorem TileWitness.Split.child_supports_disjoint {b n h : ℕ} {base : Site (n+3) → Prop}
    {w : TileWitness b base (h+1)} (s : w.Split) (hb : 0 < b) :
    Disjoint (fullTileSupport b {(s.witness false).bad,(s.witness false).good} h)
      (fullTileSupport b {(s.witness true).bad,(s.witness true).good} h) := by
  apply physicalTileFrontier_disjoint hb
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact s.witness_disjoint x (by simpa using hx) (by simpa using hy)

end LorentzMirror.Retention
