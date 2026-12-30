import LorentzMirror.Escape.Retention.ClippedFlightAdaptiveCost
import LorentzMirror.Escape.Retention.PhysicalClippedExteriorReport

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- A row carries its box label. Distinct boxes may contain pieces
of the same ambient coordinate line with different exterior links. -/
structure ClippedProbeRow (width : I → Fin d → ℕ) where
  box : I
  axis : Fin d
  base : ClippedGrid (width box)

def ClippedProbeRow.physicalLine
    (row : ClippedProbeRow (d := d) width) : ProbeLine d :=
  ⟨row.axis,clippedSite (lower row.box) (positive row.box) row.base⟩

def ClippedProbeRow.outward (row : ClippedProbeRow (d := d) width) (sign : Bool) :
    FlightVelocity width :=
  flightState row.box row.axis row.base sign
    ⟨width row.box row.axis-1,by have := (row.base row.axis).isLt; omega⟩

def ClippedProbeRow.ofPort (a : FlightVelocity width) : ClippedProbeRow (d := d) width :=
  ⟨a.1.1,a.2.1,a.1.2⟩

/-- Membership in a labeled row, independent of the coordinate
chosen as its anchor along the axis. -/
def ClippedProbeRow.Tracks (row : ClippedProbeRow (d := d) width) (a : FlightVelocity width) : Prop :=
  ∃ y : ClippedGrid (width row.box), a = (⟨row.box,y⟩,(row.axis,a.2.2)) ∧
    ∀ i, i ≠ row.axis → y i = row.base i

theorem ClippedProbeRow.outward_eq_of_boundary_tracks (row : ClippedProbeRow (d := d) width)
    (a : FlightVelocity width) (h : row.Tracks a)
    (ha : ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2)) :
    row.outward a.2.2 = a := by
  obtain ⟨y,he,hy⟩ := h
  let b : FlightVelocity width := (⟨row.box,y⟩,(row.axis,a.2.2))
  have hb : a = b := he
  have ha' : ClippedBoundary (lower row.box) (positive row.box) (y,(row.axis,a.2.2)) := by
    rw [hb] at ha
    exact ha
  obtain ⟨u,hu⟩ := velocity_eq_flightState b
  change flightState row.box row.axis y a.2.2 u = b at hu
  have hgrid : (flightState row.box row.axis y a.2.2 u).1.2 = y := by
    have hb := (Sigma.mk.inj_iff.mp (congrArg Prod.fst hu)).2
    exact eq_of_heq hb
  have hup : u.val+1 = width row.box row.axis :=
    flightState_boundary_index (lower := lower) (positive := positive) row.box row.axis y a.2.2 u
      (by rw [hgrid]; exact ha')
  have heq : flightState row.box row.axis row.base a.2.2 u =
      flightState row.box row.axis y a.2.2 u := by
    unfold flightState
    congr 2
    funext i
    by_cases hi : i = row.axis
    · subst i
      simp
    · simpa only [Function.update_of_ne hi] using (hy i hi).symm
  have hu' : (⟨width row.box row.axis-1,by have := u.isLt; omega⟩ :
      Fin (width row.box row.axis)) = u := Fin.ext (by change width row.box row.axis-1 = u.val; omega)
  unfold ClippedProbeRow.outward
  rw [hu',heq,hu,← hb]

/-- The actual row reached by a directed exterior link from an
endpoint, if the link is live. -/
noncomputable def rowNeighbor (row : ClippedProbeRow (d := d) width) (sign : Bool) :
    Finset (ClippedProbeRow (d := d) width) :=
  (report.link (row.outward sign)).elim ∅ fun a => {ClippedProbeRow.ofPort a}

/-- Add the two directed exterior neighbors for every listed labeled
row. The resulting list still has a deterministic linear budget. -/
noncomputable def rowNeighborClosure (rows : Finset (ClippedProbeRow (d := d) width)) :
    Finset (ClippedProbeRow (d := d) width) :=
  rows ∪ (rows.product (Finset.univ : Finset Bool)).biUnion
    (fun z => report.rowNeighbor z.1 z.2)

theorem rowNeighborClosure_card_le (rows : Finset (ClippedProbeRow (d := d) width)) :
    (report.rowNeighborClosure rows).card ≤ 3*rows.card := by
  unfold rowNeighborClosure
  refine (Finset.card_union_le _ _).trans ?_
  have h (row : ClippedProbeRow (d := d) width) (s : Bool) : (report.rowNeighbor row s).card ≤ 1 := by
    unfold rowNeighbor
    cases report.link (row.outward s) <;> simp
  have hcard : ((rows.product (Finset.univ : Finset Bool)).biUnion
      (fun z => report.rowNeighbor z.1 z.2)).card ≤ rows.card*2 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => 1)
      (fun z _ => h z.1 z.2)).trans_eq ?_)
    simp
  omega

theorem mem_rowNeighborClosure_nearest
    (rows : Finset (ClippedProbeRow (d := d) width)) (row)
    (hrow : row ∈ rows) (s : Bool) (a : FlightVelocity width)
    (h : report.link (row.outward s) = some a) :
    ClippedProbeRow.ofPort a ∈ report.rowNeighborClosure rows := by
  apply Finset.mem_union.mpr
  right
  apply Finset.mem_biUnion.mpr
  exact ⟨(row,s),Finset.mem_product.mpr ⟨hrow,Finset.mem_univ _⟩,by simp [rowNeighbor,h]⟩

/-- If the second fragment would enter a previously listed labeled
row, the reverse physical exterior link puts its first row on
the list of prohibited exterior neighbors. -/
theorem source_row_mem_neighborClosure_of_target_tracks (ω : Environment d) (ambient : Set (Site d))
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (rows : Finset (ClippedProbeRow (d := d) width)) (row) (hrow : row ∈ rows)
    (a b : FlightVelocity width)
    (hl : (fromPhysicalExterior lower positive ω ambient hgeom).link a = some b)
    (hb : row.Tracks b) :
    ClippedProbeRow.ofPort a ∈ (fromPhysicalExterior lower positive ω ambient hgeom).rowNeighborClosure rows := by
  let report := fromPhysicalExterior lower positive ω ambient hgeom
  have hbe := row.outward_eq_of_boundary_tracks b hb (report.target_boundary hl)
  apply report.mem_rowNeighborClosure_nearest rows row hrow b.2.2 a
  rw [hbe]
  exact fromPhysicalExterior_link_symm lower positive ω ambient hgeom a b hl

/-- For the physical turning charge, forgetting box labels can only
lower the cardinality of the neighbor list. The coverage remains a
statement about actual labeled row endpoints. -/
noncomputable def rowNeighborPhysicalLines (rows : Finset (ClippedProbeRow (d := d) width)) :
    Finset (ProbeLine d) :=
  (report.rowNeighborClosure rows).image (ClippedProbeRow.physicalLine (lower := lower) (positive := positive))

theorem rowNeighborPhysicalLines_card_le (rows : Finset (ClippedProbeRow (d := d) width)) :
    (report.rowNeighborPhysicalLines rows).card ≤ 3*rows.card :=
  Finset.card_image_le.trans (report.rowNeighborClosure_card_le rows)

theorem forbiddenTurnCost_neighbor_rows_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (rows : Finset (ClippedProbeRow (d := d) width)) (C : ℕ) (hwidth : ∀ j i, C ≤ width j i)
    (x : FlightVelocity width) :
    (∑ n : Fin C, report.forbiddenTurnCost p (report.rowNeighborPhysicalLines rows) x n.val) ≤
      6*(rows.card : ℝ)*freshTransverseProb d p := by
  obtain ⟨k,hk⟩ := velocity_eq_flightState x
  rw [← hk]
  refine (report.forbiddenTurnCost_sum_le p hd hp _ C hwidth _ _ _ _ k).trans ?_
  have hc := report.rowNeighborPhysicalLines_card_le rows
  have hc' : ((report.rowNeighborPhysicalLines rows).card : ℝ) ≤ 3*(rows.card : ℝ) := by
    exact_mod_cast hc
  have ht := (PlaneProbeSchedule.transverseProb_mem hd hp).1
  nlinarith only [mul_le_mul_of_nonneg_right hc' ht]

/-- All coordinate rows through disclosed marked sites or earlier
turn sites, with the corresponding box labels. -/
noncomputable def rowsThroughSites (sites : Finset (Σ j, ClippedGrid (width j))) :
    Finset (ClippedProbeRow (d := d) width) :=
  (sites.product (Finset.univ : Finset (Fin d))).image fun z => ⟨z.1.1,z.2,z.1.2⟩

theorem rowsThroughSites_card_le (sites : Finset (Σ j, ClippedGrid (width j))) :
    (rowsThroughSites sites).card ≤ sites.card*d := by
  unfold rowsThroughSites
  exact Finset.card_image_le.trans_eq (by simp)

theorem mem_rowsThroughSites (sites : Finset (Σ j, ClippedGrid (width j)))
    (x : Σ j, ClippedGrid (width j)) (hx : x ∈ sites) (i : Fin d) :
    (⟨x.1,i,x.2⟩ : ClippedProbeRow width) ∈ rowsThroughSites sites :=
  Finset.mem_image.mpr ⟨(x,i),Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,rfl⟩

/-- Extend the old row lists by all rows through old marked or
turning sites and by their true exterior neighbors, at the
original flight-history weights. -/
theorem adaptiveForbiddenCost_rows_and_sites_le {p : ℝ}
    (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C F rowsBudget siteBudget : ℕ) (hwidth : ∀ j i, C ≤ width j i)
    (x : FlightVelocity width)
    (rows : List (FlightChoice d C) → Finset (ClippedProbeRow (d := d) width))
    (sites : List (FlightChoice d C) → Finset (Σ j, ClippedGrid (width j)))
    (hr : ∀ h, (rows h).card ≤ rowsBudget) (hs : ∀ h, (sites h).card ≤ siteBudget) :
    let listed h := report.rowNeighborPhysicalLines (rows h ∪ rowsThroughSites (sites h))
    (∑ n ∈ Finset.range F, probePayoff (report.adaptiveFlightKernel p x)
      (report.adaptiveForbiddenCost p x listed) n []) ≤
      (F : ℝ)*(6*((rowsBudget : ℝ)+(siteBudget : ℝ)*d)*freshTransverseProb d p) := by
  intro listed
  have hlist (h) : (listed h).card ≤ 3*(rowsBudget+siteBudget*d) := by
    have hcard : (rows h ∪ rowsThroughSites (sites h)).card ≤ rowsBudget+siteBudget*d :=
      (Finset.card_union_le _ _).trans (add_le_add (hr h)
        ((rowsThroughSites_card_le (sites h)).trans (Nat.mul_le_mul_right d (hs h))))
    exact (report.rowNeighborPhysicalLines_card_le _).trans (Nat.mul_le_mul_left 3 hcard)
  refine (report.adaptiveForbiddenCost_prefix_sum_le hd hp C F _ hwidth x listed hlist).trans_eq ?_
  push_cast
  ring

end LorentzMirror.Retention.ClippedUnionExterior
