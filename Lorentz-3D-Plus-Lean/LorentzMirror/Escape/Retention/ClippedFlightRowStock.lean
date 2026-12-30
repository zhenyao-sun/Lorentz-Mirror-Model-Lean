import LorentzMirror.Escape.Retention.ClippedProbeRows

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Canonicalize the anchor of a labeled row by setting its own
coordinate to zero. Box and transverse coordinates are preserved. -/
def ClippedProbeRow.normalize (row : ClippedProbeRow (d := d) width) :
    ClippedProbeRow width :=
  ⟨row.box,row.axis,Function.update row.base row.axis ⟨0,(row.base row.axis).isLt.pos⟩⟩

def ClippedProbeRow.canonicalOfPort (a : FlightVelocity width) : ClippedProbeRow width :=
  (ClippedProbeRow.ofPort a).normalize

@[simp] theorem canonicalOfPort_flightState (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (s : Bool) (k : Fin (width j i)) :
    ClippedProbeRow.canonicalOfPort (flightState j i x s k) =
      (⟨j,i,x⟩ : ClippedProbeRow width).normalize := by
  unfold ClippedProbeRow.canonicalOfPort ClippedProbeRow.ofPort ClippedProbeRow.normalize flightState
  congr 1
  funext a
  by_cases ha : a = i <;> simp [ha]

@[simp] theorem canonicalOfPort_opposite (a : FlightVelocity width) :
    ClippedProbeRow.canonicalOfPort (a.1,a.2.opposite) = ClippedProbeRow.canonicalOfPort a := rfl

/-- Trace from an arbitrary intrarow index until its last arrival
has moved through the exterior. -/
theorem flightTrace_at_row_exit (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (sign : Bool) (k last : Fin (width j i)) (hlast : last.val+1 = width j i) :
    report.flightTrace (flightState j i x sign k) (width j i-k.val) =
      (report.link (flightState j i x sign last)).map fun y => (y.1,y.2.opposite) := by
  have hstep : width j i-k.val = (last.val-k.val)+1 := by omega
  have hidx : k.val+(last.val-k.val) = last.val := by omega
  rw [hstep]
  unfold flightTrace
  rw [Function.iterate_succ_apply',report.straightNext_iterate_from_flightState j i x sign k
    (last.val-k.val) (by omega)]
  have he : (⟨k.val+(last.val-k.val),by omega⟩ : Fin (width j i)) = last := Fin.ext hidx
  rw [he]
  exact report.straightNext_at_flight_end j i x sign last hlast

theorem flightTrace_add (x : FlightVelocity width) (a b : ℕ) :
    report.flightTrace x (a+b) =
      (report.flightTrace x a).bind (fun y => report.flightTrace y b) := by
  unfold flightTrace
  rw [Nat.add_comm,Function.iterate_add_apply]
  generalize (fun a => a.bind report.straightNext)^[a] (some x) = z
  cases z with
  | some y => rfl
  | none =>
      induction b with
      | zero => rfl
      | succ b ih => rw [Function.iterate_succ_apply',ih]; rfl

/-- Canonical row labels on the actual hypothetical short flight,
including the arriving row after a surviving exterior link. -/
noncomputable def flightRowStock (C : ℕ) (x : FlightVelocity width) :
    Finset (ClippedProbeRow (d := d) width) :=
  (Finset.range C).biUnion fun n => (report.flightTrace x n).elim ∅ fun y =>
    {ClippedProbeRow.canonicalOfPort y}

theorem canonicalOfPort_mem_flightRowStock (C : ℕ) (x y : FlightVelocity width)
    (n : ℕ) (hn : n < C) (hy : report.flightTrace x n = some y) :
    ClippedProbeRow.canonicalOfPort y ∈ report.flightRowStock C x := by
  exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr hn,by simp [hy]⟩

/-- The actual short stock consists of the starting row and,
at most, the row reached through its directed outward port. -/
theorem flightRowStock_subset_exit (C : ℕ) (hC : ∀ j i, C ≤ width j i)
    (j : I) (i : Fin d) (u : ClippedGrid (width j)) (s : Bool)
    (k last : Fin (width j i)) (hlast : last.val+1 = width j i) :
    report.flightRowStock C (flightState j i u s k) ⊆
      insert (⟨j,i,u⟩ : ClippedProbeRow width).normalize
        ((report.link (flightState j i u s last)).elim ∅
          (fun a => {ClippedProbeRow.canonicalOfPort a})) := by
  let out := report.link (flightState j i u s last)
  let first := (⟨j,i,u⟩ : ClippedProbeRow width).normalize
  let rest : Finset (ClippedProbeRow width) :=
    out.elim ∅ (fun a => {ClippedProbeRow.canonicalOfPort a})
  change _ ⊆ insert first rest
  intro row hrow
  obtain ⟨n,hn,hrow⟩ := Finset.mem_biUnion.mp hrow
  have hn' := Finset.mem_range.mp hn
  let cut := width j i-k.val
  by_cases hfirst : n < cut
  · have hs : k.val+n < width j i := by omega
    have ht := report.straightNext_iterate_from_flightState j i u s k n hs
    change report.flightTrace (flightState j i u s k) n = _ at ht
    rw [ht] at hrow
    simp only [Option.elim_some,canonicalOfPort_flightState,Finset.mem_singleton] at hrow
    exact Finset.mem_insert.mpr (Or.inl hrow)
  · have htrace := report.flightTrace_at_row_exit j i u s k last hlast
    change report.flightTrace (flightState j i u s k) cut = out.map _ at htrace
    have hsum : n = cut+(n-cut) := by omega
    rw [hsum,report.flightTrace_add,htrace] at hrow
    cases ho : out with
    | none => simp [ho] at hrow
    | some a =>
        rcases a with ⟨⟨j',u'⟩,i',s'⟩
        have hlo : report.link (flightState j i u s last) = some (⟨j',u'⟩,(i',s')) := ho
        have htime : n-cut < width j' i' := by have := hC j' i'; omega
        have ht := report.straightNext_iterate_flightState j' i' u' (!s')
          (show 0 < width j' i' from (u' i').isLt.pos) (n-cut) htime
        rw [ho,Option.map_some,Option.bind_some]
          at hrow
        change _ ∈ (report.flightTrace (⟨j',u'⟩,(i',!s')) (n-cut)).elim _ _ at hrow
        unfold flightTrace at hrow
        rw [report.exteriorArrival_starts_flight hlo,ht] at hrow
        simp only [Option.elim_some,canonicalOfPort_flightState,Finset.mem_singleton] at hrow
        apply Finset.mem_insert.mpr
        right
        simp only [rest,ho,Option.elim_some,Finset.mem_singleton]
        exact hrow
/-- At most two labeled rows can occur on the actual short
straight continuation. -/
theorem flightRowStock_card_le (C : ℕ) (hC : ∀ j i, C ≤ width j i)
    (x : FlightVelocity width) : (report.flightRowStock C x).card ≤ 2 := by
  obtain ⟨k,hk⟩ := velocity_eq_flightState x
  obtain ⟨⟨j,u⟩,i,s⟩ := x
  change flightState j i u s k = _ at hk
  rw [← hk]
  have hki : k.val < width j i := k.isLt
  let last : Fin (width j i) := ⟨width j i-1,by omega⟩
  have hlast : last.val+1 = width j i := by
    change width j i-1+1 = width j i
    have := k.isLt
    omega
  refine (Finset.card_le_card (report.flightRowStock_subset_exit C hC j i u s k last hlast)).trans ?_
  refine (Finset.card_insert_le _ _).trans ?_
  cases report.link (flightState j i u s last) <;> simp

theorem canonicalOfPort_tracks (a : FlightVelocity width) :
    (ClippedProbeRow.canonicalOfPort a).Tracks a := by
  refine ⟨a.1.2,?_,?_⟩
  · cases a with
    | mk x b => cases x; cases b; rfl
  · intro i hi
    exact (Function.update_of_ne hi _ _).symm

private theorem rowPhysicalLine_contains_flightState (j : I) (i : Fin d)
    (u : ClippedGrid (width j)) (s : Bool) (k r : Fin (width j i)) :
    (ClippedProbeRow.physicalLine (lower := lower) (positive := positive)
      (ClippedProbeRow.ofPort (flightState j i u s r))).Contains
        (clippedSite (lower j) (positive j) (flightState j i u s k).1.2) := by
  intro a ha
  change a ≠ i at ha
  simp [ClippedProbeRow.physicalLine,ClippedProbeRow.ofPort,flightState,clippedSite,
    Function.update_of_ne ha]

private theorem rowNormalizedPhysicalLine_contains_flightState (j : I) (i : Fin d)
    (u : ClippedGrid (width j)) (s : Bool) (k : Fin (width j i)) :
    (ClippedProbeRow.physicalLine (lower := lower) (positive := positive)
      (⟨j,i,u⟩ : ClippedProbeRow width).normalize).Contains
        (clippedSite (lower j) (positive j) (flightState j i u s k).1.2) := by
  intro a ha
  change a ≠ i at ha
  simp [ClippedProbeRow.physicalLine,ClippedProbeRow.normalize,flightState,clippedSite,
    Function.update_of_ne ha]

/-- If the proposed short flight uses a retired row, its initial
row is in the physical turning hazard. Reentry through the second
fragment is covered by the reverse exterior link. -/
theorem blockedFlight_hazard (C : ℕ) (hC : ∀ j i, C ≤ width j i)
    (reverseLink : ∀ a b, report.link a = some b → report.link b = some a)
    (retired : Finset (ClippedProbeRow (d := d) width))
    (x : FlightVelocity width) (incoming : Port d) (hturn : incoming.1 ≠ x.2.1)
    (hblocked : ((report.flightRowStock C x) ∩ retired).Nonempty) :
    ∃ v ∈ report.rowNeighborPhysicalLines retired, incoming.1 ≠ v.axis ∧
      v.Contains (clippedSite (lower x.1.1) (positive x.1.1) x.1.2) := by
  obtain ⟨k,hk⟩ := velocity_eq_flightState x
  obtain ⟨⟨j,u⟩,i,s⟩ := x
  change flightState j i u s k = _ at hk
  rw [← hk] at hblocked ⊢
  change incoming.1 ≠ i at hturn
  obtain ⟨r,hr⟩ := hblocked
  obtain ⟨hf,hold⟩ := Finset.mem_inter.mp hr
  have hki : k.val < width j i := k.isLt
  let last : Fin (width j i) := ⟨width j i-1,by omega⟩
  have hlast : last.val+1 = width j i := by
    change width j i-1+1 = width j i
    omega
  rcases Finset.mem_insert.mp (report.flightRowStock_subset_exit C hC j i u s k last hlast hf) with
    he | hsecond
  · subst r
    let row : ClippedProbeRow width := (⟨j,i,u⟩ : ClippedProbeRow width).normalize
    refine ⟨row.physicalLine (lower := lower) (positive := positive),?_,hturn,
      rowNormalizedPhysicalLine_contains_flightState j i u s k⟩
    exact Finset.mem_image.mpr ⟨row,Finset.mem_union_left _ hold,rfl⟩
  · cases hm : report.link (flightState j i u s last) with
    | none => simp [hm] at hsecond
    | some z =>
        have he : r = ClippedProbeRow.canonicalOfPort z := by simpa [hm] using hsecond
        subst r
        let dest := ClippedProbeRow.canonicalOfPort z
        let src := flightState j i u s last
        have hb : ClippedBoundary (lower z.1.1) (positive z.1.1) (z.1.2,z.2) :=
          report.target_boundary hm
        have hz := dest.outward_eq_of_boundary_tracks z (canonicalOfPort_tracks z) hb
        have hr : ClippedProbeRow.ofPort src ∈ report.rowNeighborClosure retired := by
          apply report.mem_rowNeighborClosure_nearest retired dest hold z.2.2 src
          rw [hz]
          exact reverseLink _ _ hm
        refine ⟨(ClippedProbeRow.ofPort src).physicalLine (lower := lower) (positive := positive),
          Finset.mem_image.mpr ⟨_,hr,rfl⟩,hturn,?_⟩
        exact rowPhysicalLine_contains_flightState j i u s k last

end LorentzMirror.Retention.ClippedUnionExterior
