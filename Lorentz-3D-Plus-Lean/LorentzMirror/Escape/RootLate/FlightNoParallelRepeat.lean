import LorentzMirror.Escape.RootLate.RootFlightTape

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ}

/-- A short straight physical route cannot revisit a site on the
same axis. A unit fragment is injective, and a return through an
exterior hop on the same row consumes a full row. -/
theorem shortPhysicalFlight_no_parallel_repeat (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (s a b : GridState (gridRegion low forward B)) (i j : ℕ)
    (hij : i < j) (hcap : j < B) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    straightArrival L s i = some a →
    straightArrival L s j = some b →
    a.2.1 = b.2.1 →
    a.1.val ≠ b.1.val := by
  intro L ha hb haxis he
  have hstep : straightArrival L a (j-i) = some b := by
    have hh : i+(j-i) = j := by omega
    rw [← hh,straightArrival_add,ha,Option.bind_some] at hb
    exact hb
  rcases shortPhysicalFlight_fragments low forward ω keep hkeep a b (j-i) (by omega) hstep with h |
    ⟨k,m,before,after,hkm,hbefore,hout,hlink,hin,hafter⟩
  · have hg := (straightFragment_geometry h).2
    rw [← he] at hg
    have hh := congrArg (fun x : Site d => x a.2.1) hg
    cases hs : a.2.2 <;> simp [Port.opposite,Port.displacement,hs] at hh <;> omega
  · have hbaxis := congrArg Prod.fst (straightFragment_geometry hbefore).1
    have haaxis := congrArg Prod.fst (straightFragment_geometry hafter).1
    have he' := sameAxis_selfReturn_fullRow low forward ω keep hbefore hafter hout hin hlink
      (hbaxis.trans (haxis.trans haaxis)) he.symm
    omega

/-- In particular, the incoming incidence at a later decision of a
short flight cannot be either incidence of a previous straight query
at the same site. -/
theorem shortPhysicalFlight_unused_straight_incidence (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (s a b : GridState (gridRegion low forward B)) (i j : ℕ) (hij : i < j) (hcap : j < B) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    straightArrival L s i = some a →
    straightArrival L s j = some b →
    (b.1.val,b.2) ∉ ({(a.1.val,a.2),(a.1.val,a.2.opposite)} : Finset (Site d × Port d)) := by
  intro L ha hb he
  rcases Finset.mem_insert.mp he with he' | he'
  · have hh := Prod.mk.inj he'
    exact shortPhysicalFlight_no_parallel_repeat low forward ω keep hkeep s a b i j hij hcap
      ha hb (congrArg Prod.fst hh.2.symm) hh.1.symm
  · have hh := Prod.mk.inj (Finset.mem_singleton.mp he')
    exact shortPhysicalFlight_no_parallel_repeat low forward ω keep hkeep s a b i j hij hcap
      ha hb (show a.2.opposite.1 = b.2.1 from congrArg (fun q : Port d => q.1) hh.2.symm) hh.1.symm

end LorentzMirror.Escape.RootLate
