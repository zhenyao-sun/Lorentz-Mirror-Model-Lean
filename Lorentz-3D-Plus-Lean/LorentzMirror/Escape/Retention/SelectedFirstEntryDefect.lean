import LorentzMirror.Escape.Retention.OriginalWitnessEventFamily
import LorentzMirror.Escape.Retention.RestoredWitnessArmBatch

namespace LorentzMirror.Retention.ClippedProbeScale

open LorentzMirror.Escape.Coefficient ArrowGraph
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume ClippedUnionExterior
open scoped Classical

variable {n : ℕ} {J : Type*} [Fintype J]

local instance (p : ℝ) : NeZero (box p) := ⟨by obtain ⟨j,hj⟩ := odd_box p; omega⟩

/-- The union of the physical triples after clipping at the
actual finite observation boundary. -/
def selectedClippedInterior (p : ℝ) (lo origin : Site (n+3)) (ambientWidth : ℕ)
    (S : Finset (Site (n+3))) : Set (Site (n+3)) :=
  clippedUnionPhysicalInterior
    (width := fun j : S => clippedTripleWidth lo origin ambientWidth (box p) j.val)
    (fun j : S => clippedTripleLower lo origin (box p) j.val) (fun _ _ => true)

/-- A physical selected subset, its recomputed clipped exterior,
and the signed rows supplied by its original terminal prefixes. -/
structure RestoredRichPhysicalBatch (p κ : ℝ) (lo origin : Site (n+3)) (ambientWidth s : ℕ)
    (T : Finset (Site (n+3))) (ω : Environment (n+3)) where
  nonempty : T.Nonempty
  count : defectWitnessFraction (n+3) κ*s/(p*(box p:ℝ)) ≤ (T.card:ℝ)
  disjoint : Pairwise fun i j : T => Disjoint
    (clippedTripleCell (cellSites lo ambientWidth) origin (box p) i.val)
    (clippedTripleCell (cellSites lo ambientWidth) origin (box p) j.val)
  arms : (fromPhysicalExterior (fun j : T => clippedTripleLower lo origin (box p) j.val)
    (fun (_ : T) (_ : Fin (n+3)) => true) ω (cellSites lo ambientWidth : Set (Site (n+3)))
    (triple_batchPhysical_injective lo origin ambientWidth (box p) Subtype.val disjoint)).exteriorLinks.UnionArmedRows
  armCount : ∀ j : T, κ/(2*((n+3:ℕ):ℝ))*(box p:ℝ)^(n+3-1)/((box p:ℝ)*p) ≤ (arms.rows j).card

set_option maxHeartbeats 900000 in
theorem selectedFirstEntries_restoredRichPhysicalBatch
    (p κ : ℝ) (lo origin : Site (n+3)) (ambientWidth s : ℕ)
    (S : Finset (Site (n+3))) (hp : 0 < p) (hκ : 0 < κ) (hs : 0 < s) (hcount : S.card ≤ s)
    (ω : Environment (n+3))
    (hpaths : 2*κ*(s:ℝ)*(box p:ℝ)^(n+2)/(p*(box p:ℝ)) ≤ Fintype.card J)
    (hc : ∀ j : S, cellSites (witnessCellCorner origin (box p) j.val) (box p) ⊆ cellSites lo ambientWidth)
    (hdis : Pairwise fun i j : S => Disjoint
      (clippedTripleCell (cellSites lo ambientWidth) origin (box p) i.val)
      (clippedTripleCell (cellSites lo ambientWidth) origin (box p) j.val))
    (orient : BoxOrientation (cellSites lo ambientWidth) ∅) (P : orient.graph.DirectedAssignment)
    (hP : orient.Realizes ω P)
    (source : J → {a : orient.Label // orient.graph.tail a = none})
    (first : J ↪ orient.erasedArrival (selectedClippedInterior p lo origin ambientWidth S))
    (hfirst : ∀ j, EndsAt (eraseAt (P.next orient.graph)
      (orient.erasedArrival (selectedClippedInterior p lo origin ambientWidth S))) (source j).val (first j).val) :
    ∃ T ⊆ S, Nonempty (RestoredRichPhysicalBatch p κ lo origin ambientWidth s T ω) := by
  classical
  let B := box p
  let ambient := cellSites lo ambientWidth
  let lower (j : S) := clippedTripleLower lo origin B j.val
  let width (j : S) := clippedTripleWidth lo origin ambientWidth B j.val
  let positive (_ : S) (_ : Fin (n+3)) := true
  let inside := selectedClippedInterior p lo origin ambientWidth S
  have hB : 0 < B := NeZero.pos _
  have hB' : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  let hg := triple_batchPhysical_injective lo origin ambientWidth B Subtype.val hdis
  have hsubset : inside ⊆ (ambient : Set (Site (n+3))) :=
    triple_union_subset_ambient lo origin ambientWidth B (fun j : S => j.val)
  let original := fromPhysicalExterior lower positive ω (ambient : Set (Site (n+3))) hg
  obtain ⟨port,hport,hkill⟩ :=
    firstEntries_embed_killingPorts orient ω P hP (fun _ _ => rfl) hg hsubset source first hfirst
  let threshold := κ*(B:ℝ)^(n+2)/(p*(B:ℝ))
  let rich (j : S) := threshold ≤ ((firstEntryPorts port j).card:ℝ)
  let T := S.filter fun y => ∃ hy : y ∈ S, rich ⟨y,hy⟩
  have hcard : (Finset.univ.filter rich).card = T.card := by
    change (S.attach.filter rich).card = _
    rw [Finset.filter_attach',Finset.card_map,Finset.card_attach]
  have hwidth (j : S) (i : Fin (n+3)) : width j i ≤ 3*B :=
    (clippedTripleWidth_bounds lo origin j.val ambientWidth B (hc j) hB i).2
  have hsize : Fintype.card ↥S ≤ s := by simpa only [Fintype.card_coe] using hcount
  have hexp : n+3-1 = n+2 := by omega
  have hh := original.richBoxes_card_lower_of_selectedFirstEntries B s hB (by omega) hwidth hsize
    hp hκ port hkill (by simpa only [hexp] using hpaths)
  simp only [hexp] at hh
  change κ*s/(2*((n+3:ℕ):ℝ)*(3:ℝ)^(n+2)*(p*B)) ≤ ((Finset.univ.filter rich).card:ℝ) at hh
  rw [hcard] at hh
  have hTsize : defectWitnessFraction (n+3) κ*s/(p*(B:ℝ)) ≤ (T.card:ℝ) := by
    unfold defectWitnessFraction
    rw [div_mul_eq_mul_div₀,div_div]
    exact hh
  have hTne : T.Nonempty := by
    have hpositive : 0 < defectWitnessFraction (n+3) κ*s/(p*(B:ℝ)) := by
      unfold defectWitnessFraction
      have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
      have hd' : 0 < (n+3:ℕ) := by omega
      have hdReal : 0 < ((n+3:ℕ):ℝ) := Nat.cast_pos.mpr hd'
      have hden := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hdReal)
        (pow_pos (by norm_num : (0:ℝ) < 3) (n+3-1))
      exact div_pos (mul_pos (div_pos hκ hden) hs') (mul_pos hp hB')
    exact Finset.card_pos.mp (Nat.cast_pos.mp (hpositive.trans_le hTsize))
  letI : Nonempty ↥T := ⟨⟨hTne.choose,hTne.choose_spec⟩⟩
  have hTS : T ⊆ S := Finset.filter_subset _ _
  let sub (j : T) : S := ⟨j.val,hTS j.property⟩
  have hd : Pairwise fun i j : T => Disjoint (clippedTripleCell ambient origin B i.val)
      (clippedTripleCell ambient origin B j.val) := by
    intro i j hij
    have hne : sub i ≠ sub j := by
      intro he
      apply hij
      apply Subtype.ext
      exact congrArg (fun z : S => z.val) he
    exact @hdis (sub i) (sub j) hne
  let hgeom := triple_batchPhysical_injective lo origin ambientWidth B (fun j : T => j.val) hd
  have hrich (j : T) : rich (sub j) := by
    obtain ⟨hj,ha⟩ := (Finset.mem_filter.mp j.property).2
    exact ha
  have hportne (j : T) : (firstEntryPorts port (sub j)).Nonempty := by
    have ht : 0 < threshold := div_pos (mul_pos hκ (pow_pos hB' _)) (mul_pos hp hB')
    exact Finset.card_pos.mp (Nat.cast_pos.mp (ht.trans_le (hrich j)))
  have hgeom' : Function.Injective (fun a : Σ j : T, ClippedGrid (width (sub j)) =>
      clippedSite (lower (sub a.1)) (positive (sub a.1)) a.2) := hgeom
  obtain ⟨arms,harm⟩ := restoredArmedRows_of_selectedFirstEntryPorts
    (I := ↥S) (J := J) (K := ↥T) (width := width) (lower := lower) (positive := positive)
    (region := ambient) orient ω P hP hsubset source first hfirst port hport (fun j => (hkill j).1)
    sub hgeom' hportne
  have har (j : T) :
      κ/(2*((n+3:ℕ):ℝ))*(B:ℝ)^(n+3-1)/((B:ℝ)*p) ≤ (arms.rows j).card := by
    have hcard₀ : ((firstEntryPorts port (sub j)).card:ℝ) ≤ 2*((n+3:ℕ):ℝ)*(arms.rows j).card := by
      exact_mod_cast harm j
    have hpos : 0 < 2*((n+3:ℕ):ℝ) := by positivity
    have hd' := (div_le_iff₀ hpos).mpr ((hrich j).trans (by
      simpa only [mul_comm (2*((n+3:ℕ):ℝ))] using hcard₀))
    rw [hexp,mul_comm (B:ℝ) p,div_mul_eq_mul_div₀,div_div]
    simpa only [threshold,div_div,mul_comm (p*(B:ℝ)) (2*((n+3:ℕ):ℝ))] using hd'
  exact ⟨T,hTS,⟨⟨hTne,hTsize,hd,arms,har⟩⟩⟩

set_option maxHeartbeats 800000 in
/-- A selected physical family with enough original first entries
gives a genuine defect certificate on a rich subset after restoring
the other boxes. Each chosen plane is retained unchanged. -/
theorem selectedFirstEntries_mem_defectWitnessFamily
    (p κ : ℝ) (lo origin : Site (n+3)) (ambientWidth s : ℕ)
    (S : Finset (Site (n+3))) (plane : S → WitnessPlaneSpec n (box p))
    (hp : 0 < p) (hκ : 0 < κ) (hs : 0 < s) (hcount : S.card ≤ s)
    (η : MarkedEnvironment (n+3))
    (hblank : ∀ z, (η z).1 = false → (η z).2 = Matching.straight (n+3))
    (hr : spacingRadius p ≤ box p)
    (hdens : p^(1/5:ℝ)*(box p:ℝ)^2+(box p:ℝ) ≤
       ((spacingQuota p:ℕ):ℝ)*((spacingRadius p:ℕ):ℝ))
    (hpaths : 2*κ*(s:ℝ)*(box p:ℝ)^(n+2)/(p*(box p:ℝ)) ≤ Fintype.card J)
    (hc : ∀ j : S, cellSites (witnessCellCorner origin (box p) j.val) (box p) ⊆ cellSites lo ambientWidth)
    (hdis : Pairwise fun i j : S => Disjoint
      (clippedTripleCell (cellSites lo ambientWidth) origin (box p) i.val)
      (clippedTripleCell (cellSites lo ambientWidth) origin (box p) j.val))
    (hslice : ∀ j : S, rootSliceFails p ⟨cellSites lo ambientWidth,fun _ => false⟩
      (matchingField η) (witnessCellCorner origin (box p) j.val) (hc j) (plane j).row (plane j).axis)
    (hquiet : ∀ j : S, η ∉ witnessSpacingEvent p (witnessCellCorner origin (box p) j.val) (plane j))
    (orient : BoxOrientation (cellSites lo ambientWidth) ∅) (P : orient.graph.DirectedAssignment)
    (hP : orient.Realizes (matchingField η) P)
    (source : J → {a : orient.Label // orient.graph.tail a = none})
    (first : J ↪ orient.erasedArrival (selectedClippedInterior p lo origin ambientWidth S))
    (hfirst : ∀ j, EndsAt (eraseAt (P.next orient.graph)
      (orient.erasedArrival (selectedClippedInterior p lo origin ambientWidth S))) (source j).val (first j).val) :
    ∃ T ⊆ S, ∃ τ : T → WitnessPlaneSpec n (box p), η ∈ DefectWitnessFamily p κ lo origin ambientWidth s T τ := by
  classical
  obtain ⟨T,hTS,⟨rich⟩⟩ := selectedFirstEntries_restoredRichPhysicalBatch p κ lo origin ambientWidth
    s S hp hκ hs hcount (matchingField η) hpaths hc hdis orient P hP source first hfirst
  letI : Nonempty ↥T := ⟨⟨rich.nonempty.choose,rich.nonempty.choose_spec⟩⟩
  let sub (j : T) : S := ⟨j.val,hTS j.property⟩
  let spec (j : T) := plane (sub j)
  have hcell (j : T) := hc (sub j)
  let hgeom := triple_batchPhysical_injective lo origin ambientWidth (box p) (fun j : T => j.val) rich.disjoint
  have hz := witnessDefect_of_unflaggedPhysicalSlices lo origin ambientWidth (fun j : T => j.val) p
    (fun j => (spec j).row) (fun j => (spec j).axis) (fun j => (spec j).property) hp hcell
    η hblank hgeom hr hdens (fun j => (hslice (sub j)).2) (fun j => hquiet (sub j)) rich.arms rich.armCount
  exact ⟨T,hTS,spec,mem_DefectWitnessFamily_of_geom rich.nonempty rich.count hcell rich.disjoint hz⟩

end LorentzMirror.Retention.ClippedProbeScale
