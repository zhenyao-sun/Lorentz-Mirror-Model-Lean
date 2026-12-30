import LorentzMirror.Escape.Retention.PhysicalWitnessExteriorArm
import LorentzMirror.Escape.Retention.ClippedExteriorArmCount

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical

variable {d : ℕ} {I J : Type*} [Fintype I] [Fintype J]
variable {width : I → Fin d → ℕ} {lower : I → Site d} {positive : I → Fin d → Bool}
variable {region : Finset (Site d)}

/-- Recompute armed rows on a selected index family, retaining
the exact terminal-prefix certificate for every counted port. -/
theorem restoredArmedRows_of_selectedFirstEntryPorts {K : Type*} [Fintype K]
    (B : BoxOrientation region ∅) (ω : Environment d)
    (P : B.graph.DirectedAssignment) (hP : B.Realizes ω P)
    (hregion : clippedUnionPhysicalInterior (width := width) lower positive ⊆ (region : Set (Site d)))
    (source : J → {a : B.Label // B.graph.tail a = none})
    (first : J ↪ B.erasedArrival (clippedUnionPhysicalInterior (width := width) lower positive))
    (hfirst : ∀ j, EndsAt
      (eraseAt (P.next B.graph) (B.erasedArrival (clippedUnionPhysicalInterior (width := width) lower positive)))
      (source j).val (first j).val)
    (port : J ↪ BoundaryLabel width)
    (hport : ∀ j, boundaryPhysicalState lower positive (port j) = reverseState (B.travel (first j).val))
    (hboundary : ∀ j, ClippedBoundary (lower (port j).1.1) (positive (port j).1.1) ((port j).1.2,(port j).2))
    (subfamily : K → I)
    (hgeom : Function.Injective (fun a : Σ j : K, ClippedGrid (width (subfamily j)) =>
      clippedSite (lower (subfamily a.1)) (positive (subfamily a.1)) a.2))
    (hn : ∀ j, (firstEntryPorts port (subfamily j)).Nonempty) :
    ∃ arms : (fromPhysicalExterior (lower ∘ subfamily) (positive ∘ subfamily)
      ω (region : Set (Site d)) hgeom).exteriorLinks.UnionArmedRows,
      ∀ j, (firstEntryPorts port (subfamily j)).card ≤ 2*d*(arms.rows j).card := by
  classical
  let report := fromPhysicalExterior (lower ∘ subfamily) (positive ∘ subfamily) ω (region : Set (Site d)) hgeom
  let ports (j : K) := firstEntryPorts port (subfamily j)
  have hsub : clippedUnionPhysicalInterior (width := fun j => width (subfamily j))
      (lower ∘ subfamily) (positive ∘ subfamily) ⊆ clippedUnionPhysicalInterior (width := width) lower positive := by
    rintro _ ⟨⟨j,x⟩,rfl⟩
    exact ⟨⟨subfamily j,x⟩,rfl⟩
  have hm (j : K) (a : ClippedGrid (width (subfamily j)) × Port d) (ha : a ∈ ports j) :
      ∃ i, port i = (⟨subfamily j,a.1⟩,a.2) := by
    simpa only [ports,firstEntryPorts,Finset.mem_filter,Finset.mem_univ,true_and] using ha
  have hb (j : K) (a) (ha : a ∈ ports j) : ClippedBoundary (lower (subfamily j)) (positive (subfamily j)) a := by
    obtain ⟨i,hi⟩ := hm j a ha
    have hh := hboundary i
    rwa [hi] at hh
  have hk (j : K) (a) (ha : a ∈ ports j) : report.link (⟨j,a.1⟩,a.2) = none := by
    obtain ⟨i,hi⟩ := hm j a ha
    apply keeps_firstEntryArm_after_restoring B ω P hP _ hsub hregion hgeom (source i) (first i).val (hfirst i)
    have hh := hport i
    rwa [hi] at hh
  exact report.signedArmedRows_of_killingPorts ports hn hb hk

/-- The original distinct exterior prefixes produce a large retained
subfamily of armed boxes. The links are recomputed after restoring
every box outside that subfamily. -/
theorem firstEntries_restoredArmedBatch
    (B : BoxOrientation region ∅) (ω : Environment d)
    (P : B.graph.DirectedAssignment) (hP : B.Realizes ω P)
    (hchart : ∀ j i, positive j i = true)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hsub : clippedUnionPhysicalInterior (width := width) lower positive ⊆ (region : Set (Site d)))
    (source : J → {a : B.Label // B.graph.tail a = none})
    (first : J ↪ B.erasedArrival (clippedUnionPhysicalInterior (width := width) lower positive))
    (hfirst : ∀ j, EndsAt
      (eraseAt (P.next B.graph) (B.erasedArrival (clippedUnionPhysicalInterior (width := width) lower positive)))
      (source j).val (first j).val)
    (W s : ℕ) (hW : 0 < W) (hd : 0 < d)
    (hwidth : ∀ j i, width j i ≤ 3*W) (hs : Fintype.card I ≤ s)
    {p κ : ℝ} (hp : 0 < p) (hκ : 0 < κ)
    (hpaths : 2*κ*s*(W:ℝ)^(d-1)/(p*W) ≤ Fintype.card J) :
    ∃ S : Finset I, κ*s/(2*(d:ℝ)*(3:ℝ)^(d-1)*(p*W)) ≤ (S.card:ℝ) ∧
      ∃ hgeom' : Function.Injective (fun a : Σ j : S, ClippedGrid (width j.val) =>
          clippedSite (lower a.1.val) (positive a.1.val) a.2),
      ∃ arms : (fromPhysicalExterior (fun j : S => lower j.val) (fun j : S => positive j.val)
        ω (region : Set (Site d)) hgeom').exteriorLinks.UnionArmedRows,
      ∀ j, κ/(2*d)*(W:ℝ)^(d-1)/((W:ℝ)*p) ≤ (arms.rows j).card := by
  classical
  let exterior := fromPhysicalExterior lower positive ω (region : Set (Site d)) hgeom
  obtain ⟨port,hport,hkill⟩ := firstEntries_embed_killingPorts B ω P hP hchart hgeom hsub source first hfirst
  let threshold := κ*(W:ℝ)^(d-1)/(p*W)
  let S : Finset I := Finset.univ.filter fun j => threshold ≤ ((firstEntryPorts port j).card:ℝ)
  have hS : κ*s/(2*(d:ℝ)*(3:ℝ)^(d-1)*(p*W)) ≤ (S.card:ℝ) :=
    exterior.richBoxes_card_lower_of_selectedFirstEntries W s hW hd hwidth hs hp hκ port hkill hpaths
  let up : (Σ j : S, ClippedGrid (width j.val)) → (Σ j, ClippedGrid (width j)) :=
    fun a => ⟨a.1.val,a.2⟩
  have hinj : Function.Injective up := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have hb : a = b := Subtype.ext (congrArg Sigma.fst he)
    subst b
    exact congrArg (Sigma.mk a) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  have hgeom' : Function.Injective (fun a : Σ j : S, ClippedGrid (width j.val) =>
      clippedSite (lower a.1.val) (positive a.1.val) a.2) := hgeom.comp hinj
  have hsub' : clippedUnionPhysicalInterior (width := fun j : S => width j.val)
      (fun j : S => lower j.val) (fun j : S => positive j.val) ⊆
      clippedUnionPhysicalInterior (width := width) lower positive := by
    rintro _ ⟨a,rfl⟩
    exact ⟨up a,rfl⟩
  let report := fromPhysicalExterior (fun j : S => lower j.val) (fun j : S => positive j.val)
    ω (region : Set (Site d)) hgeom'
  let ports (j : S) := firstEntryPorts port j.val
  have hr (j : S) : threshold ≤ ((ports j).card:ℝ) := (Finset.mem_filter.mp j.property).2
  have hposW : 0 < (W:ℝ) := Nat.cast_pos.mpr hW
  have ht : 0 < threshold := by dsimp [threshold]; positivity
  have hn (j : S) : (ports j).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (ht.trans_le (hr j)))
  have hm (j : S) (a : ClippedGrid (width j.val) × Port d) (ha : a ∈ ports j) :
      ∃ i, port i = (⟨j.val,a.1⟩,a.2) := by
    simpa only [ports,firstEntryPorts,Finset.mem_filter,Finset.mem_univ,true_and] using ha
  have hb (j : S) (a) (ha : a ∈ ports j) : ClippedBoundary (lower j.val) (positive j.val) a := by
    obtain ⟨i,hi⟩ := hm j a ha
    have hh := hkill i
    rw [hi] at hh
    exact hh.1
  have hk (j : S) (a) (ha : a ∈ ports j) : report.link (⟨j,a.1⟩,a.2) = none := by
    obtain ⟨i,hi⟩ := hm j a ha
    apply keeps_firstEntryArm_after_restoring B ω P hP _ hsub' hsub hgeom'
      (source i) (first i).val (hfirst i)
    have hh := hport i
    rw [hi] at hh
    exact hh
  obtain ⟨arms,harm⟩ := report.signedArmedRows_of_killingPorts ports hn hb hk
  refine ⟨S,hS,hgeom',arms,?_⟩
  intro j
  have hh : ((ports j).card:ℝ) ≤ 2*(d:ℝ)*(arms.rows j).card := by exact_mod_cast harm j
  have hD : 0 < (2:ℝ)*d := by exact_mod_cast (show 0 < 2*d by positivity)
  have hdiv := (div_le_iff₀ hD).mpr ((hr j).trans (by simpa only [mul_comm (2*(d:ℝ))] using hh))
  convert hdiv using 1
  dsimp [threshold]
  field_simp

end LorentzMirror.Retention.ClippedUnionExterior
