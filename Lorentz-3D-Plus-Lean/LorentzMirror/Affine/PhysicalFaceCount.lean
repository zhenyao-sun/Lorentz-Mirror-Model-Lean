import LorentzMirror.Affine.FaceExteriorCount
import LorentzMirror.Affine.PhysicalMarkGraph
import LorentzMirror.Affine.ExteriorReports

open Set

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {V : CutVolume d} {ω : Environment d} {core : Finset (Site d)}

def IsPhysicalFaceRoot {axis : Fin d} {plane : ℤ} (field : Site d → Bool)
    (r : FaceRoot V axis plane) : Prop :=
  MidpointFirst field r.bond axis false r.endpoint₁.1.val ∧
    MidpointFirst field r.bond axis true r.endpoint₂.1.val

def PhysicalNear {axis : Fin d} {plane : ℤ} (field : Site d → Bool) (K : ℕ)
    (r : FaceRoot V axis plane) (x : VolumeSite V) : Prop :=
  r.endpoint₁.1 ∈ physicalBall V field x K ∨ r.endpoint₂.1 ∈ physicalBall V field x K

/-- Every physical discovery has a bounded walk to an actual midpoint
endpoint, classified by the first hit on its half-line. Since first hits
are unique, the two reference face roots are independent of the other
sampled window and of the order of their adaptive queries. -/
theorem transcript_discovery_face_window (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (axis : Fin d) (plane : ℤ) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (flags : List Bool)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ axis K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ axis K) flags))
    (r₁ r₂ : FaceRoot V axis plane)
    (h₁ : IsPhysicalFaceRoot (fun x => (η x).1) r₁) (h₂ : IsPhysicalFaceRoot (fun x => (η x).1) r₂)
    (hb₁ : r₁.bond = lo₁) (hb₂ : r₂.bond = lo₂)
    (x : VolumeSite V) (hx : x.val ∈ transcriptErased cutoff (initial lo₁ lo₂ axis K) flags) :
    PhysicalNear (fun x => (η x).1) K r₁ x ∨ PhysicalNear (fun x => (η x).1) K r₂ x := by
  obtain ⟨r, hr, w, hw⟩ := physical_markGraph_discovery_walk V cutoff lo₁ lo₂ axis K hc η flags
    hfield hreport hintact x hx
  obtain ⟨lo, hlo, b, hb⟩ := transcriptRoot_first cutoff lo₁ lo₂ axis K hc flags _ hreport r.val hr
  have hn := physicalBall_mono V (fun x => (η x).1) x
    ((SimpleGraph.Walk.length_reverse w).symm ▸ hw) (physicalBall_walk w.reverse)
  rcases hlo with rfl | rfl
  · left
    cases b
    · exact Or.inl (Subtype.ext (hb.unique (hb₁ ▸ h₁.1)) ▸ hn)
    · exact Or.inr (Subtype.ext (hb.unique (hb₁ ▸ h₁.2)) ▸ hn)
  · right
    cases b
    · exact Or.inl (Subtype.ext (hb.unique (hb₂ ▸ h₂.1)) ▸ hn)
    · exact Or.inr (Subtype.ext (hb.unique (hb₂ ▸ h₂.2)) ▸ hn)

/-- A cross-window exterior link with two core witnesses in the common
physical balls. The erased set may depend on the sampled root pair. -/
def PhysicalCrossWindow {axis : Fin d} {plane : ℤ} (field : Site d → Bool)
    (region : Finset (Site d)) (K : ℕ) (r t : FaceRoot V axis plane) : Prop :=
  ∃ (erased : Finset (Site d)) (x y : V.PortAt), ErasedRoute V ω erased x y ∧
    x.1.val ∈ core ∧ y.1.val ∈ core ∧ V.Active ω (.inl x) ∧
    x.1.val ∈ region ∧ y.1.val ∈ region ∧
    PhysicalNear field K r x.1 ∧ PhysicalNear field K t y.1

/-- The actual finite exterior selector gives a counted link whenever
the selected active endpoints survive in their respective core windows. -/
theorem physicalCrossWindow_of_selectedExterior
    {axis : Fin d} {plane : ℤ} {r t : FaceRoot V axis plane}
    {field : Site d → Bool} {region erased : Finset (Site d)} {K : ℕ}
    {allowed : Site d → Site d → Prop} {x y : V.PortAt}
    (hs : selectedExterior V ω erased allowed = some (x,y))
    (hwindow : ∀ (a b : V.PortAt), allowed a.1.val b.1.val →
      PhysicalNear field K r a.1 ∧ PhysicalNear field K t b.1)
    (hx : x.1.val ∈ core) (hy : y.1.val ∈ core) (ha : V.Active ω (.inl x))
    (hxr : x.1.val ∈ region) (hyr : y.1.val ∈ region) :
    PhysicalCrossWindow (ω := ω) (core := core) field region K r t := by
  obtain ⟨_,_,hw,e,he,hf⟩ := selectedExterior_sound V ω erased allowed hs
  obtain ⟨h₁,h₂⟩ := hwindow x y hw
  exact ⟨erased,x,y,⟨e,he,hf⟩,hx,hy,ha,hxr,hyr,h₁,h₂⟩

def physicalJumpReaches {axis : Fin d} {plane : ℤ} (field : Site d → Bool)
    (K : ℕ) (r : FaceRoot V axis plane) (j : V.Jump ω core) : Prop :=
  ∃ x : V.PortAt, j.val.val = .inl x ∧ PhysicalNear field K r x.1

noncomputable def physicalCrossPairs {R : Type*} [Fintype R] {axis : Fin d} {plane : ℤ}
    (root : R → FaceRoot V axis plane) (field : Site d → Bool)
    (region : Finset (Site d)) (K : ℕ) : Finset (R × R) := by
  classical
  exact ((Finset.univ : Finset R) ×ˢ Finset.univ).filter fun rt =>
    PhysicalCrossWindow (ω := ω) (core := core) field region K (root rt.1) (root rt.2)

/-- A single defective mark can affect only the common bounded
window fibres of that mark. This counts face roots even when their
transcripts and erased sets vary independently. -/
theorem physicalFace_defect_count {R : Type*} [DecidableEq R] {axis : Fin d} {plane : ℤ}
    (roots : Finset R) (root : R → FaceRoot V axis plane)
    (hinj : Set.InjOn (fun r => (root r).bond) (roots : Set R))
    (field : Site d → Bool) (defects : Finset (VolumeSite V)) (K : ℕ) :
    letI := Classical.propDecidable
    (roots.filter (fun r => ∃ x ∈ defects, PhysicalNear field K (root r) x)).card ≤
      defects.card * ((2 * d + 1)^K * (2 * d)) := by
  classical
  let fiber (x : VolumeSite V) := physicalFaceFiber field roots root x K
  calc
    _ ≤ (defects.biUnion fiber).card := by
      apply Finset.card_le_card
      intro r hr
      simp only [Finset.mem_filter] at hr
      obtain ⟨hroot,x,hx,hnear⟩ := hr
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hroot,hnear⟩⟩
    _ ≤ ∑ x ∈ defects, (fiber x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ defects, (2 * d + 1)^K * (2 * d) := Finset.sum_le_sum fun x _ =>
      physicalFaceRootFiber_card field roots root hinj x K
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

noncomputable def selectedSamePathPairs (V : CutVolume d) (ω : Environment d)
    (core region : Finset (Site d)) : Finset
      ((↥(selectedFaceJumps (V := V) (ω := ω) (core := core) region)) ×
       (↥(selectedFaceJumps (V := V) (ω := ω) (core := core) region))) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun jk =>
    Affine.CutVolume.fullPathLabel V ω core jk.1.val = Affine.CutVolume.fullPathLabel V ω core jk.2.val

theorem physicalCrossPairs_card {R : Type*} [DecidableEq R] [Fintype R]
    {axis : Fin d} {plane : ℤ} (root : R → FaceRoot V axis plane)
    (hinj : Function.Injective (fun r => (root r).bond))
    (field : Site d → Bool) (region : Finset (Site d)) (K : ℕ) :
    (physicalCrossPairs (ω := ω) (core := core) root field region K).card ≤
      ((2 * d + 1)^K * (2 * d))^2 * (selectedSamePathPairs V ω core region).card := by
  classical
  let J := selectedFaceJumps (V := V) (ω := ω) (core := core) region
  let path (j : J) := Affine.CutVolume.fullPathLabel V ω core j.val
  let touches (r : R) (j : J) := physicalJumpReaches field K (root r) j.val
  let M := (2 * d + 1)^K * (2 * d)
  have hsub : physicalCrossPairs (ω := ω) (core := core) root field region K ⊆ linkedRootPairs path touches := by
    intro rt hrt
    obtain ⟨erased, x, y, he, hx, hy, ha, hxr, hyr, hr, ht⟩ := (Finset.mem_filter.mp hrt).2
    obtain ⟨j, l, hj, hl, hlabel⟩ := erased_route_core_jump_witness he hx hy ha
    have hjr : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hj, hxr⟩
    have hlr : l ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hl, hyr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      ⟨⟨j, hjr⟩, ⟨l, hlr⟩, hlabel, ⟨x, hj, hr⟩, ⟨y, hl, ht⟩⟩⟩
  apply (Finset.card_le_card hsub).trans
  have hf (j : J) : (rootFiber touches j).card ≤ M := by
    cases hj : j.val.val.val with
    | inr t => simp [rootFiber, touches, physicalJumpReaches, hj, M]
    | inl x =>
      have hh : rootFiber touches j = physicalFaceFiber field Finset.univ root x.1 K := by
        ext r
        simp only [rootFiber, physicalFaceFiber, Finset.mem_filter, Finset.mem_univ, true_and,
          touches, physicalJumpReaches, hj]
        constructor
        · rintro ⟨y, hxy, hnear⟩
          cases Sum.inl.inj hxy
          exact hnear
        · intro hnear
          exact ⟨x, rfl, hnear⟩
      rw [hh]
      exact physicalFaceRootFiber_card field Finset.univ root hinj.injOn x.1 K
  have he := linkedRootPairs_card_le path touches M hf
  convert he using 2
  congr 1

theorem normalized_physicalCrossPairs {R : Type*} [DecidableEq R] [Fintype R]
    {axis : Fin d} {plane : ℤ} (root : R → FaceRoot V axis plane)
    (hinj : Function.Injective (fun r => (root r).bond))
    (field : Site d → Bool) (region : Finset (Site d)) (K : ℕ) :
    ((physicalCrossPairs (ω := ω) (core := core) root field region K).card : ℝ) /
        (Fintype.card R : ℝ)^2 ≤
      (((2 * d + 1)^K * (2 * d) : ℕ) : ℝ)^2 *
        (((selectedSamePathPairs V ω core region).card : ℝ) / (Fintype.card R : ℝ)^2) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast physicalCrossPairs_card (ω := ω) (core := core) root hinj field region K

end LorentzMirror.Affine.Raw
