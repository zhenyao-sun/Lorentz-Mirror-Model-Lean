import LorentzMirror.Affine.BoxFaceRows
import LorentzMirror.Moments.PhysicalProjectedDual

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments Retention DirectedNetwork

noncomputable section

variable {d B S : ℕ}

def boxFaceLink (j : BoxFaceIndex d S) : GridLink d :=
  if j.2.val = 0 then (boxRowSite j.1 1,(j.1.1,false))
  else (boxRowSite j.1 j.2.val,(j.1.1,true))

theorem boxFaceLink_tail_mem (j : BoxFaceIndex d S) (hS : 0 < S) :
    (boxFaceLink j).1 ∈ Moments.CutVolume.cellSites (0 : Site d) S := by
  unfold boxFaceLink
  split
  · exact boxRowSite_inside j.1 (by decide) hS
  · exact boxRowSite_inside j.1 (by omega) (by have := j.2.isLt; omega)

theorem boxFaceLink_head_lower (j : BoxFaceIndex d S) (hj : j.2.val = 0) :
    (boxFaceLink j).head = (boxFaceIndex d S j).1 := by
  have h := boxRowSite_succ j.1 0
  change boxRowSite j.1 1 = boxRowSite j.1 0 + Port.displacement (j.1.1,true) at h
  simp only [boxFaceLink,hj,ite_true,GridLink.head]
  change boxRowSite j.1 1 + Port.displacement (j.1.1,false) = boxRowSite j.1 j.2.val
  rw [h,hj,show Port.displacement (j.1.1,false) = -Port.displacement (j.1.1,true)
    from Port.displacement_opposite (j.1.1,true),add_neg_cancel_right]

theorem boxFaceLink_head_positive (j : BoxFaceIndex d S) (hj : j.2.val ≠ 0) :
    (boxFaceLink j).head = boxRowSite j.1 (j.2.val+1) := by
  simpa only [boxFaceLink,hj,ite_false,GridLink.head] using (boxRowSite_succ j.1 j.2.val).symm

/-- Orient the incoming edge from its physical interior cell toward
ground, without changing its positive-coordinate face label. -/
theorem boxFaceLink_positiveFace (j : BoxFaceIndex d S) :
    (if (boxFaceLink j).2.2 then (boxFaceLink j).1 else (boxFaceLink j).head,
      (boxFaceLink j).2.1) = boxFaceIndex d S j := by
  by_cases hj : j.2.val = 0
  · have hh := boxFaceLink_head_lower j hj
    split
    · rename_i hs
      simp [boxFaceLink,hj] at hs
    · exact Prod.ext hh (by simp [boxFaceLink,hj,boxFaceIndex])
  · simp [boxFaceLink,hj,boxFaceIndex]

def boxFaceLinkEmbedding : BoxFaceIndex d S ↪ GridLink d :=
  ⟨boxFaceLink,fun a b h => (boxFaceIndex d S).injective
    ((boxFaceLink_positiveFace a).symm.trans (h ▸ boxFaceLink_positiveFace b))⟩

theorem boxFaceLink_drop (j : BoxFaceIndex d S) (t : Site d → ℝ) :
    (if j.2.val = 0 then 1 else -1) * (t (boxFaceLink j).head - t (boxFaceLink j).1) =
      faceDrop t (boxFaceIndex d S j) := by
  unfold faceDrop
  change _ = t (boxRowSite j.1 j.2.val) - t (boxRowSite j.1 j.2.val + Port.displacement (j.1.1,true))
  rw [← boxRowSite_succ]
  by_cases hj : j.2.val = 0
  · rw [if_pos hj,boxFaceLink_head_lower j hj]
    simp only [boxFaceLink,hj,ite_true,one_mul,boxFaceIndex,Nat.zero_add]
    change t (boxRowSite j.1 j.2.val) - t (boxRowSite j.1 1) = _
    rw [hj]
  · rw [if_neg hj,boxFaceLink_head_positive j hj]
    simp only [boxFaceLink,hj,ite_false,neg_mul,one_mul,neg_sub]

/-- The complete positive rows cancel the constant ideal mean
exactly. The extended test vanishes outside the two outer faces. -/
theorem boxFace_centered_pair
    (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (O : V.Orientation ω core) (origin : Site d) (hB : 0 < B) [NeZero S]
    (hbox : V.sites = Moments.CutVolume.cellSites origin (B*S))
    (w : V.Arrow ω core O → ℝ) (test : Site d → ℝ)
    (hzero : ∀ q, q ∉ Moments.CutVolume.cellSites (0 : Site d) S → test q = 0)
    (μ : Fin d → ℝ) :
    (∑ e ∈ (V.directed ω core O).regularEdges, w e *
      (siteTest V origin B test (V.tail ω core e.val) - siteTest V origin B test (V.head ω core e.val))) =
    ∑ j : BoxFaceIndex d S,
      (actualGridFlux V ω core O origin B w (boxFaceIndex d S j) - (B : ℝ)^(d-1)*μ j.1.1) *
        faceDrop test (boxFaceIndex d S j) := by
  have hB' : (0 : ℤ) < B := by exact_mod_cast hB
  rw [← pair_actualGridFlux V ω core O origin B hB' (Finset.univ.map (boxFaceIndex d S))
    (boxRows_cover_actualGridFlux V ω core O origin hB hbox) w test,Finset.sum_map]
  simp only [sub_mul,Finset.sum_sub_distrib]
  suffices he : (∑ j : BoxFaceIndex d S, (B : ℝ)^(d-1)*μ j.1.1 * faceDrop test (boxFaceIndex d S j)) = 0 by
    rw [he,sub_zero]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro r _
  change (∑ j : Fin (S+1), ((B : ℝ)^(d-1)*μ r.1) * faceDrop test (boxFaceIndex d S (r,j))) = 0
  rw [← Finset.mul_sum]
  have he (j : Fin (S+1)) : faceDrop test (boxFaceIndex d S (r,j)) =
      test (boxRowSite r j.val) - test (boxRowSite r (j.val+1)) := by
    unfold faceDrop
    rw [boxRowSite_succ]
    rfl
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun j => test (boxRowSite r j) - test (boxRowSite r (j+1))),
    sum_cell_drops,hzero _ (boxRowSite_outside_lower r),hzero _ (boxRowSite_outside_upper r),sub_self,mul_zero]

def boxFaceLinks (d S : ℕ) : Finset (GridLink d) :=
  Finset.univ.map (boxFaceLinkEmbedding (d := d) (S := S))

def boxFaceLinkEquiv (d S : ℕ) : BoxFaceIndex d S ≃ boxFaceLinks d S :=
  (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm.trans
    (Finset.equivMap boxFaceLinkEmbedding Finset.univ)

theorem boxFaceLinkEquiv_val (j : BoxFaceIndex d S) :
    (boxFaceLinkEquiv d S j).val = boxFaceLink j := rfl

/-- The full-row centered signed action on an actual network is
bounded by the projected face energy, with exactly the physical
post-cut weights used by the route comparison. -/
theorem projected_box_centered_action_le
    (b n top : ℕ) (hb : 3 ≤ b) [NeZero B] [NeZero S]
    (base : Site (n+3) → Prop) (roots : Finset (Site (n+3)))
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    (hroots : ∀ x, (tileParent b)^[top] x ∈ roots ↔ x ∈ Moments.CutVolume.cellSites (0 : Site (n+3)) S)
    {V : Moments.CutVolume (n+3)} {ω : Environment (n+3)} {mark : Site (n+3) → Bool}
    (X : V.PhysicalCellMeans ω mark B (physicalTileFrontier b top base roots top))
    (hbox : V.sites = Moments.CutVolume.cellSites X.origin (B*S))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ roots ∧
      z ∈ Moments.CutVolume.cellSites (scaledCellCorner X.origin B x) B)
    (minPorts : ℝ) (hPorts : 0 < minPorts)
    (shared : ∀ (i j : ↥(physicalTileFrontier b top base roots top)) a,
      j.val = GridLink.head (i.val,(a,true)) → minPorts ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b top base roots top)) (v : Port (n+3)),
      (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      minPorts ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (O : V.Orientation ω X.core) (u : V.Interior ω X.core → ℝ) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) {η : Environment (n+3)}
    (O' : V.Orientation η X.core) (w : V.Arrow η X.core O' → ℝ) (μ : Fin (n+3) → ℝ) :
    let links := boxFaceLinks (n+3) S
    let e := boxFaceLinkEquiv (n+3) S
    let hl : ∀ f ∈ links, (tileParent b)^[top] f.1 ∈ roots := fun f hf => by
      rw [show f = boxFaceLink (e.symm ⟨f,hf⟩) from (congrArg Subtype.val (e.apply_symm_apply ⟨f,hf⟩)).symm]
      exact (hroots _).mpr (boxFaceLink_tail_mem _ (NeZero.pos S))
    let q := retainedProjection (show 0 < b by omega)
      (show 3 ≤ b^(n+3) from hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
      base roots hgood
    let level := fun f : links =>
      let left := (q ⟨f.val.1, hl _ f.property⟩).level
      if hy : (tileParent b)^[top] f.val.head ∈ roots then
        max left (q ⟨f.val.head, hy⟩).level
      else left
    let W := fun j : BoxFaceIndex (n+3) S => (b : ℝ)^((2*(n+3)+1)*level (e j))
    let D := fun x : Site (n+3) =>
      if hx : (tileParent b)^[top] x ∈ roots then X.mean u (q ⟨x, hx⟩).target else 0
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2
    let G := V.directed ω X.core O
    let F := actualGridFlux V η X.core O' X.origin B w
    (∑ a ∈ (V.directed η X.core O').regularEdges, w a * (siteTest V X.origin B D (V.tail η X.core a.val) -
        siteTest V X.origin B D (V.head η X.core a.val)))^2 ≤
      (16 * (n+3 : ℝ) * ((10*Q+20)/minPorts) * G.energy u) *
        (∑ j, W j * (F (boxFaceIndex (n+3) S j) - (B : ℝ)^(n+2)*μ j.1.1)^2) := by
  intro links e hl q level W D Q G F
  let score (j : BoxFaceIndex (n+3) S) :=
    F (boxFaceIndex (n+3) S j) - (B : ℝ)^(n+2)*μ j.1.1
  let sign (j : BoxFaceIndex (n+3) S) : ℝ := if j.2.val = 0 then 1 else -1
  let flow (f : links) := sign (e.symm f)*score (e.symm f)
  have hzero (x : Site (n+3)) (hx : x ∉ Moments.CutVolume.cellSites (0 : Site (n+3)) S) :
      D x = 0 := dif_neg (fun hh => hx ((hroots x).mp hh))
  rw [boxFace_centered_pair V η X.core O' X.origin (NeZero.pos B) hbox w D hzero μ]
  have hbound := X.physicalProjected_dual b n top hb base roots hgood links hl volume
    minPorts hPorts shared outer O u hh expand flow
  change (∑ f : links, flow f * (D f.val.head - D f.val.1))^2 ≤ _ at hbound
  rw [← e.sum_comp (fun f => flow f * (D f.val.head - D f.val.1))] at hbound
  have hs (j : BoxFaceIndex (n+3) S) :
      flow (e j) * (D (e j).val.head - D (e j).val.1) =
        score j * faceDrop D (boxFaceIndex (n+3) S j) := by
    simp only [flow,Equiv.symm_apply_apply]
    change sign j * score j * (D (boxFaceLink j).head - D (boxFaceLink j).1) = _
    rw [mul_comm (sign j) (score j),mul_assoc]
    exact congrArg (score j * ·) (boxFaceLink_drop j D)
  simp only [hs] at hbound
  change _ ≤ (16 * (n+3 : ℝ) * ((10*Q+20)/minPorts) * G.energy u) *
    ∑ f : links, (b : ℝ)^((2*(n+3)+1)*level f)*(flow f)^2 at hbound
  rw [← e.sum_comp (fun f => (b : ℝ)^((2*(n+3)+1)*level f)*(flow f)^2)] at hbound
  have hr (j : BoxFaceIndex (n+3) S) : (flow (e j))^2 = (score j)^2 := by
    simp only [flow,Equiv.symm_apply_apply,sign]
    split <;> ring
  rw [show n+3-1 = n+2 by omega]
  simpa only [hr,W,score,F] using hbound

end
end LorentzMirror.Affine.CutVolume
