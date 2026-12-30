import LorentzMirror.Affine.BoxProjectedTest
import LorentzMirror.Affine.UnsignedPhysicalDualBudget

open scoped Classical BigOperators

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

/-- On any realization of the unsigned report, the routed term in the
four-term estimate is the signed physical face flow tested against
the same reference-cell projection as the deviation and trace. -/
theorem markedCellProjection_route_le
    {n B b top S : ℕ} [NeZero B] [NeZero S]
    (hb : 3 ≤ b) (base : Site (n+3) → Prop) (roots : Finset (Site (n+3)))
    (hgood : ∀ t ∈ roots, physicalTileGood b base top t)
    (hroots : ∀ x, (tileParent b)^[top] x ∈ roots ↔ x ∈ cellSites (0 : Site (n+3)) S)
    {V : Moments.CutVolume (n+3)} {ω η : Environment (n+3)} {mark : Site (n+3) → Bool}
    (X : V.PhysicalCellMeans ω mark B (physicalTileFrontier b top base roots top))
    (hbox : V.sites = cellSites X.origin (B*S))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (minPorts : ℝ) (hPorts : 0 < minPorts)
    (shared : ∀ (i j : ↥(physicalTileFrontier b top base roots top)) a,
      j.val = GridLink.head (i.val,(a,true)) → minPorts ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b top base roots top)) (v : Port (n+3)),
      (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      minPorts ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (H : SameUnsignedExposure V ω η X.core)
    (cell : V.Interior ω X.core → physicalTileFrontier b top base roots top)
    (hmem : ∀ x, x.val.val ∈ cellSites (X.corner (cell x)) B)
    (O₀ : V.Orientation ω X.core) (O : V.Orientation η X.core)
    {h : ℝ} (hh : 0 < h) (expand : X.Expands h)
    (w : V.Arrow η X.core O → ℝ) (μ : Fin (n+3) → ℝ)
    (t : V.Interior η X.core → ℝ) :
    let P := markedCellProjection X cell
    let v := P (t ∘ H.interiorEquiv) ∘ H.interiorEquiv.symm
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
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2
    let G := V.directed η X.core O
    let F := actualGridFlux V η X.core O X.origin B w
    (∑ a ∈ G.regularEdges, w a * (zeroExtend v (G.tail a) - zeroExtend v (G.head a)))^2 ≤
      (16*(n+3 : ℝ)*((10*Q+20)/minPorts) *
        (∑ j, W j * (F (boxFaceIndex (n+3) S j) - (B : ℝ)^(n+2)*μ j.1.1)^2)) * G.energy t := by
  intro P v links e hl q level W Q G F
  let D := fun x : Site (n+3) =>
    if hx : (tileParent b)^[top] x ∈ roots then X.mean (t ∘ H.interiorEquiv) (q ⟨x,hx⟩).target else 0
  have htest (x : V.Interior η X.core) :
      v x = D (gridCell X.origin (B : ℤ) x.val.val) :=
    markedCellProjection_boxTest (by omega) _ base roots hgood X H cell hmem t x
  have hend (a : V.Jump η X.core) : zeroExtend v (V.activeTail η X.core a) =
      siteTest V X.origin B D (V.tail η X.core a) := by
    unfold Moments.CutVolume.activeTail
    split
    · next x hx =>
      exact (htest ⟨x,⟨a,hx⟩⟩).trans (congrArg (siteTest V X.origin B D) hx.symm)
    · next y hy =>
      exact congrArg (siteTest V X.origin B D) hy.symm
  have ha (a : V.Arrow η X.core O) : zeroExtend v (G.tail a) =
      siteTest V X.origin B D (V.tail η X.core a.val) := hend a.val
  have hb' (a : V.Arrow η X.core O) : zeroExtend v (G.head a) =
      siteTest V X.origin B D (V.head η X.core a.val) := hend (V.reverseJump η X.core a.val)
  have he := H.pull_energy O (t ∘ H.interiorEquiv)
  have heq : (t ∘ H.interiorEquiv) ∘ H.interiorEquiv.symm = t := by funext x; simp
  rw [heq] at he
  have he' : (V.directed ω X.core O₀).energy (t ∘ H.interiorEquiv) = G.energy t := by
    calc
      _ = (V.directed ω X.core (H.pullOrientation O)).energy (t ∘ H.interiorEquiv) :=
        energyPair_eq_of_orientation V ω X.core O₀ (H.pullOrientation O) _ _
      _ = _ := he.symm
  simp_rw [ha,hb']
  have hr := projected_box_centered_action_le b n top hb base roots hgood hroots X hbox volume minPorts
    hPorts shared outer O₀ (t ∘ H.interiorEquiv) hh expand O w μ
  dsimp only at hr
  change _ ≤ (16*(n+3 : ℝ)*((10*Q+20)/minPorts)*(V.directed ω X.core O₀).energy (t ∘ H.interiorEquiv)) *
    (∑ j, W j * (F (boxFaceIndex (n+3) S j) - (B : ℝ)^(n+2)*μ j.1.1)^2) at hr
  rw [he'] at hr
  exact hr.trans_eq (by ring)

end
end LorentzMirror.Affine.Raw
