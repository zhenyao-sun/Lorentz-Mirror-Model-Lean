import LorentzMirror.Homogenization.RareRoot.AnchorGeometry
import LorentzMirror.Moments.ProjectedRoutes

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b : ℕ}

/-- The selected anchor base cells in neighboring coarse cells are
connected by a simple retained-cell path in their two common-scale
ancestors. The path has a deterministic volume bound. The cell
coordinates here are rebased to the level-J digit chart. -/
theorem zeroCutAnchor_nearby_cell_path {n B : ℕ} [NeZero B] (hb : 3 ≤ b)
    (L K M slope : ℝ) (mark : Site (n+3) → Bool) (ω : Environment (n+3))
    (digits : Fin (n+3) → ℕ → Fin b) (q : Site (n+3)) (i : Fin (n+3))
    (m₁ m₂ : ℕ) (a₁ a₂ : Site (n+3)) :
    let r := q + Port.displacement (i,true)
    let base := zeroCutMarkedGridBase (B := B) L M K slope mark ω
    let good := goodAt (L := fun _ => Site (n+3)) (alignedTileChildren digits) base
    (∀ k ≥ m₁, good k (alignedAncestor digits q k)) →
    (∀ k ≥ m₂, good k (alignedAncestor digits r k)) →
    a₁ ∈ zeroCutAnchorCandidates (B := B) L M K slope mark ω digits m₁
        (alignedAncestor digits q m₁) →
    a₂ ∈ zeroCutAnchorCandidates (B := B) L M K slope mark ω digits m₂
        (alignedAncestor digits r m₂) →
    let J := max m₁ m₂
    let t := tileOrigin digits 0 J
    let x := physicalAncestor b (q + t) J
    let y := physicalAncestor b (r + t) J
    let P (z : Site (n+3)) := base (z-t)
    let region := physicalTileFrontier b J P {x,y} J
    (∀ z ∈ region, base (z-t) ∧ cellWithin (2*b^J) (z-t) q) ∧
    ∃ (s u : region) (path : (finiteTileGrid region).Walk s u),
      s.val = gridCellIndex B a₁ + t ∧ u.val = gridCellIndex B a₂ + t ∧
      path.IsPath ∧ path.length < 2 * (b^J)^(n+3) := by
  intro r base good hq hr ha₁ ha₂ J t x y P region
  have hb' : 0 < b := by omega
  have halign (z : Site (n+3)) {k : ℕ} (hk : k ≤ J) :
      physicalTileGood b P k (physicalAncestor b (z+t) k) ↔
        good k (alignedAncestor digits z k) := by
    rw [show physicalAncestor b (z+t) k = alignedAncestor digits z k + tileOrigin digits k J
      from physicalAncestor_aligned hb' digits z hk]
    simpa [P,good,t] using
      physicalTileGood_aligned hb' digits P hk (alignedAncestor digits z k)
  have hlocal (z : Site (n+3)) (hz : z ∈ ({x,y} : Finset _)) : physicalTileGood b P J z := by
    rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
    · exact (halign q le_rfl).mpr (hq J (le_max_left _ _))
    · exact (halign r le_rfl).mpr (hr J (le_max_right _ _))
  have hconn : x = y ∨ (tileGrid (n+3)).Adj x y := by
    have he := alignedAncestor_unit_adj_or_eq hb' digits q i J
    have hx : x = alignedAncestor digits q J + tileOrigin digits J J :=
      physicalAncestor_aligned hb' digits q le_rfl
    have hy : y = alignedAncestor digits r J + tileOrigin digits J J :=
      physicalAncestor_aligned hb' digits r le_rfl
    rcases he with he | he
    · exact Or.inl (by rw [hx,hy,he])
    · obtain ⟨a,ha⟩ := (tileGrid_adj_iff_port _ _).mp he
      exact Or.inr ((tileGrid_adj_iff_port _ _).mpr ⟨a,by rw [hx,hy,ha]; abel⟩)
  have hc : ∀ a ∈ ({x,y} : Finset (Site (n+3))), ∀ c ∈ ({x,y} : Finset _),
      Relation.ReflTransGen (fun a c => (tileGrid (n+3)).Adj a c ∧ c ∈ ({x,y} : Finset _)) a c := by
    intro a ha c hc
    rcases (show a = x ∨ a = y by simpa using ha) with rfl | rfl <;>
      rcases (show c = x ∨ c = y by simpa using hc) with rfl | rfl
    · exact .refl
    · rcases hconn with h | h
      · rw [h]
      · exact .single ⟨h,hc⟩
    · rcases hconn with h | h
      · rw [h]
      · exact .single ⟨h.symm,hc⟩
    · exact .refl
  have hfilter : (({x,y} : Finset (Site (n+3))).filter (physicalTileGood b P J)) = {x,y} :=
    Finset.filter_true_of_mem hlocal
  have hregion (z : Site (n+3)) :
      z + t ∈ region ↔
        physicalAncestor b (z+t) J ∈ ({x,y} : Finset (Site (n+3))) ∧
        ∀ k ≤ J, good k (alignedAncestor digits z k) := by
    have he := physicalTileFrontier_mem_ancestors hb' P {x,y} J J le_rfl (z+t)
    simp only [hfilter,Nat.sub_self,zero_add] at he
    exact he.trans (and_congr_right fun _ => forall_congr' fun k => forall_congr' (halign z))
  refine ⟨?_,?_⟩
  · intro z hz
    have hrepr : z - t + t = z := sub_add_cancel z t
    have hz' := (hregion (z-t)).mp (hrepr.symm ▸ hz)
    refine ⟨hz'.2 0 (Nat.zero_le _),?_⟩
    have hchart (a : Site (n+3)) :
        physicalAncestor b (a+t) J = alignedAncestor digits a J + tileOrigin digits J J :=
      physicalAncestor_aligned hb' digits a le_rfl
    have hclass : alignedAncestor digits (z-t) J = alignedAncestor digits q J ∨
        alignedAncestor digits (z-t) J = alignedAncestor digits r J := by
      rcases (show physicalAncestor b (z-t+t) J = x ∨
          physicalAncestor b (z-t+t) J = y by simpa using hz'.1) with hz₁ | hz₂
      · rw [hchart,show x = _ from hchart q] at hz₁
        exact Or.inl (add_right_cancel hz₁)
      · rw [hchart,show y = _ from hchart r] at hz₂
        exact Or.inr (add_right_cancel hz₂)
    have hup (k : Fin (n+3)) : |r k - q k| ≤ (1 : ℤ) := by
      by_cases hk : k = i <;> simp [r,Port.displacement,hk]
    rcases hclass with h | h
    · intro k
      have hk := alignedAncestor_same_cell_radius hb' digits (z-t) q J h k
      have he : ((b^J : ℕ) : ℤ) ≤ ((2*b^J : ℕ) : ℤ) := by
        exact_mod_cast (show b^J ≤ 2*b^J by omega)
      exact hk.trans he
    · have h' := cellWithin_triangle (alignedAncestor_same_cell_radius hb' digits (z-t) r J h)
        (show cellWithin 1 r q from hup)
      intro k
      have hp := Nat.pow_pos hb' (n := J)
      have he : ((b^J+1 : ℕ) : ℤ) ≤ ((2*b^J : ℕ) : ℤ) := by
        exact_mod_cast (show b^J+1 ≤ 2*b^J by omega)
      exact (h' k).trans he
  have hmark (u : Site (n+3)) (m : ℕ) (hm : m ≤ J) (a : Site (n+3))
      (hg : ∀ k ≥ m, good k (alignedAncestor digits u k))
      (ha : a ∈ zeroCutAnchorCandidates (B := B) L M K slope mark ω digits m
        (alignedAncestor digits u m))
      (hx : physicalAncestor b (u+t) J ∈ ({x,y} : Finset (Site (n+3)))) :
      gridCellIndex B a + t ∈ region := by
    obtain ⟨v,hv,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hav,_hm,_hl,hbelow⟩ := Finset.mem_filter.mp ha
    have hindex : gridCellIndex B a = v := gridCellIndex_of_cellSites_mem v a hav
    have hsame := (mem_alignedBaseDescendants hb' digits m _ v).mp hv
    have hagree (k : ℕ) (hk : m ≤ k) : alignedAncestor digits v k = alignedAncestor digits u k :=
      alignedAncestor_eq_above digits v u hk hsame
    rw [hindex]
    apply (hregion v).mpr
    refine ⟨?_,fun k _ => (le_total k m).elim (hbelow k) (fun hk => (hagree k hk).symm ▸ hg k hk)⟩
    rw [show physicalAncestor b (v+t) J = alignedAncestor digits v J + tileOrigin digits J J
        from physicalAncestor_aligned hb' digits v le_rfl, hagree J hm,
      ← physicalAncestor_aligned hb' digits u le_rfl]
    exact hx
  let u : region := ⟨_,hmark q m₁ (le_max_left _ _) a₁ hq ha₁ (by simp [x])⟩
  let v : region := ⟨_,hmark r m₂ (le_max_right _ _) a₂ hr ha₂ (by simp [y])⟩
  obtain ⟨path,hpath,hlen⟩ := retainedFrontier_simplePath
    (physicalTileFrontier_reachable b n J hb P {x,y} hlocal hc J _ u.property _ v.property)
  let A := region.filter fun z => (tileParent b)^[J] z = x
  let C := region.filter fun z => (tileParent b)^[J] z = y
  have hA := physicalAncestorBlock_card b J hb' A (q+t) (fun z hz => (Finset.mem_filter.mp hz).2)
  have hC := physicalAncestorBlock_card b J hb' C (r+t) (fun z hz => (Finset.mem_filter.mp hz).2)
  have hAC : region ⊆ A ∪ C := by
    intro z hz
    have h := physicalTileFrontier_mem_ancestors hb' P {x,y} J J le_rfl z
    rw [hfilter] at h
    rcases (show physicalAncestor b z J = x ∨ physicalAncestor b z J = y by
      simpa using ((h.mp hz).1)) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h⟩)
  have hsize := (Finset.card_le_card hAC).trans (Finset.card_union_le A C)
  have bound : region.card ≤ 2 * (b^J)^(n+3) := by
    rw [two_mul]
    exact hsize.trans (add_le_add hA hC)
  exact ⟨u,v,path,rfl,rfl,hpath,hlen.trans_le bound⟩

/-- Every base cell in the actual common-height anchor patch is
retained in the original hierarchy at every larger level as well. -/
theorem zeroCutAnchor_patch_retained {n B : ℕ} [NeZero B] (hb : 0 < b)
    (L M K slope : ℝ) (mark : Site (n+3) → Bool) (ω : Environment (n+3))
    (digits : Fin (n+3) → ℕ → Fin b) (q r : Site (n+3)) (J : ℕ) :
    let base := zeroCutMarkedGridBase (B := B) L M K slope mark ω
    let good := goodAt (L := fun _ => Site (n+3)) (alignedTileChildren digits) base
    (∀ k ≥ J, good k (alignedAncestor digits q k)) →
    (∀ k ≥ J, good k (alignedAncestor digits r k)) →
    let t := tileOrigin digits 0 J
    let x := physicalAncestor b (q+t) J
    let y := physicalAncestor b (r+t) J
    let P (z : Site (n+3)) := base (z-t)
    let region := physicalTileFrontier b J P {x,y} J
    ∀ z ∈ region, ∀ k, good k (alignedAncestor digits (z-t) k) := by
  intro base good hq hr t x y P region z hz k
  let w := z-t
  have hw : w+t = z := sub_add_cancel _ _
  have hgood (a : Site (n+3)) : physicalTileGood b P J (physicalAncestor b (a+t) J) =
      good J (alignedAncestor digits a J) := by
    apply propext
    rw [show physicalAncestor b (a+t) J = alignedAncestor digits a J + tileOrigin digits J J
      from physicalAncestor_aligned hb digits a le_rfl]
    simpa [P,good,t] using physicalTileGood_aligned hb digits P (show J ≤ J from le_rfl) (alignedAncestor digits a J)
  have hfilter : (({x,y} : Finset _).filter (physicalTileGood b P J)) = {x,y} := by
    apply Finset.filter_true_of_mem
    intro a ha
    rcases (show a = x ∨ a = y by simpa using ha) with rfl | rfl
    · exact (hgood q).symm ▸ hq J le_rfl
    · exact (hgood r).symm ▸ hr J le_rfl
  have hreg := physicalTileFrontier_mem_ancestors hb P {x,y} J J le_rfl z
  rw [hfilter] at hreg
  have hreg := hreg.mp hz
  simp only [Nat.sub_self,zero_add] at hreg
  by_cases hk : k ≤ J
  · have hg := hreg.2 k hk
    rw [← hw,physicalAncestor_aligned hb digits w hk] at hg
    simpa [P,good,t,w] using (physicalTileGood_aligned hb digits P hk (alignedAncestor digits w k)).mp hg
  have hparent := hreg.1
  have hchart (a : Site (n+3)) :
      physicalAncestor b (a+t) J = alignedAncestor digits a J + tileOrigin digits J J :=
    physicalAncestor_aligned hb digits a le_rfl
  rcases (show physicalAncestor b z J = x ∨ physicalAncestor b z J = y by simpa using hparent) with hx | hy
  · rw [← hw,hchart,show x = _ from hchart q] at hx
    rw [alignedAncestor_eq_above digits w q (by omega : J ≤ k) (add_right_cancel hx)]
    exact hq k (by omega)
  · rw [← hw,hchart,show y = _ from hchart r] at hy
    rw [alignedAncestor_eq_above digits w r (by omega : J ≤ k) (add_right_cancel hy)]
    exact hr k (by omega)

end LorentzMirror.Homogenization
