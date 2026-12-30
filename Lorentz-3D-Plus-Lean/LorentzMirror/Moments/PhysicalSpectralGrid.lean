import LorentzMirror.Moments.SpectralGridVariance
import LorentzMirror.Moments.GroundedProjectionRouting

namespace LorentzMirror.Moments

open scoped Classical BigOperators
variable {d L : ℕ}

/-- A physical lattice chart for the bottom cells of a box. -/
def spectralSite (origin : Site d) (x : SpectralGrid d L) : Site d :=
  fun i => origin i + (x i).val

theorem spectralSite_injective (origin : Site d) : Function.Injective (spectralSite (L := L) origin) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  dsimp [spectralSite] at hi
  omega

/-- The physical set of bottom cells for this chart. -/
noncomputable def spectralCells (origin : Site d) (L : ℕ) : Finset (Site d) :=
  Finset.univ.image (spectralSite (L := L) origin)

/-- For a single top tile, the full bottom comparison cube is
exactly its physical ancestor fiber, also at negative coordinates. -/
theorem spectralCells_parent_iff (b top : ℕ) (hb : 0 < b) (root x : Site d) :
    (LorentzMirror.Retention.tileParent b)^[top] x ∈ ({root} : Finset (Site d)) ↔
      x ∈ spectralCells (fun i => root i * (b : ℤ)^top) (b^top) := by
  open LorentzMirror.Retention in
  constructor
  · intro hx
    rw [Finset.mem_singleton] at hx
    have hp : 0 < (b : ℤ)^top := pow_pos (by exact_mod_cast hb) _
    let q (i : Fin d) := x i % ((b : ℤ)^top)
    have hq (i : Fin d) : 0 ≤ q i ∧ q i < (b : ℤ)^top :=
      ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
    let tag (i : Fin d) : Fin (b^top) :=
      ⟨(q i).toNat, by
        have hlt := (hq i).2
        rw [← Int.toNat_of_nonneg (hq i).1] at hlt
        exact_mod_cast hlt⟩
    refine Finset.mem_image.mpr ⟨tag,Finset.mem_univ _,?_⟩
    funext i
    have he := congrFun hx i
    rw [iterate_tileParent_apply] at he
    have h := Int.emod_add_mul_ediv (x i) ((b : ℤ)^top)
    change root i * (b : ℤ)^top + ((q i).toNat : ℤ) = x i
    rw [Int.toNat_of_nonneg (hq i).1]
    dsimp [q]
    rw [he] at h
    exact (add_comm _ _).trans (by simpa only [mul_comm] using h)
  · intro hx
    obtain ⟨tag,_,h⟩ := Finset.mem_image.mp hx
    rw [← h, Finset.mem_singleton]
    funext i
    rw [iterate_tileParent_apply]
    have hp : 0 < (b : ℤ)^top := pow_pos (by exact_mod_cast hb) _
    have hi : ((tag i).val : ℤ) < (b : ℤ)^top := by exact_mod_cast (tag i).isLt
    change (root i * (b : ℤ)^top + ((tag i).val : ℤ)) / (b : ℤ)^top = root i
    rw [add_comm, Int.add_mul_ediv_right _ _ hp.ne', Int.ediv_eq_zero_of_lt (by positivity) hi, zero_add]

/-- Positive physical grid link associated to an internal chart edge. -/
def spectralLink (origin : Site d) (e : SpectralEdge d L) : GridLink d :=
  (spectralSite origin e.2.val,(e.1,true))

theorem spectralLink_injective (origin : Site d) : Function.Injective (spectralLink (L := L) origin) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hij : i = j := congrArg (fun f : GridLink d => f.2.1) h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext
    (spectralSite_injective origin (congrArg (fun f : GridLink d => f.1) h)))

theorem spectralLink_head (origin : Site d) (e : SpectralEdge d L) :
    (spectralLink origin e).head = spectralSite origin e.head := by
  funext j
  by_cases h : j = e.1
  · subst j
    simp [spectralLink, GridLink.head, spectralSite, SpectralEdge.head, Port.displacement]
    omega
  · simp [spectralLink, GridLink.head, spectralSite, SpectralEdge.head, Port.displacement,h,
      Function.update_of_ne h]

/-- Transfer the disjoint block Poincaré estimate to the actual
physical comparison links. Extra links, including links to ground,
only increase the energy sum. -/
theorem physicalSpectralGrid_blocks {L : ℕ} [NeZero L] (m : ℕ) (origin : Site d)
    (links : Finset (GridLink d))
    (cover : ∀ e : SpectralEdge d (m*L), spectralLink origin e ∈ links)
    (v : Site d → ℝ)
    (zeroMean : ∀ x : SpectralGrid d m, ∑ y : SpectralGrid d L,
      v (spectralSite origin (spectralBlockChart d m L (x,y))) = 0) :
    (∑ x ∈ spectralCells origin (m*L), (v x)^2) ≤
      2 * (d : ℝ) * (L : ℝ)^2 * ∑ f : links, (v f.val.head - v f.val.1)^2 := by
  let g (x : SpectralGrid d (m*L)) := v (spectralSite origin x)
  have h := spectralGrid_blocks m g zeroMean
  have hsum : (∑ x ∈ spectralCells origin (m*L), (v x)^2) = ∑ x, (g x)^2 := by
    unfold spectralCells
    rw [Finset.sum_image]
    exact fun _ _ _ _ eq => spectralSite_injective origin eq
  let emb : SpectralEdge d (m*L) ↪ links :=
    ⟨fun e => ⟨spectralLink origin e, cover e⟩, fun _ _ h => spectralLink_injective origin (congrArg Subtype.val h)⟩
  let cost (f : links) := (v f.val.head - v f.val.1)^2
  have hedge : spectralEdgeEnergy g ≤ ∑ f, cost f := calc
    _ = ∑ e, cost (emb e) := by
      unfold spectralEdgeEnergy
      exact Finset.sum_congr rfl fun e _ => by
        change _ = (v (spectralLink origin e).head - v (spectralSite origin e.2.val))^2
        rw [spectralLink_head]
    _ = ∑ f ∈ Finset.univ.map emb, cost f := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [hsum]
  exact h.trans (mul_le_mul_of_nonneg_left hedge (by positivity))

/-- If the box side is below the spectral scale, the actual positive
boundary links ground its coordinate rows. No block constraints
are needed in this case. -/
theorem physicalSpectralGrid_grounded [NeZero L] (origin : Site d) (i : Fin d)
    (links : Finset (GridLink d))
    (cover : ∀ x : SpectralGrid d L, (spectralSite origin x,(i,true)) ∈ links)
    (v : Site d → ℝ)
    (outerZero : ∀ x : SpectralGrid d L, (x i).val + 1 = L →
      v (GridLink.head (spectralSite origin x,(i,true))) = 0) :
    (∑ x ∈ spectralCells origin L, (v x)^2) ≤
      (L : ℝ)^2 * ∑ f : links, (v f.val.head - v f.val.1)^2 := by
  let g (x : SpectralGrid d L) := v (spectralSite origin x)
  let Row := {x : SpectralGrid d L // x i = 0}
  let pt (t : Row × Fin L) := Function.update t.1.val i t.2
  let emb : Row × Fin L ↪ links := ⟨fun t => ⟨(spectralSite origin (pt t),(i,true)), cover _⟩, by
    intro a b h
    have he : pt a = pt b := spectralSite_injective origin
      (congrArg (fun f : links => f.val.1) h)
    apply Prod.ext
    · apply Subtype.ext
      funext k
      have hk := congrFun he k
      by_cases hx : k = i
      · subst k
        exact a.1.property.trans b.1.property.symm
      · simpa only [pt, Function.update_of_ne hx] using hk
    · simpa only [pt, Function.update_self] using congrFun he i⟩
  let cost (f : links) := (v f.val.head - v f.val.1)^2
  have hcost (y : Row) (j : Fin L) :
      (rowValue g i y (j.val + 1) - rowValue g i y j)^2 = cost (emb (y,j)) := by
    have htail : rowValue g i y j = v (emb (y,j)).val.1 := by
      rw [rowValue,dite_eq_left j.isLt]
      rfl
    rw [htail]
    have hhead : rowValue g i y (j.val + 1) = v (emb (y,j)).val.head := by
      by_cases hj : j.val + 1 < L
      · let e : SpectralEdge d L := ⟨i,⟨pt (y,j),by simpa only [pt, Function.update_self] using hj⟩⟩
        have he : e.head = Function.update y.val i ⟨j.val + 1,hj⟩ := by
          funext k
          by_cases hk : k = i
          · subst k
            simp [e,SpectralEdge.head,pt]
          · simp [e,SpectralEdge.head,pt,Function.update_of_ne hk]
        rw [rowValue,dite_eq_left hj,← he]
        exact congrArg v (spectralLink_head origin e).symm
      · rw [rowValue,dite_eq_right hj]
        exact (outerZero (pt (y,j)) (by simpa only [pt,Function.update_self] using
          (show j.val + 1 = L by have := j.isLt; omega))).symm
    rw [hhead]
  have hedge :
      (∑ y : Row, ∑ j ∈ Finset.range L, (rowValue g i y (j+1) - rowValue g i y j)^2) ≤
        ∑ f, cost f := calc
    _ = ∑ t : Row × Fin L, cost (emb t) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => hcost y j
    _ = ∑ f ∈ Finset.univ.map emb, cost f := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hsum : (∑ x ∈ spectralCells origin L, (v x)^2) = ∑ x, (g x)^2 := by
    unfold spectralCells
    rw [Finset.sum_image]
    exact fun _ _ _ _ eq => spectralSite_injective origin eq
  rw [hsum]
  exact (spectralGrid_grounded g i).trans (mul_le_mul_of_nonneg_left hedge (by positivity))

/-- At any spectral scale use the exact branching-power partition
of a physical box, or the actual exterior ground when the box is
smaller. The constraint count and Poincaré coefficient are uniform
in the top height. -/
theorem physicalSpectralGrid_scale (d b top R : ℕ) (hd : 3 ≤ d) (hb : 1 < b) (hR : 0 < R)
    (origin : Site d) (links : Finset (GridLink d))
    (cover : ∀ x ∈ spectralCells origin (b^top), ∀ i : Fin d, (x,(i,true)) ∈ links) :
    ∃ N : ℕ, (N : ℝ) ≤ ((b^top : ℕ) : ℝ)^d * (b : ℝ)^d / (R : ℝ)^3 ∧
      ∃ rect : Fin N → Finset (Site d), ∀ v : Site d → ℝ,
        (∀ x ∉ spectralCells origin (b^top), v x = 0) →
        (∀ j, ∑ x ∈ rect j, v x = 0) →
        (∑ x ∈ spectralCells origin (b^top), (v x)^2) ≤
          2 * (d : ℝ) * (R : ℝ)^2 * ∑ f : links, (v f.val.head - v f.val.1)^2 := by
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  classical
  by_cases hfit : R ≤ b^top
  · let L := b ^ Nat.log b R
    let m := b ^ (top - Nat.log b R)
    have hL : 0 < L := pow_pos (by omega) _
    haveI : NeZero L := ⟨hL.ne'⟩
    obtain ⟨hside, hscale, hcount⟩ := spectralBlockScale d b top R hd hb hR hfit
    let N := Fintype.card (SpectralGrid d m)
    have hN : N = m^d := by simp [N]
    let label : SpectralGrid d m ≃ Fin N := Fintype.equivFin _
    let rect (j : Fin N) := Finset.univ.image (fun y : SpectralGrid d L =>
      spectralSite origin (spectralBlockChart d m L (label.symm j,y)))
    refine ⟨N, by simpa only [hN, m, Nat.cast_pow] using hcount, rect, ?_⟩
    intro v _ hmean
    have hlocal (x : SpectralGrid d m) : ∑ y : SpectralGrid d L,
        v (spectralSite origin (spectralBlockChart d m L (x,y))) = 0 := by
      have hx := hmean (label x)
      simp only [rect, Equiv.symm_apply_apply] at hx
      rw [Finset.sum_image] at hx
      · exact hx
      · intro y _ z _ h
        exact congrArg Prod.snd ((spectralBlockChart d m L).injective (spectralSite_injective origin h))
    have hcover (e : SpectralEdge d (m*L)) : spectralLink origin e ∈ links := by
      apply cover
      rw [← show m*L = b^top from hside]
      exact Finset.mem_image.mpr ⟨e.2.val,Finset.mem_univ _,rfl⟩
    rw [← show m*L = b^top from hside]
    exact (physicalSpectralGrid_blocks m origin links hcover v hlocal).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hscale) 2)
          (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · let L := b^top
    have hL : 0 < L := pow_pos (by omega) _
    haveI : NeZero L := ⟨hL.ne'⟩
    let i : Fin d := ⟨0,by omega⟩
    refine ⟨0, by push_cast; positivity, Fin.elim0, ?_⟩
    intro v hout _
    have houter (x : SpectralGrid d L) (hx : (x i).val + 1 = L) :
        v (GridLink.head (spectralSite origin x,(i,true))) = 0 := by
      apply hout
      intro hm
      obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hm
      have he := congrFun hy i
      simp [GridLink.head, spectralSite, Port.displacement] at he
      have hyL := (y i).isLt
      change (y i).val < L at hyL
      omega
    refine (physicalSpectralGrid_grounded origin i links (fun x =>
      cover _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩) _) v houter).trans ?_
    have hLR : (L : ℝ) ≤ R := by exact_mod_cast (le_of_lt (lt_of_not_ge hfit))
    have hd' : (1 : ℝ) ≤ 2*d := by
      have hd'' : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (pow_le_pow_left₀ (by positivity) hLR 2).trans (le_mul_of_one_le_left (by positivity) hd')

end LorentzMirror.Moments
