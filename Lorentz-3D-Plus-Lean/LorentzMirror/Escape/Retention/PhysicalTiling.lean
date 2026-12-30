import LorentzMirror.Escape.Retention.PhysicalTileChart

namespace LorentzMirror.Retention

open SimpleGraph CurrentLevel
open scoped Classical BigOperators

/-- The exact children of a physical parent index. The same lattice
coordinates describe levels after rescaling by the next tile side. -/
noncomputable def physicalChildren {d : ℕ} (b : ℕ) (q : Site d) : Finset (Site d) :=
  Finset.univ.image (fun r : Fin d → Fin b => fun i => q i * b + (r i).val)

theorem mem_physicalChildren {d b : ℕ} (hb : 0 < b) (q x : Site d) :
    x ∈ physicalChildren b q ↔ tileParent b x = q := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  unfold physicalChildren
  constructor
  · intro hx
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    funext i
    change (q i * (b : ℤ) + (r i).val) / (b : ℤ) = q i
    rw [add_comm,Int.add_mul_ediv_right _ _ hb'.ne']
    have hr : ((r i).val : ℤ) < b := by exact_mod_cast (r i).isLt
    rw [Int.ediv_eq_zero_of_lt (by positivity) hr,zero_add]
  · intro hx
    let r (i : Fin d) : Fin b := ⟨(x i % (b : ℤ)).toNat,by
      have hn := Int.emod_nonneg (x i) hb'.ne'
      have hl := Int.emod_lt_of_pos (x i) hb'
      omega⟩
    refine Finset.mem_image.mpr ⟨r,Finset.mem_univ _,funext fun i => ?_⟩
    have hq : x i / (b : ℤ) = q i := congrFun hx i
    have hn := Int.emod_nonneg (x i) hb'.ne'
    simpa only [r,Int.toNat_of_nonneg hn,hq,mul_comm (b : ℤ),add_comm] using
      Int.emod_add_mul_ediv (x i) (b : ℤ)

noncomputable def retainedTileChildren {d : ℕ} (b : ℕ) (parents : Finset (Site d))
    (good : Site d → Prop) : Finset (Site d) :=
  (parents.biUnion (physicalChildren b)).filter good

theorem mem_retainedTileChildren {d b : ℕ} (hb : 0 < b) (parents : Finset (Site d))
    (good : Site d → Prop) (x : Site d) :
    x ∈ retainedTileChildren b parents good ↔ tileParent b x ∈ parents ∧ good x := by
  simp only [retainedTileChildren,Finset.mem_filter,Finset.mem_biUnion,mem_physicalChildren hb]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hg⟩
    exact ⟨hq,hg⟩
  · rintro ⟨hx,hg⟩
    exact ⟨⟨_,hx,rfl⟩,hg⟩

/-- Actual nearest-neighbor bonds on the chosen finite cell indices. -/
def finiteTileGrid {d : ℕ} (s : Finset (Site d)) : SimpleGraph (↥s) :=
  (tileGrid d).induce (↑s : Set (Site d))

noncomputable instance {d : ℕ} (s : Finset (Site d)) : Fintype (finiteTileGrid s).edgeSet :=
  Fintype.ofFinite _

noncomputable def tileCurrentLevel {d : ℕ} (s : Finset (Site d)) : CurrentLevel :=
  CurrentLevel.ofGraph (finiteTileGrid s)

noncomputable def retainedTileParent {d b : ℕ} (hb : 0 < b) (parents : Finset (Site d))
    (good : Site d → Prop) :
    (tileCurrentLevel (retainedTileChildren b parents good)).Vertex → (tileCurrentLevel parents).Vertex :=
  fun x => ⟨tileParent b x.val,((mem_retainedTileChildren hb parents good x.val).mp x.property).1⟩

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open scoped Classical

theorem tileGrid_adj_iff_port {d : ℕ} (x y : Site d) :
    (tileGrid d).Adj x y ↔ ∃ v : Port d, y = x+v.displacement := by
  constructor
  · rintro ⟨a,h | h⟩
    · refine ⟨(a,true),funext fun i => ?_⟩
      by_cases hi : i = a
      · subst i; simpa [Port.displacement] using h.1
      · simpa [Port.displacement,hi] using h.2 _ hi
    · refine ⟨(a,false),funext fun i => ?_⟩
      by_cases hi : i = a
      · subst i
        simp only [Pi.add_apply,Port.displacement,ite_true,Bool.false_eq_true,ite_false]
        have := h.1
        omega
      · simpa [Port.displacement,hi] using (h.2 _ hi).symm
  · rintro ⟨⟨a,v⟩,rfl⟩
    refine ⟨a,?_⟩
    cases v
    · right
      constructor
      · simp [Port.displacement]
      · intro i hi
        simp [Port.displacement,hi]
    · left
      constructor
      · simp [Port.displacement]
      · intro i hi
        simp [Port.displacement,hi]

/-- There are at most two incident bonds per axis in every finite
retained tile graph. This is the overlap bound for patch transfers. -/
theorem tileCurrentLevel_incidence_le {d : ℕ} (s : Finset (Site d)) (x : ↥s) :
    (Finset.univ.filter (fun e : (tileCurrentLevel s).Edge =>
      x = (tileCurrentLevel s).tail e ∨ x = (tileCurrentLevel s).head e)).card ≤ 2*d := by
  let I := Finset.univ.filter (fun e : (tileCurrentLevel s).Edge =>
    x = (tileCurrentLevel s).tail e ∨ x = (tileCurrentLevel s).head e)
  let other (e : ↥I) : ↥s :=
    if x = (tileCurrentLevel s).tail e.val then (tileCurrentLevel s).head e.val
    else (tileCurrentLevel s).tail e.val
  have hEnds (e : ↥I) : s(x, other e) = e.val.val := by
    have h := (Finset.mem_filter.mp e.property).2
    change x = SimpleGraphCurrent.edgeTail _ e.val ∨ x = SimpleGraphCurrent.edgeHead _ e.val at h
    change s(x, _) = _
    by_cases hx : x = (tileCurrentLevel s).tail e.val
    · rw [show other e = (tileCurrentLevel s).head e.val from ite_eq_left hx,hx]
      exact SimpleGraphCurrent.edge_mk_tail_head (finiteTileGrid s) e.val
    · have hx' := h.resolve_left hx
      change x = (tileCurrentLevel s).head e.val at hx'
      rw [show other e = (tileCurrentLevel s).tail e.val from ite_eq_right hx,hx']
      exact (Sym2.eq_swap).trans (SimpleGraphCurrent.edge_mk_tail_head (finiteTileGrid s) e.val)
  have hadj (e : ↥I) : (tileGrid d).Adj x.val (other e).val := by
    change (finiteTileGrid s).Adj x (other e)
    rw [← SimpleGraph.mem_edgeSet, hEnds e]
    exact e.val.property
  let v (e : ↥I) : Port d := ((tileGrid_adj_iff_port _ _).mp (hadj e)).choose
  have hv (e : ↥I) : (other e).val = x.val+(v e).displacement :=
    ((tileGrid_adj_iff_port _ _).mp (hadj e)).choose_spec
  have hi : Function.Injective v := by
    intro e f h
    have he : other e = other f := Subtype.ext (by rw [hv e,hv f,h])
    apply Subtype.ext
    apply Subtype.ext
    rw [← hEnds e,← hEnds f,he]
  have hc := Fintype.card_le_of_injective v hi
  rw [Fintype.card_coe] at hc
  change I.card ≤ 2*d
  simpa [Port,Fintype.card_prod,Nat.mul_comm] using hc

end LorentzMirror.Retention
