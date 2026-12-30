import LorentzMirror.Escape.Retention.GridDetours
import LorentzMirror.Escape.Retention.CurrentRouting
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace LorentzMirror.Retention

open SimpleGraph
open scoped Classical BigOperators

namespace SimpleGraphCurrent

variable {V : Type*} (G : SimpleGraph V)

private noncomputable def ends (e : G.edgeSet) : V × V :=
  (Sym2.mk_surjective e.val).choose

private theorem ends_spec (e : G.edgeSet) : s((ends G e).1,(ends G e).2) = e.val :=
  (Sym2.mk_surjective e.val).choose_spec

noncomputable abbrev edgeTail (e : G.edgeSet) : V := (ends G e).1
noncomputable abbrev edgeHead (e : G.edgeSet) : V := (ends G e).2

theorem edge_mk_tail_head (e : G.edgeSet) : s(edgeTail G e,edgeHead G e) = e.val :=
  ends_spec G e

/-- Orient each edge once and route a graph walk along the resulting signed
edges. The choice of orientation is the same for every use of an edge. -/
noncomputable def ofWalk : {x y : V} → G.Walk x y →
    CurrentRoute (edgeTail G) (edgeHead G) x y
  | _,_,.nil => .nil _
  | x,_,.cons (v := y) h p => by
    let e : G.edgeSet := ⟨s(x,y), h⟩
    have hends : ends G e = (x,y) ∨ ends G e = (y,x) :=
      (Sym2.mk_eq_mk_iff (p := ends G e) (q := (x,y))).mp (ends_spec G e)
    by_cases he : ends G e = (x,y)
    · have ht : edgeTail G e = x := congrArg Prod.fst he
      have hh : edgeHead G e = y := congrArg Prod.snd he
      exact CurrentRoute.castStart ht (.forward e (CurrentRoute.castStart hh.symm (ofWalk p)))
    · have he' := hends.resolve_left he
      have ht : edgeTail G e = y := congrArg Prod.fst he'
      have hh : edgeHead G e = x := congrArg Prod.snd he'
      exact CurrentRoute.castStart hh (.backward e (CurrentRoute.castStart ht.symm (ofWalk p)))

theorem ofWalk_edges {x y : V} (p : G.Walk x y) :
    (ofWalk G p).edges.map Subtype.val = p.edges := by
  induction p with
  | nil => rfl
  | @cons x v y h p ih =>
    simp only [ofWalk]
    split <;> rw [CurrentRoute.edges_castStart] <;>
      simp only [CurrentRoute.edges,List.map_cons,CurrentRoute.edges_castStart,ih] <;> rfl


theorem ofWalk_length {x y : V} (p : G.Walk x y) :
    (ofWalk G p).edges.length = p.length := by
  rw [← List.length_map (f := (Subtype.val : G.edgeSet → Sym2 V)), ofWalk_edges]
  simp

/-- Convert a short walk into a unit current without paying for a repeated
edge. Bypassing loops preserves the endpoints and can only shorten it. -/
theorem exists_current_of_walkBound [Fintype V] {N : ℕ}
    (h : HasWalkBound G N) (x y : V) :
    ∃ J : G.edgeSet → ℝ,
      (∀ v, currentDivergence (edgeTail G) (edgeHead G) J v =
        (if x = v then 1 else 0) - (if y = v then 1 else 0)) ∧
      ∑ e, (J e)^2 ≤ (N : ℝ) := by
  obtain ⟨p,hp⟩ := h x y
  let r := ofWalk G p.toPath.val
  have hp' : r.edges.Nodup :=
    List.Nodup.of_map Subtype.val (by rw [ofWalk_edges]; exact p.toPath.property.isTrail.edges_nodup)
  refine ⟨r.unit, r.divergence_unit, ?_⟩
  rw [r.unit_energy hp', ofWalk_length]
  exact_mod_cast p.length_bypass_le_length.trans hp


/-- Transport an arbitrary finite allocation of nonnegative mass between
vertices of a graph with a uniform distance bound. This gives both the
pointwise divergence and the total-mass energy bound for correcting a
child mass distribution. -/
theorem exists_transport_of_walkBound [Fintype V] {N : ℕ}
    {I : Type*} [Fintype I] (h : HasWalkBound G N)
    (source target : I → V) (mass : I → ℝ) (hm : ∀ i, 0 ≤ mass i) :
    ∃ J : G.edgeSet → ℝ,
      (∀ v, currentDivergence (edgeTail G) (edgeHead G) J v =
        (∑ i, if source i = v then mass i else 0) -
          ∑ i, if target i = v then mass i else 0) ∧
      ∑ e, (J e)^2 ≤ (N : ℝ) * (∑ i, mass i)^2 := by
  let p (i : I) := (h (source i) (target i)).choose
  let r (i : I) := ofWalk G (p i).toPath.val
  have hr (i : I) : (r i).edges.Nodup :=
    List.Nodup.of_map Subtype.val (by
      rw [ofWalk_edges]
      exact (p i).toPath.property.isTrail.edges_nodup)
  have hl (i : I) : (r i).edges.length ≤ N := by
    rw [ofWalk_length]
    exact (p i).length_bypass_le_length.trans (h (source i) (target i)).choose_spec
  exact ⟨CurrentRoute.routedCurrent r mass, CurrentRoute.routedCurrent_divergence r mass,
    CurrentRoute.routedCurrent_energy_mass r mass N hm hr hl⟩


/-- Redirecting one deleted child's mass to `y` leaves an excess only
at `y`. This current corrects that distribution to uniform mass on the
surviving children. A graph distance bound `N` gives energy at most
`N / (number of original children)^2`. -/
theorem exists_deleted_child_correction [Fintype V] {N : ℕ}
    (h : HasWalkBound G N) (y : V) :
    let m : ℝ := Fintype.card V
    ∃ J : G.edgeSet → ℝ,
      (∀ v, currentDivergence (edgeTail G) (edgeHead G) J v =
        ((if v = y then 2 else 1 : ℝ) / (m+1) - 1/m)) ∧
      ∑ e, (J e)^2 ≤ (N : ℝ) / (m+1)^2 := by
  intro m
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨y⟩
  have hm : 0 < m := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast hcard
  let mass (v : V) : ℝ := if v = y then 0 else 1 / (m*(m+1))
  have hnon (v : V) : 0 ≤ mass v := by
    by_cases hv : v = y <;> simp [mass,hv] <;> positivity
  obtain ⟨J,hJ,hE⟩ := exists_transport_of_walkBound G h (fun _ : V => y) id mass hnon
  have hsum : (∑ v, mass v) = (m - 1) / (m*(m+1)) := by
    classical
    rw [← Finset.sum_erase_add (s := (Finset.univ : Finset V)) (f := mass) (Finset.mem_univ y)]
    simp only [mass,ite_true,add_zero]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ) / (m*(m+1))) (fun i hi => by
      simp [Finset.ne_of_mem_erase hi])]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ, Nat.cast_sub hcard, Nat.cast_one, mul_one_div]
  refine ⟨J, ?_, ?_⟩
  · intro v
    rw [hJ]
    change (∑ i, if y = v then mass i else 0) - (∑ i, if i = v then mass i else 0) = _
    simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum]
    by_cases hv : v = y
    · subst v
      simp only [mass,ite_true,sub_zero]
      field_simp
      ring
    · simp only [mass,hv,Ne.symm hv,ite_false,zero_sub]
      field_simp
      ring
  · rw [hsum] at hE
    refine hE.trans ?_
    have hb : (m - 1) / (m*(m+1)) ≤ 1/(m+1) := by
      rw [← div_div, div_le_div_iff_of_pos_right (by positivity)]
      exact (div_le_one hm).mpr (by linarith)
    have hmass : 0 ≤ (m - 1) / (m*(m+1)) := by
      rw [← hsum]
      exact Finset.sum_nonneg fun i _ => hnon i
    have hs : ((m - 1)/(m*(m+1)))^2 ≤ (1/(m+1))^2 :=
      pow_le_pow_left₀ hmass hb 2
    simpa only [div_pow,one_pow,mul_one_div] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)

end SimpleGraphCurrent


/-- A unit current between any two surviving children of the actual
rectangular grid with at most two deleted children. Its energy is bounded
by the explicit detour length used in the hierarchy. -/
theorem rectangularGrid_delete_two_current (a b n : ℕ) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (deleted : Finset (Fin a × GridCoordinates b (n + 2))) (hd : deleted.card ≤ 2) :
    let H := (pathGraph a □ gridCoordinatesGraph b (n+2)).induce {x | x ∉ deleted}
    ∀ x y : {x // x ∉ deleted}, ∃ J : H.edgeSet → ℝ,
      (∀ v, currentDivergence (SimpleGraphCurrent.edgeTail H) (SimpleGraphCurrent.edgeHead H) J v =
        (if x = v then 1 else 0) - (if y = v then 1 else 0)) ∧
      ∑ e, (J e)^2 ≤ ((2*a + (n + 2) * (b-1) : ℕ) : ℝ) := by
  intro H x y
  obtain ⟨J,hJ,hE⟩ := SimpleGraphCurrent.exists_current_of_walkBound H
    (rectangularGrid_delete_two_walk_bound a b n ha hb deleted hd) x y
  refine ⟨J,fun v => ?_,hE⟩
  have h := hJ v
  by_cases hx : x = v <;> by_cases hy : y = v <;>
    simp only [hx,hy,ite_true,ite_false] at h ⊢ <;> convert h using 3


/-- The deterministic mass-correction step on the defective child grid.
Any nonnegative allocation between surviving children can be transported
with energy at most the detour length times the square of its total mass. -/
theorem rectangularGrid_delete_two_transport (a b n : ℕ) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (deleted : Finset (Fin a × GridCoordinates b (n + 2))) (hd : deleted.card ≤ 2)
    {I : Type*} [Fintype I] (source target : I → {x // x ∉ deleted})
    (mass : I → ℝ) (hm : ∀ i, 0 ≤ mass i) :
    let H := (pathGraph a □ gridCoordinatesGraph b (n+2)).induce {x | x ∉ deleted}
    ∃ J : H.edgeSet → ℝ,
      (∀ v, currentDivergence (SimpleGraphCurrent.edgeTail H) (SimpleGraphCurrent.edgeHead H) J v =
        (∑ i, if source i = v then mass i else 0) -
          ∑ i, if target i = v then mass i else 0) ∧
      ∑ e, (J e)^2 ≤ ((2*a + (n + 2) * (b-1) : ℕ) : ℝ) * (∑ i, mass i)^2 := by
  intro H
  obtain ⟨J,hJ,hE⟩ := SimpleGraphCurrent.exists_transport_of_walkBound H
    (rectangularGrid_delete_two_walk_bound a b n ha hb deleted hd) source target mass hm
  refine ⟨J,fun v => ?_,hE⟩
  have h := hJ v
  convert h using 3 <;> split <;> simp_all

end LorentzMirror.Retention
