module

public import Lorentz.NomineeFirstLoss
public import Lorentz.CollisionSupport

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery Lorentz.Exposure Function

theorem exists_lower_orientation_from {p q : Vertex} {r : ℕ} (h : p ∉ square q r) :
    ∃ n : Fin 4, ((rotateVertex^[n.val]) p).2 + (r : ℤ) < ((rotateVertex^[n.val]) q).2 := by
  have he := (mem_square q p r).not.mp h
  have hsplit : p.1 + r < q.1 ∨ q.1 + r < p.1 ∨ p.2 + r < q.2 ∨ q.2 + r < p.2 := by omega
  rcases hsplit with hx | hx | hy | hy
  · exact ⟨1,hx⟩
  · exact ⟨3,by change -p.1 + (r : ℤ) < -q.1; omega⟩
  · exact ⟨0,hy⟩
  · exact ⟨2,by change -p.2 + (r : ℤ) < -q.2; omega⟩

/-- A long marked interval has a rotated supporting extremum and a suffix
from that extremum to its last mark. The final dart stays above the line
because its length is one and the depth of the last mark exceeds one. -/
theorem markedInterval_exists_rotated_extreme {ω : Config} (first last : Dart) (middle : List Dart)
    (hFollow : TraceSegment.follows ω (first :: middle ++ [last]))
    (r : ℕ) (hr : 1 ≤ r)
    (hfar : ∃ p ∈ walkVertices first.tail (first :: middle), p ∉ square last.tail r) :
    ∃ n : Fin 4, ∃ near : Vertex, ∃ walk : List Dart,
      let E := Dart.rotate^[n.val]
      near ∈ walkVertices (E first).tail ((first :: middle).map E) ∧
      EdgeWalk near walk (E last).tail ∧
      (∀ d ∈ walk, d ∈ (first :: middle).map E) ∧
      near.2 + (r : ℤ) < (E last).tail.2 ∧
      ∀ d ∈ (first :: middle ++ [last]).map E, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2 := by
  have hFull : EdgeWalk first.tail ((first :: middle) ++ [last]) last.head :=
    edgeWalk_of_followed hFollow (by simp) (by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
  have hwalk := hFull.split_last.1
  obtain ⟨p,hp,hOutside⟩ := hfar
  obtain ⟨n,hn⟩ := exists_lower_orientation_from hOutside
  let E := Dart.rotate^[n.val]
  let V := rotateVertex^[n.val]
  have hR := hwalk.iterated_rotate n.val
  have hR' : EdgeWalk (E first).tail ((first :: middle).map E) (E last).tail := by
    simpa only [E,iterated_rotatedDart_tail] using hR
  have hp' : V p ∈ walkVertices (E first).tail ((first :: middle).map E) := by
    have hFormula : walkVertices (E first).tail ((first :: middle).map E) =
        (walkVertices first.tail (first :: middle)).map V := by
      rw [show (E first).tail = V first.tail from iterated_rotatedDart_tail _ _]
      simp only [walkVertices,List.map_cons,List.map_map]
      congr 2
      · exact iterated_rotatedDart_head _ _
      · apply List.map_congr_left
        exact fun d _ ↦ iterated_rotatedDart_head d n.val
    rw [hFormula]
    exact List.mem_map_of_mem hp
  obtain ⟨near,hNear,after,hSub,hAfter,hMin,_⟩ := hR'.min_coordinate_suffix Prod.snd
  have hDepth : near.2 + (r : ℤ) < (E last).tail.2 := by
    rw [show (E last).tail = V last.tail from iterated_rotatedDart_tail _ _]
    have hh : near.2 ≤ (V p).2 := hMin _ hp'
    change (V p).2 + (r : ℤ) < (V last.tail).2 at hn
    omega
  refine ⟨n,near,after,hNear,hAfter,fun _ h ↦ hSub.subset h,hDepth,?_⟩
  intro d hd
  rw [show first :: middle ++ [last] = (first :: middle) ++ [last] by rfl,
    List.map_append,List.map_singleton] at hd
  rcases List.mem_append.mp hd with hd | hd
  · exact (hR'.dart_endpoints_mem_walkVertices hd).imp (hMin _) (hMin _)
  · obtain rfl := List.mem_singleton.mp hd
    change near.2 ≤ (E last).tail.2 ∧ near.2 ≤ (E last).head.2
    have hunit : (E last).tail.2 - 1 ≤ (E last).head.2 := by
      generalize E last = z
      rcases z with ⟨⟨a,b⟩,d⟩
      cases d <;> simp [Dart.head,Direction.step]
      omega
    exact ⟨by omega,by omega⟩

private theorem dartPrefix_follows (ω : Config) (e : Dart) (n : ℕ) :
    TraceSegment.follows ω (dartPrefix ω e n) := by
  rw [TraceSegment.follows,List.isChain_iff_getElem]
  intro i hi
  simp only [dartPrefix,List.getElem_ofFn]
  rw [iterate_succ_apply']

/-- The physical first-loss segment retains both directed nominee ports
and is confined to the larger square. Its extremal depth is controlled
relative to the incident bond at the ending port. -/
theorem firstBlankReturn_marked_interval (ω : Config) (x : Vertex) (v : ℕ)
    (hBefore : ¬ Lorentz.ArmCollisionSums.blankReturn ω x v)
    (hAfter : Lorentz.ArmCollisionSums.blankReturn ω x (v+1)) :
    ∃ (first last : Dart) (middle : List Dart),
      first.tail = x ∧ last.head = x ∧
      TraceSegment.follows ω (first :: middle ++ [last]) ∧
      (∀ d ∈ first :: middle ++ [last], d.tail ∈ square x (2^(v+1)) ∧
        d.head ∈ square x (2^(v+1))) ∧
      ∃ p ∈ walkVertices first.tail (first :: middle),
        p ∉ square last.tail (2^v-1) := by
  obtain ⟨dir,n,hend,hin,idx,hidx,hout⟩ := firstBlankReturn_has_outer_vertex ω x v hBefore hAfter
  let d : Dart := ⟨x,dir⟩
  let last := ((successor ω)^[n] d)
  let l := dartPrefix ω d n
  have hlen : l.length = n+1 := by simp [l,dartPrefix]
  have hhead : l.head? = some d := by simp [l,dartPrefix,List.ofFn_succ]
  have hLast : l.getLast? = some last := by
    rw [List.getLast?_eq_getElem?,hlen,show n + 1 - 1 = n by omega,
      List.getElem?_eq_getElem (by rw [hlen]; omega)]
    simp only [l,dartPrefix,List.getElem_ofFn,last]
  have hne : l.dropLast ≠ [] := by
    intro e
    have he := congrArg List.length e
    simp only [List.length_dropLast,hlen,List.length_nil] at he
    omega
  obtain ⟨first,middle,hm⟩ := List.exists_cons_of_ne_nil hne
  have hl : l = first :: middle ++ [last] := by
    rw [← hm]
    exact (List.dropLast_append_getLast? _ hLast).symm
  have hf : first = d := by
    have he := hhead
    rw [hl] at he
    exact Option.some.inj he
  have center (r : ℕ) : x ∈ square x r :=
    (mem_square x x r).mpr ⟨sub_le_self _ (Nat.cast_nonneg _),le_add_of_nonneg_right (Nat.cast_nonneg _),
      sub_le_self _ (Nat.cast_nonneg _),le_add_of_nonneg_right (Nat.cast_nonneg _)⟩
  have hd : ∀ j ≤ n, ((successor ω)^[j] d).head ∈ square x (2^(v+1)) := by
    intro j hj
    rcases hj.eq_or_lt with he | hlt
    · rw [he]
      change ((successor ω)^[n] d).head = x at hend
      rw [hend]
      exact center _
    · exact (hin j hlt).1
  have hConf (e : Dart) (he : e ∈ l) : e.tail ∈ square x (2^(v+1)) ∧
      e.head ∈ square x (2^(v+1)) := by
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
    have hj' : j ≤ n := by omega
    have eq : l[j] = ((successor ω)^[j] d) := by simp only [l,dartPrefix,List.getElem_ofFn]
    rw [eq]
    refine ⟨?_,hd j hj'⟩
    cases j
    · simp only [iterate_zero_apply]
      exact center _
    · rw [iterate_succ_apply',successor_tail]
      exact hd _ (by omega)
  have hVertex : ((successor ω)^[idx] d).head ∈ walkVertices first.tail (first :: middle) := by
    have hi : idx < l.dropLast.length := by simp only [List.length_dropLast,hlen]; omega
    have hj : l.dropLast[idx] = ((successor ω)^[idx] d) := by
      simp only [List.getElem_dropLast,l,dartPrefix,List.getElem_ofFn]
    have hg := List.getElem_mem hi
    rw [hj,hm] at hg
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem hg)
  have hAdjacent : square last.tail (2^v-1) ⊆ square x (2^v) := by
    have hpow : 1 ≤ (2 : ℕ)^v := one_le_pow₀ (by decide)
    intro p hp
    have he : last.head = x := hend
    rw [← he]
    rw [mem_square] at hp ⊢
    have hcast : ((2^v-1 : ℕ) : ℤ) = ((2^v : ℕ) : ℤ)-1 := Nat.cast_sub hpow
    rw [hcast] at hp
    generalize last = e at hp ⊢
    rcases e with ⟨⟨a,b⟩,δ⟩
    cases δ <;> simp [Dart.head,Direction.step] at hp ⊢ <;> omega
  exact ⟨first,last,middle,by rw [hf],hend,hl ▸ dartPrefix_follows ω d n,
    hl ▸ hConf,_,hVertex,fun h ↦ hout (hAdjacent h)⟩

end Lorentz.Geometry
