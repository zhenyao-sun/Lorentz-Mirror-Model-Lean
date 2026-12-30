module

public import Lorentz.Transport.CircuitBandSum
public import Lorentz.Transport.RetainedCircuitArc
public import Lorentz.SeedDiameter

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Network.ExposedWire Function
open scoped Classical

private theorem euclidean_le_two_supdist (p q : Point) :
    euclideanDistance p q ≤ 2 * dist p q := by
  have h₁ : |p.1-q.1| ≤ dist p q := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have h₂ : |p.2-q.2| ≤ dist p q := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_right _ _
  have hsq₁ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hsq₂ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hsq₁ hsq₂
  unfold euclideanDistance
  exact (Real.sqrt_le_sqrt (by nlinarith only [hsq₁,hsq₂,sq_nonneg (dist p q)] :
    (p.1-q.1)^2+(p.2-q.2)^2 ≤ (2*dist p q)^2)).trans_eq (Real.sqrt_sq (by positivity))

theorem supdist_le_euclidean (p q : Point) : dist p q ≤ euclideanDistance p q := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_le
  · exact abs_le_of_sq_le_sq (by rw [euclideanDistance_sq]; nlinarith only [sq_nonneg (p.2-q.2)])
      (Real.sqrt_nonneg _)
  · exact abs_le_of_sq_le_sq (by rw [euclideanDistance_sq]; nlinarith only [sq_nonneg (p.1-q.1)])
      (Real.sqrt_nonneg _)

private theorem wire_prefix_point_mem {inside active : Finset Vertex}
    (ω : Config) (w : WireEnd inside active) {i : ℕ} (hi : i ≤ w.stopIndex ω)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ((successor ω)^[i] w.dart).point u ∈ TraceSegment.trimmedPoints (w.trace ω) 0 1 := by
  rw [w.trace_eq_prefix]
  have hx : i < (dartPrefix ω w.dart (w.stopIndex ω)).length := by
    simp [dartPrefix]
    omega
  refine ⟨⟨i,hx⟩,u,by simpa [TraceSegment.lower,TraceSegment.upper] using hu,?_⟩
  simp only [List.get_eq_getElem,dartPrefix,List.getElem_ofFn]

set_option maxHeartbeats 500000 in
/-- On good stopped wires the distance along a contained directed
prefix is bounded by its actual active-arrival count and one end
wire. Interpolation points are included. -/
theorem circuit_prefix_wire_distance_le {inside active : Finset Vertex}
    (ω : Config) {span : ℝ} (hspan : 0 ≤ span)
    (hgood : ∀ w : WireEnd inside active, ¬w.hasSpan ω 0 1 span)
    (i : ℕ) (e : Dart) (hstart : e.tail ∈ inside ∩ active)
    (hinside : ∀ k ≤ i, ((successor ω)^[k] e).head ∈ inside)
    (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    dist e.tail.toPoint (((successor ω)^[i] e).point u) ≤
      ((((Finset.range i).filter fun k ↦ ((successor ω)^[k] e).head ∈ active).card : ℝ) + 1) * span := by
  classical
  induction i using Nat.strong_induction_on generalizing e with
  | h i ih =>
    let w : WireEnd inside active :=
      ⟨e,fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hstart).2,Or.inl (Finset.mem_inter.mp hstart).1⟩
    let m := w.stopIndex ω
    let K := (Finset.range i).filter fun k ↦ ((successor ω)^[k] e).head ∈ active
    have hwire (k : ℕ) (hk : k ≤ m) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        dist e.tail.toPoint (((successor ω)^[k] e).point u) ≤ span := by
      have ha := wire_prefix_point_mem ω w (i := 0) (Nat.zero_le _) (u := 0) (by norm_num)
      have hb := wire_prefix_point_mem ω w hk hu
      have hlt : euclideanDistance (e.tail.toPoint) (((successor ω)^[k] e).point u) < span := by
        by_contra! ht
        exact hgood w ⟨_,by simpa [Dart.point,w] using ha,_,hb,ht⟩
      exact (supdist_le_euclidean _ _).trans hlt.le
    by_cases he : i ≤ m
    · exact (hwire i he u hu).trans (by
        change span ≤ ((K.card : ℝ)+1)*span
        exact le_mul_of_one_le_left hspan (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    have hm : m < i := lt_of_not_ge he
    let e' := (successor ω)^[m+1] e
    let j := i-(m+1)
    have hmn : ((successor ω)^[m] e).head ∉ spliceInterior inside active := by
      rw [← show w.lastDart ω = (successor ω)^[m] e from w.lastDart_eq_at_stopIndex ω]
      exact w.lastDart_head_stop ω
    have hma : ((successor ω)^[m] e).head ∈ active := by
      by_contra hn
      exact hmn (Finset.mem_sdiff.mpr ⟨hinside m hm.le,hn⟩)
    have ht : e'.tail = ((successor ω)^[m] e).head := by
      simp [e',iterate_succ_apply']
    have hjStart : e'.tail ∈ inside ∩ active := ht ▸ Finset.mem_inter.mpr ⟨hinside m hm.le,hma⟩
    have hjInside (k : ℕ) (hk : k ≤ j) : ((successor ω)^[k] e').head ∈ inside := by
      change ((successor ω)^[k] ((successor ω)^[m+1] e)).head ∈ inside
      rw [← iterate_add_apply]
      exact hinside _ (by omega)
    let J := (Finset.range j).filter fun k ↦ ((successor ω)^[k] e').head ∈ active
    have hj := ih j (by omega) e' hjStart hjInside
    have hcard : J.card + 1 ≤ K.card := by
      let P := J.image (fun k ↦ k+(m+1))
      have hdis : m ∉ P := by
        rintro hh
        obtain ⟨k,_,he⟩ := Finset.mem_image.mp hh
        omega
      have hsub : insert m P ⊆ K := by
        intro k hk
        rcases Finset.mem_insert.mp hk with (rfl | hk)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,hma⟩
        · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hl',ha⟩ := Finset.mem_filter.mp hl
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hl'; omega),?_⟩
          rw [iterate_add_apply]
          exact ha
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem hdis,Finset.card_image_of_injective _
        (show Injective (fun k : ℕ ↦ k+(m+1)) from fun _ _ h ↦ Nat.add_right_cancel h)] at hc
    have hprev : dist e.tail.toPoint e'.tail.toPoint ≤ span := by
      rw [ht, ← show (((successor ω)^[m] e).point 1) = ((successor ω)^[m] e).head.toPoint by simp [Dart.point]]
      exact hwire m le_rfl 1 (by norm_num)
    have hv : (successor ω)^[j] e' = (successor ω)^[i] e := by
      change (successor ω)^[j] ((successor ω)^[m+1] e) = _
      rw [← iterate_add_apply,show j+(m+1)=i by omega]
    have hrec := hj
    rw [hv] at hrec
    have hc : (J.card : ℝ)+1 ≤ K.card := by exact_mod_cast hcard
    have heq : span + (((J.card : ℝ)+1)*span) = ((J.card:ℝ)+2)*span := by ring
    calc
      _ ≤ dist e.tail.toPoint e'.tail.toPoint +
          dist e'.tail.toPoint (((successor ω)^[i] e).point u) := dist_triangle _ _ _
      _ ≤ span + (((J.card : ℝ)+1)*span) := add_le_add hprev hrec
      _ = ((J.card:ℝ)+2)*span := heq
      _ ≤ ((K.card:ℝ)+1)*span := mul_le_mul_of_nonneg_right (by linarith only [hc]) hspan

/-- A whole counted circuit has diameter at most four times its
ordinary wire bound times one plus its active-visit cap. -/
theorem transportCircuit_diameter_le_wireCap {inside active : Finset Vertex}
    (ω : Config) (code : Dart ↪ ℕ) (cap : ℕ) (tag : Dart) {span : ℝ} (hspan : 0 ≤ span)
    (hgood : ∀ w : WireEnd inside active, ¬w.hasSpan ω 0 1 span)
    (hTag : tag ∈ transportCircuits code inside active ω cap) :
    diameterAtMost (4*((cap : ℝ)+1)*span) (circuitTrace ω tag) := by
  classical
  let C := circuitTrace ω tag
  have hTag' := (Finset.mem_filter.mp hTag).2
  have hp := hTag'.1.1
  have hpos : 0 < (circuitActiveHeads active C).length := hTag'.2.2.2.1
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
  obtain ⟨hya,b,hb,hby⟩ := mem_circuitActiveHeads.mp hy
  obtain ⟨_,_,hrot,_⟩ := circuitTrace_after_contact hp hb
  let e := successor ω b
  let L := circuitTrace ω e
  have heStart : e.tail ∈ inside ∩ active := by
    rw [show e.tail = b.head from successor_tail ω b,hby]
    exact Finset.mem_inter.mpr ⟨hby ▸ (mem_windowDarts _ _).mp (hTag'.2.1 _ hb) |>.2,hya⟩
  have hget (i : ℕ) (hi : i < L.length) : L[i] = (successor ω)^[i] e := by simp [L,circuitTrace]
  have hin (i : ℕ) (hi : i < L.length) : ((successor ω)^[i] e).head ∈ inside := by
    rw [← hget _ hi]
    exact (mem_windowDarts _ _).mp (hTag'.2.1 _ ((hrot _).mp (List.getElem_mem hi))) |>.2
  have hcard (i : ℕ) (hi : i < L.length) :
      ((Finset.range i).filter fun k ↦ ((successor ω)^[k] e).head ∈ active).card ≤ cap := by
    let K := (Finset.range i).filter fun k ↦ ((successor ω)^[k] e).head ∈ active
    let C' := C.toFinset.filter fun d ↦ d.head ∈ active
    have hm : Set.MapsTo (fun k : ℕ ↦ (successor ω)^[k] e) (K : Set ℕ) (C' : Set Dart) := by
      intro k hk
      obtain ⟨hk',ha⟩ := Finset.mem_filter.mp hk
      have hk'' := (Finset.mem_range.mp hk').trans hi
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hrot _).mp ?_),ha⟩
      change (successor ω)^[k] e ∈ L
      rw [← hget k hk'']
      exact List.getElem_mem _
    have hI : Set.InjOn (fun k : ℕ ↦ (successor ω)^[k] e) (K : Set ℕ) := by
      intro a ha b hb he
      have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1).trans hi
      have hb' := (Finset.mem_range.mp (Finset.mem_filter.mp hb).1).trans hi
      change a < (circuitTrace ω e).length at ha'
      change b < (circuitTrace ω e).length at hb'
      rw [circuitTrace_length] at ha' hb'
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').mp he
    apply (Finset.card_le_card_of_injOn _ hm hI).trans
    have hN : C.Nodup := (circuitTrace_bond_nodup ω tag).of_map
    have hF : C' = (C.filter (fun d ↦ decide (d.head ∈ active))).toFinset := by
      ext a
      simp [C']
    rw [hF,List.toFinset_card_of_nodup (hN.filter _)]
    have hLen : (C.filter (fun d ↦ decide (d.head ∈ active))).length =
        (circuitActiveHeads active C).length := by
      simp only [circuitActiveHeads,List.filter_map,Function.comp_def,List.length_map]
    rw [hLen]
    exact hTag'.2.2.2.2
  have hPt (d : Dart) (hd : d ∈ C) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      dist e.tail.toPoint (d.point u) ≤ ((cap : ℝ)+1)*span := by
    obtain ⟨i,hi,heq⟩ := List.getElem_of_mem ((hrot d).mpr hd)
    rw [hget i hi] at heq
    rw [← heq]
    exact (circuit_prefix_wire_distance_le ω hspan hgood i e heStart
      (fun k hk ↦ hin k (hk.trans_lt hi)) u hu).trans
      (mul_le_mul_of_nonneg_right (add_le_add (by exact_mod_cast hcard i hi) le_rfl) hspan)
  intro d hd f hf u hu v hv
  have hh := dist_triangle (d.point u) e.tail.toPoint (f.point v)
  have hd1 : dist (d.point u) e.tail.toPoint ≤ ((cap : ℝ)+1)*span :=
    (dist_comm _ _).trans_le (hPt d hd u hu)
  have hDist := hh.trans (add_le_add hd1 (hPt f hf v hv))
  exact (euclidean_le_two_supdist _ _).trans
    ((mul_le_mul_of_nonneg_left hDist (by norm_num)).trans_eq (by ring))

end Lorentz.Transport
