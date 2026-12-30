module

public import Lorentz.Transport.RetainedDepth

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Geometry Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

private theorem depths_reverse_crossing (depth : CutLine) (e : Dart) :
    depth.Straddles e.reverse ↔ depth.Straddles e := by
  unfold CutLine.Straddles
  rw [Dart.head_reverse, show e.reverse.tail = e.head from rfl, or_comm]

/-- Use the two actual inward stubs of the same completed output.
Reversing the terminal trace preserves its depth crossing and the
region test at that crossing. -/
theorem depthFreshHeads_contains_both_inserted_tails {cut : Finset Vertex} (stub : CutStub cut)
    (ω : Config) (depth : CutLine) (region : Set Point) (active inside : Finset Vertex)
    (n : ℕ) (pre L post : List Dart)
    (htrace : stub.trace ω = pre ++ L ++ post)
    (hshallowPre : ∀ d ∈ pre, ¬ depth.Straddles d)
    (hshallowPost : ∀ d ∈ post, ¬ depth.Straddles d)
    (hcross : ∃ d ∈ L, depth.Straddles d)
    (hregion : ∀ d ∈ L, depth.Straddles d →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (d.point t) = depth.level ∧ d.point t ∈ region)
    (hinside : ∀ d ∈ L, d.head ∈ inside ∧ d.tail ∈ inside)
    (hdisL : ∀ d ∈ activeArrivals active L, d.head ∉ ((activeArrivals active pre).map Dart.head).toFinset)
    (hdisR : ∀ d ∈ activeArrivals active (L.reverse.map Dart.reverse),
      d.head ∉ ((activeArrivals active (post.reverse.map Dart.reverse)).map Dart.head).toFinset)
    (hnodupL : ((activeArrivals active L).map Dart.head).Nodup)
    (hnodupR : ((activeArrivals active (L.reverse.map Dart.reverse)).map Dart.head).Nodup)
    (hcapL : (activeArrivals active L).length ≤ n)
    (hcapR : (activeArrivals active (L.reverse.map Dart.reverse)).length ≤ n) :
    let keep (d : Dart) := !decide (depth.Straddles d)
    List.IsPrefix (activeArrivals active (L.dropWhile keep))
      (depthFreshHeads depth region active inside n (stub.trace ω)) ∧
    List.IsPrefix (activeArrivals active ((L.reverse.map Dart.reverse).dropWhile keep))
      (depthFreshHeads depth region active inside n ((reverseStub stub ω).trace ω)) := by
  intro keep
  refine ⟨depthFreshHeads_contains_inserted_tail stub ω depth region active inside n pre L post
    htrace hshallowPre hcross hregion (fun d hd ↦ (hinside d hd).1) hdisL hnodupL hcapL,?_⟩
  have htrace' : (reverseStub stub ω).trace ω =
      post.reverse.map Dart.reverse ++ L.reverse.map Dart.reverse ++ pre.reverse.map Dart.reverse := by
    rw [reverseStub_trace,htrace]
    simp only [List.reverse_append,List.map_append,List.append_assoc]
  refine depthFreshHeads_contains_inserted_tail (reverseStub stub ω) ω depth region active inside n
    (post.reverse.map Dart.reverse) (L.reverse.map Dart.reverse) (pre.reverse.map Dart.reverse)
    htrace' ?_ ?_ ?_ ?_ hdisR hnodupR hcapR
  · intro d hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    exact (depths_reverse_crossing depth e).not.mpr (hshallowPost e (List.mem_reverse.mp he))
  · obtain ⟨d,hd,hdeep⟩ := hcross
    exact ⟨d.reverse,List.mem_map_of_mem (List.mem_reverse.mpr hd), (depths_reverse_crossing depth d).mpr hdeep⟩
  · intro d hd hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    obtain ⟨t,ht,hx,htR⟩ := hregion e (List.mem_reverse.mp he) ((depths_reverse_crossing depth e).mp hc)
    exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by rwa [Dart.point_reverse],by rwa [Dart.point_reverse]⟩
  · intro d hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    simpa only [Dart.head_reverse] using (hinside e (List.mem_reverse.mp he)).2

private theorem physicalDepthEntry_score_nonneg {cut : Finset Vertex} (stub : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (x : ↥(inside ∩ active) → Pairing)
    (u : ExposedVertex inside active → ℝ) (cap : ℕ) :
    0 ≤ (depthScoreChargeAt base cut u cap (physicalDepthEntry stub depth region base x)
        (completionColors (fill (inside ∩ active) base x))).score :=
  depthScoreChargeAt_nonneg base cut u cap _ _

/-- A step between two named active ends can be paid for by the
physical active star, even if the ordinary wire is a loop. -/
theorem activeWire_step_le_star (ω : Config) (u : LabelVertex inside active → ℝ)
    (d : Incidence (Wires inside active ω)) (l r : Active inside active)
    (hl : (exterior ω).depart d = .inl l) (hr : (exterior ω).arrive d = .inl r) :
    (u (.inl (.inl l)) - u (.inl (.inl r))) ^ 2 ≤ activeStar ω u l := by
  have hstep : (u (.inl (.inl l)) - u (.inl (.inl r))) ^ 2 = stepSq ω u d.1 := by
    rw [← hl, ← hr]
    rcases d with ⟨e,b⟩
    cases b
    · rfl
    · change (u (.inl (headVertex ω e)) - u (.inl (tailVertex ω e))) ^ 2 =
        (u (.inl (tailVertex ω e)) - u (.inl (headVertex ω e))) ^ 2
      ring
  have hstar : stepSq ω u d.1 ≤
      (if tailVertex ω d.1 = .inl l then stepSq ω u d.1 else 0) +
      (if headVertex ω d.1 = .inl l then stepSq ω u d.1 else 0) := by
    rcases d with ⟨e,b⟩
    cases b
    · have h : tailVertex ω e = .inl l := hl
      simp only [h,ite_true]
      exact le_add_of_nonneg_right (by split <;> simp [stepSq, sq_nonneg])
    · have h : headVertex ω e = .inl l := hl
      simp only [h,ite_true]
      exact le_add_of_nonneg_left (by split <;> simp [stepSq, sq_nonneg])
  rw [hstep]
  refine hstar.trans ?_
  unfold activeStar
  apply Finset.single_le_sum (f := fun e : Wires inside active ω ↦
    (if tailVertex ω e = .inl l then stepSq ω u e else 0) +
    (if headVertex ω e = .inl l then stepSq ω u e else 0)) _ (Finset.mem_univ _)
  intro e _
  exact add_nonneg (by split <;> simp [stepSq, sq_nonneg]) (by split <;> simp [stepSq, sq_nonneg])

/-- Use the actual two fixed-stub depth scores for the endpoint gap of
an ordered active passage. If their split ranks coincide, the gap
between lists is paid by the named intervening ordinary wire. -/
theorem physicalDepthEndpoint_gap_le_scores {cut : Finset Vertex}
    (left right : CutStub cut) (depth : CutLine) (region : Set Point) (base : Config)
    (x : ↥(inside ∩ active) → Pairing) (u : LabelVertex inside active → ℝ)
    (walk : ℕ → Active inside active) (cap : ℕ) {n i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n+1)
    (hfront : ∀ k, i ≤ k → k ≤ n → ∃ d ∈ depthFreshHeads depth region active (inside ∩ cut) cap
      (left.trace (fill (inside ∩ active) base x)), d.head = (walk k).val)
    (hback : ∀ k, k < j → ∃ d ∈ depthFreshHeads depth region active (inside ∩ cut) cap
      (right.trace (fill (inside ∩ active) base x)), d.head = (walk k).val)
    (hbridge : i = j → 0 < i → i ≤ n → ∃ d : Incidence (Wires inside active base),
      (exterior base).depart d = .inl (walk (i-1)) ∧ (exterior base).arrive d = .inl (walk i)) :
    let score (a : CutStub cut) := (depthScoreChargeAt base cut (fun w ↦ u (.inl w)) cap
      (physicalDepthEntry a depth region base x) (completionColors (fill (inside ∩ active) base x))).score
    (u (.inl (.inl (walk 0))) - u (.inl (.inl (walk n)))) ^ 2 ≤
      3 * (score left + score right + if i = j ∧ 0 < i ∧ i ≤ n then activeStar base u (walk (i-1)) else 0) := by
  intro score
  let label (k : ℕ) := u (.inl (.inl (walk k)))
  have hp (a : CutStub cut) (p q : ℕ)
      (hp : ∃ d ∈ depthFreshHeads depth region active (inside ∩ cut) cap
        (a.trace (fill (inside ∩ active) base x)), d.head = (walk p).val)
      (hq : ∃ d ∈ depthFreshHeads depth region active (inside ∩ cut) cap
        (a.trace (fill (inside ∩ active) base x)), d.head = (walk q).val) :
      (label p - label q)^2 ≤ score a := by
    obtain ⟨d,hd,hd'⟩ := hp
    obtain ⟨e,he,he'⟩ := hq
    exact physicalDepthEntry_score_ge_of_members a depth region base x (fun w ↦ u (.inl w)) cap
      (walk p) (walk q) d e hd he hd' he'
  have h := endpoint_gap_sq_le_two_depth_scores label hij hj
    (physicalDepthEntry_score_nonneg left depth region base x (fun w ↦ u (.inl w)) cap)
    (physicalDepthEntry_score_nonneg right depth region base x (fun w ↦ u (.inl w)) cap)
    (fun p q h₁ h₂ h₃ h₄ ↦ hp left p q (hfront p h₁ h₂) (hfront q h₃ h₄))
    (fun p q h₁ h₂ ↦ hp right p q (hback p h₁) (hback q h₂))
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ?_) (by norm_num))
  split
  · rename_i hb
    obtain ⟨d,hd,he⟩ := hbridge hb.1 hb.2.1 hb.2.2
    exact activeWire_step_le_star base u d (walk (i-1)) (walk i) hd he
  · exact le_rfl

end Lorentz.Transport
