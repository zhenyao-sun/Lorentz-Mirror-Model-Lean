import LorentzMirror.Affine.RawMidpointHits

namespace LorentzMirror.Affine.Raw

open Moments Set

variable {d : ℕ}

/-- For all face-root choices in a fixed marked field, use the same finite
graph of consecutive coordinate marks. -/
def physicalMarkGraph (V : CutVolume d) (field : Site d → Bool) :
    SimpleGraph (VolumeSite V) where
  Adj x y := ∃ v : Port d, MarkGap field x.val y.val v
  symm := ⟨fun _ _ ⟨v, h⟩ => ⟨v.opposite, h.reverse⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => h.ne rfl⟩

private noncomputable def physicalNeighbors (V : CutVolume d) (field : Site d → Bool)
    (x : VolumeSite V) : Finset (VolumeSite V) := by
  classical
  exact Finset.univ.filter ((physicalMarkGraph V field).Adj x)

theorem physicalNeighbors_card (V : CutVolume d) (field : Site d → Bool) (x : VolumeSite V) :
    (physicalNeighbors V field x).card ≤ 2 * d := by
  classical
  let N := physicalNeighbors V field x
  have he (y : VolumeSite V) (hy : y ∈ N) : ∃ v, MarkGap field x.val y.val v :=
    (Finset.mem_filter.mp hy).2
  choose pick hgap using he
  by_cases h0 : N.Nonempty
  · obtain ⟨y0, hy0⟩ := h0
    let assign (y : VolumeSite V) := if hy : y ∈ N then pick y hy else pick y0 hy0
    have hcard : N.card ≤ (Finset.univ : Finset (Port d)).card := by
      apply Finset.card_le_card_of_injOn assign (fun _ _ => Finset.mem_univ _)
      intro y hy z hz hh
      change y ∈ N at hy
      change z ∈ N at hz
      have hp : pick y hy = pick z hz := by simpa [assign, hy, hz] using hh
      exact Subtype.ext ((hgap y hy).endpoint_unique (hp.symm ▸ hgap z hz))
    simpa [N, Port, Fintype.card_prod, Nat.mul_comm] using hcard
  · simpa [N, Finset.not_nonempty_iff_eq_empty.mp h0]

noncomputable def physicalBall (V : CutVolume d) (field : Site d → Bool)
    (x : VolumeSite V) : ℕ → Finset (VolumeSite V)
  | 0 => {x}
  | k + 1 => by
      classical
      exact (physicalBall V field x k).biUnion fun y => insert y (physicalNeighbors V field y)

theorem physicalBall_card (V : CutVolume d) (field : Site d → Bool)
    (x : VolumeSite V) (k : ℕ) : (physicalBall V field x k).card ≤ (2 * d + 1) ^ k := by
  classical
  induction k with
  | zero => simp [physicalBall]
  | succ k ih =>
    let W := physicalBall V field x k
    let ext (y : VolumeSite V) := insert y (physicalNeighbors V field y)
    change (W.biUnion ext).card ≤ _
    calc
      _ ≤ ∑ y ∈ W, (ext y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ W, (2 * d + 1) := Finset.sum_le_sum fun y _ =>
        (Finset.card_insert_le y _).trans (Nat.add_le_add_right (physicalNeighbors_card V field y) 1)
      _ = W.card * (2 * d + 1) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

theorem physicalBall_mono (V : CutVolume d) (field : Site d → Bool) (x : VolumeSite V) :
    Monotone (physicalBall V field x) := by
  classical
  apply monotone_nat_of_le_succ
  intro k y hy
  exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_insert_self _ _⟩

theorem physicalBall_walk {V : CutVolume d} {field : Site d → Bool} {x y : VolumeSite V}
    (w : (physicalMarkGraph V field).Walk x y) : y ∈ physicalBall V field x w.length := by
  classical
  induction w using SimpleGraph.Walk.concatRec with
  | Hnil => simp [physicalBall]
  | Hconcat p hp ih =>
    rw [SimpleGraph.Walk.length_concat]
    exact Finset.mem_biUnion.mpr ⟨_, ih, Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hp⟩)⟩

theorem exists_walk_of_mem_physicalBall {V : CutVolume d} {field : Site d → Bool}
    {x y : VolumeSite V} {k : ℕ} (hy : y ∈ physicalBall V field x k) :
    ∃ w : (physicalMarkGraph V field).Walk x y, w.length ≤ k := by
  classical
  induction k generalizing y with
  | zero =>
    have he : y = x := by simpa [physicalBall] using hy
    subst y
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | succ k ih =>
    obtain ⟨z,hz,hyz⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨w,hw⟩ := ih hz
    rcases Finset.mem_insert.mp hyz with rfl | hyz
    · exact ⟨w, hw.trans (Nat.le_succ _)⟩
    · have ha := (Finset.mem_filter.mp hyz).2
      exact ⟨w.concat ha, by rw [SimpleGraph.Walk.length_concat]; exact Nat.succ_le_succ hw⟩

theorem physicalBall_mem_comm {V : CutVolume d} {field : Site d → Bool}
    {x y : VolumeSite V} {k : ℕ} :
    y ∈ physicalBall V field x k ↔ x ∈ physicalBall V field y k := by
  suffices h : ∀ a b : VolumeSite V,
      b ∈ physicalBall V field a k → a ∈ physicalBall V field b k from ⟨h x y,h y x⟩
  intro a b hb
  obtain ⟨w,hw⟩ := exists_walk_of_mem_physicalBall hb
  exact physicalBall_mono V field b (by simpa only [SimpleGraph.Walk.length_reverse] using hw)
    (physicalBall_walk w.reverse)

/-- Rooted bulk windows touching a defect are contained in the union of
the physical balls about the defects, regardless of adaptive reports. -/
theorem physicalBulk_defect_count {V : CutVolume d} (field : Site d → Bool)
    (roots defects : Finset (VolumeSite V)) (k : ℕ) [DecidablePred
      (fun r : VolumeSite V => ∃ x ∈ defects, x ∈ physicalBall V field r k)] :
    (roots.filter (fun r => ∃ x ∈ defects, x ∈ physicalBall V field r k)).card ≤
      defects.card * (2 * d + 1)^k := by
  classical
  calc
    _ ≤ (defects.biUnion (fun x => physicalBall V field x k)).card := by
      apply Finset.card_le_card
      intro r hr
      obtain ⟨x,hx,hball⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.mem_biUnion.mpr ⟨x,hx,physicalBall_mem_comm.mp hball⟩
    _ ≤ ∑ x ∈ defects, (physicalBall V field x k).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ defects, (2 * d + 1)^k :=
      Finset.sum_le_sum fun x _ => physicalBall_card V field x k
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

noncomputable def physicalFaceFiber {R : Type*} {V : CutVolume d}
    (field : Site d → Bool) (roots : Finset R)
    {axis : Fin d} {plane : ℤ} (root : R → FaceRoot V axis plane)
    (x : VolumeSite V) (k : ℕ) : Finset R := by
  classical
  exact roots.filter fun r =>
    (root r).endpoint₁.1 ∈ physicalBall V field x k ∨
      (root r).endpoint₂.1 ∈ physicalBall V field x k

/-- Count sampled face roots from all root-pair transcripts in a fixed
marked field. The common radius ball is taken in the physical mark graph,
so no pair-dependent erased graph enters the multiplicity constant. -/
theorem physicalFaceRootFiber_card {R : Type*} [DecidableEq R] {V : CutVolume d}
    (field : Site d → Bool) (roots : Finset R)
    {axis : Fin d} {plane : ℤ} (root : R → FaceRoot V axis plane)
    (hinj : Set.InjOn (fun r => (root r).bond) (roots : Set R))
    (x : VolumeSite V) (k : ℕ) :
    (physicalFaceFiber field roots root x k).card ≤ (2 * d + 1)^k * (2 * d) := by
  classical
  let B := physicalBall V field x k
  let reaches := fun r => (root r).endpoint₁.1 ∈ B ∨ (root r).endpoint₂.1 ∈ B
  let pick (r : R) := if (root r).endpoint₁.1 ∈ B then (root r).endpoint₁ else (root r).endpoint₂
  have hline (r : R) : (root r).bond ∈ axisLine axis (pick r).1.val := by
    unfold pick
    split
    · exact (root r).line₁
    · exact (root r).line₂
  change (roots.filter reaches).card ≤ _
  calc
    _ ≤ (B ×ˢ (Finset.univ : Finset (Port d))).card := by
      apply Finset.card_le_card_of_injOn pick
      · intro r hr
        change r ∈ roots.filter reaches at hr
        apply Finset.mem_product.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        have hreach := (Finset.mem_filter.mp hr).2
        unfold pick
        split
        · assumption
        · exact hreach.resolve_left (by assumption)
      · intro r hr t ht he
        change r ∈ roots.filter reaches at hr
        change t ∈ roots.filter reaches at ht
        apply hinj (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp ht).1
        apply faceBond_unique (root r).onFace (root t).onFace (hline r)
        simpa only [he] using hline t
    _ ≤ _ := by
      rw [Finset.card_product]
      have hp : (Finset.univ : Finset (Port d)).card = 2 * d := by
        simp [Port, Fintype.card_prod, Nat.mul_comm]
      rw [hp]
      exact Nat.mul_le_mul_right _ (physicalBall_card V field x k)

/-- The same physical transcript certificates also give walks in the
fixed flag graph, which is shared by every choice of sampled windows. -/
theorem physical_markGraph_hits (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (flags : List Bool)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags)) :
    let s := initial lo₁ lo₂ normal K
    let G := latticeTree (physicalMarkGraph V (fun x => (η x).1))
    CertifiedHits G (transcriptRoots cutoff s K flags) K cutoff s flags := by
  let s := initial lo₁ lo₂ normal K
  apply certifiedHits_of_prefixes
  intro j hj hjtrue t rest hp hcon
  have hsplit : flags = flags.take j ++ [true] ++ flags.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j flags, List.drop_eq_getElem_cons hj, hjtrue]
    simp only [List.append_assoc, List.singleton_append]
  have ht : AcceptedRay cutoff s flags t := ⟨flags.take j, flags.drop (j + 1), rest, hsplit, hp, hcon⟩
  refine ⟨fun h => ⟨t, ht, h, rfl⟩, fun h => ?_⟩
  obtain ⟨x, y, hx, _, hy, _, _, _, hgap⟩ :=
    accepted_child_erased_route V cutoff lo₁ lo₂ normal K hc η flags t hfield hreport hintact ht h
  exact ⟨hgap.ne, x.1, y.1, ⟨t.direction, by simpa only [hx, hy] using hgap⟩, hx, hy⟩

theorem physical_markGraph_discovery_walk (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (flags : List Bool)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (x : VolumeSite V) (hx : x.val ∈ transcriptErased cutoff (initial lo₁ lo₂ normal K) flags) :
    ∃ r : VolumeSite V, r.val ∈ transcriptRoots cutoff (initial lo₁ lo₂ normal K) K flags ∧
      ∃ w : (physicalMarkGraph V (fun x => (η x).1)).Walk r x, w.length ≤ K := by
  let s := initial lo₁ lo₂ normal K
  obtain ⟨r, hr, w, hw⟩ := discoveries_bounded_walk _ _ cutoff lo₁ lo₂ normal K flags
    (physical_markGraph_hits V cutoff lo₁ lo₂ normal K hc η flags hfield hreport hintact)
    x.val (List.mem_toFinset.mp hx)
  obtain ⟨hrv, _⟩ := hintact r
    (Finset.mem_union_right _ (transcript_root_mem_erased hr))
  obtain ⟨v, hv⟩ := latticeTree_walk_back (x := ⟨r, hrv⟩) (y := x) w
  exact ⟨⟨r, hrv⟩, hr, v, hv ▸ hw⟩

end LorentzMirror.Affine.Raw
