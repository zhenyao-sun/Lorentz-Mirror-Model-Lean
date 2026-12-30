module

public import Lorentz.NetworkSwitch

@[expose] public section

namespace Lorentz.Network

/-- Exterior ordinary wires still carry two named ends. Parallel wires
are separate elements of `E` and a loop contributes two incidences. -/
structure Exterior (V E : Type*) where
  tail : E → V
  head : E → V

namespace Exterior

variable {V E : Type*}

def degree [Fintype E] [DecidableEq V] (G : Exterior V E) (v : V) : ℕ :=
  (Finset.univ.filter (fun e => G.tail e = v)).card +
    (Finset.univ.filter (fun e => G.head e = v)).card

def wireSq (G : Exterior V E) (η : V → ℝ) (e : E) : ℝ :=
  (η (G.tail e) - η (G.head e)) ^ 2

def endSq (G : Exterior V E) (η : V → ℝ) (e : E) : ℝ :=
  η (G.tail e) ^ 2 + η (G.head e) ^ 2

private theorem sum_by_end [Fintype V] [Fintype E] [DecidableEq V]
    (wires : Finset E) (endAt : E → V) (f : V → ℝ) :
    (∑ e ∈ wires, f (endAt e)) = ∑ v, ((wires.filter (fun e => endAt e = v)).card : ℝ) * f v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := endAt)
    (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _) (fun e => f (endAt e))]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = ∑ _e ∈ wires.filter (fun e => endAt e = v), f v := by
      exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    _ = _ := by simp [nsmul_eq_mul]

theorem sum_endSq [Fintype V] [Fintype E] [DecidableEq V] (G : Exterior V E) (η : V → ℝ) :
    (∑ e, G.endSq η e) = ∑ v, (G.degree v : ℝ) * η v ^ 2 := by
  simp only [endSq, Finset.sum_add_distrib, degree, Nat.cast_add, add_mul]
  rw [sum_by_end Finset.univ G.tail (fun v => η v ^ 2), sum_by_end Finset.univ G.head (fun v => η v ^ 2)]

/-- Total capacity of the unused slots, including terminal penalties.
The tree wires point from parent to child. Root vertices have at most
three exterior slots, and the other retained vertices have at most
four before assigning one to their parent. -/
theorem exterior_slot_budget [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Exterior V E) (live roots terminals : Finset V) (tree : Finset E)
    (η : V → ℝ) (hroot : roots ⊆ live) (hsupport : ∀ v ∉ live, η v = 0)
    (hchild : tree.image G.head = live \ roots) (hinj : Set.InjOn G.head ↑tree)
    (hdecay : ∀ e ∈ tree, η (G.head e) = η (G.tail e) / 3)
    (hdegree : ∀ v ∈ live, G.degree v + (if v ∈ terminals then 3 else 0) ≤
      if v ∈ roots then 3 else 4) :
    (∑ e ∈ tree, G.wireSq η e) +
      (2 / 3) * (∑ e ∈ Finset.univ \ tree, G.endSq η e) +
      2 * (∑ v ∈ terminals, η v ^ 2) ≤ 2 * (∑ v ∈ roots, η v ^ 2) := by
  have htree :
      (∑ e ∈ tree, G.wireSq η e) - (2 / 3) * (∑ e ∈ tree, G.endSq η e) =
        -(8 / 3) * (∑ v ∈ live \ roots, η v ^ 2) := by
    rw [← hchild, Finset.sum_image hinj]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e he
    rw [wireSq, endSq, hdecay e he]
    ring
  have hcapacity :
      (∑ e, G.endSq η e) + 3 * (∑ v ∈ terminals, η v ^ 2) ≤
        3 * (∑ v ∈ roots, η v ^ 2) + 4 * (∑ v ∈ live \ roots, η v ^ 2) := by
    rw [G.sum_endSq, show terminals = Finset.univ.filter (fun v => v ∈ terminals) by simp,
      Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hm : (∑ v, ((G.degree v : ℝ) * η v ^ 2 + 3 * (if v ∈ terminals then η v ^ 2 else 0))) =
        (∑ v ∈ live, ((G.degree v : ℝ) * η v ^ 2 + 3 * (if v ∈ terminals then η v ^ 2 else 0))) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by simp [hsupport v hv]
    rw [hm, ← Finset.sum_sdiff hroot]
    rw [add_comm (∑ v ∈ roots, 3 * η v ^ 2)]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro v hv
      have hv' := (Finset.mem_sdiff.mp hv)
      have hd := hdegree v hv'.1
      simp only [hv'.2, ite_false] at hd
      by_cases ht : v ∈ terminals <;> simp [ht] at hd ⊢
      · have hd' : (G.degree v : ℝ) ≤ 1 := by exact_mod_cast hd
        have hh : (G.degree v : ℝ) + 3 ≤ 4 := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (η v))]
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
    · apply Finset.sum_le_sum
      intro v hv
      have hd := hdegree v (hroot hv)
      simp only [hv, ite_true] at hd
      by_cases ht : v ∈ terminals <;> simp [ht] at hd ⊢
      · have hd' : (G.degree v : ℝ) = 0 := by exact_mod_cast hd
        have hh : (G.degree v : ℝ) + 3 ≤ 3 := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (η v))]
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
  have hpartition := Finset.sum_sdiff (f := fun e => G.endSq η e) (Finset.subset_univ tree)
  linarith only [htree, hcapacity, hpartition]

/-- A forest oriented away from the four switch neighbors. The
reachable vertices are closed under ordinary edges. Depth is a distance
to the closest root, and the tree stays within the assigned cell. -/
structure RootForest [Fintype E] [DecidableEq V] (G : Exterior V E) where
  reachable : Finset V
  root : Fin 4 ↪ V
  cell : V → Fin 4
  depth : V → ℕ
  tree : Finset E
  terminal : Finset V
  root_reachable : ∀ i, root i ∈ reachable
  root_cell : ∀ i, cell (root i) = i
  root_depth : ∀ i, depth (root i) = 0
  depth_zero : ∀ v ∈ reachable, depth v = 0 → v = root (cell v)
  tree_head_inj : Set.InjOn G.head ↑tree
  tree_child : tree.image G.head = reachable.filter (fun v => 0 < depth v)
  tree_tail : ∀ e ∈ tree, G.tail e ∈ reachable
  tree_cell : ∀ e ∈ tree, cell (G.tail e) = cell (G.head e)
  tree_depth : ∀ e ∈ tree, depth (G.tail e) + 1 = depth (G.head e)
  edge_reach : ∀ e, G.tail e ∈ reachable ↔ G.head e ∈ reachable
  edge_depth : ∀ e, G.tail e ∈ reachable →
    depth (G.tail e) ≤ depth (G.head e) + 1 ∧ depth (G.head e) ≤ depth (G.tail e) + 1
  degree_le : ∀ v ∈ reachable, G.degree v + (if v ∈ terminal then 3 else 0) ≤
    if depth v = 0 then 3 else 4

namespace RootForest

variable [Fintype E] [DecidableEq V] {G : Exterior V E}

def layer (F : RootForest G) (i : Fin 4) (k : ℕ) : Finset V :=
  F.reachable.filter (fun v => F.cell v = i ∧ F.depth v = k)

private theorem exists_parent (F : RootForest G) {v : V} (hv : v ∈ F.reachable)
    (hd : 0 < F.depth v) : ∃ e ∈ F.tree, G.head e = v := by
  apply Finset.mem_image.mp
  rw [F.tree_child, Finset.mem_filter]
  exact ⟨hv, hd⟩

private theorem outgoing_card_le_three (F : RootForest G) (v : V) (hv : v ∈ F.reachable) :
    (Finset.univ.filter (fun e : E => G.tail e = v)).card ≤ 3 := by
  have hdeg := F.degree_le v hv
  have ht : 0 ≤ (if v ∈ F.terminal then 3 else 0 : ℕ) := Nat.zero_le _
  unfold degree at hdeg
  by_cases h : F.depth v = 0
  · rw [ite_eq_left h] at hdeg
    omega
  · rw [ite_eq_right h] at hdeg
    obtain ⟨e, _, he⟩ := F.exists_parent hv (Nat.pos_of_ne_zero h)
    have hcard : 0 < (Finset.univ.filter (fun e : E => G.head e = v)).card := by
      exact Finset.card_pos.mpr ⟨e, by simp [he]⟩
    omega

/-- Each additional depth multiplies the maximal population by at most
three. This counts children through their actual named parent wires. -/
theorem layer_card_le (F : RootForest G) (i : Fin 4) (k : ℕ) :
    (F.layer i k).card ≤ 3 ^ k := by
  classical
  induction k with
  | zero =>
    rw [pow_zero, ← Finset.card_singleton (F.root i)]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hr, hc, hd⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_singleton.mpr ((F.depth_zero v hr hd).trans (congrArg F.root hc))
  | succ k ih =>
    let S := F.tree.filter fun e => G.head e ∈ F.layer i (k + 1)
    have him : S.image G.head = F.layer i (k + 1) := by
      ext v
      constructor
      · intro hv
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp he).2
      · intro hv
        have h := Finset.mem_filter.mp hv
        obtain ⟨e, he, heq⟩ := F.exists_parent h.1 (by rw [h.2.2]; omega)
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, heq ▸ hv⟩, heq⟩
    have hinj : Set.InjOn G.head ↑S :=
      F.tree_head_inj.mono (fun _ he => (Finset.mem_filter.mp he).1)
    have hmaps (e : E) (he : e ∈ S) : G.tail e ∈ F.layer i k := by
      obtain ⟨ht, hh⟩ := Finset.mem_filter.mp he
      obtain ⟨_, hc, hd⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_filter.mpr ⟨F.tree_tail e ht, (F.tree_cell e ht).trans hc,
        Nat.add_right_cancel ((F.tree_depth e ht).trans hd)⟩
    rw [← him, Finset.card_image_of_injOn hinj, Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      _ ≤ ∑ _v ∈ F.layer i k, 3 := by
        apply Finset.sum_le_sum
        intro v hv
        apply le_trans (Finset.card_le_card (s := S.filter _) (t := Finset.univ.filter _) ?_)
          (F.outgoing_card_le_three v (Finset.mem_filter.mp hv).1)
        intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      _ ≤ _ := by simp [pow_succ, Nat.mul_comm, Nat.mul_le_mul_left _ ih]

/-- The live portion of the tree at the exploration radius. -/
def live (F : RootForest G) (r : ℕ) : Finset V :=
  F.reachable.filter fun v => F.depth v ≤ r

def boundary (F : RootForest G) (r : ℕ) : Finset V :=
  F.reachable.filter fun v => F.depth v = r

def cut (F : RootForest G) (r : ℕ) : Finset E :=
  Finset.univ.filter fun e =>
    (G.tail e ∈ F.live r ∧ G.head e ∉ F.live r) ∨
    (G.head e ∈ F.live r ∧ G.tail e ∉ F.live r)

def cutDegree (F : RootForest G) (r : ℕ) (v : V) : ℕ :=
  ((F.cut r).filter fun e => G.tail e = v).card +
    ((F.cut r).filter fun e => G.head e = v).card

noncomputable def perturb (F : RootForest G) (r : ℕ) (z : Fin 4 → ℝ) (v : V) : ℝ :=
  if v ∈ F.live r then (1 / 3 : ℝ) ^ F.depth v * z (F.cell v) else 0

private theorem cut_tail_depth (F : RootForest G) {r : ℕ} {e : E}
    (h : G.tail e ∈ F.live r) (h' : G.head e ∉ F.live r) :
    F.depth (G.tail e) = r := by
  obtain ⟨hr, hd⟩ := Finset.mem_filter.mp h
  have hr' := (F.edge_reach e).mp hr
  have hd' : ¬F.depth (G.head e) ≤ r := fun hh => h' (Finset.mem_filter.mpr ⟨hr', hh⟩)
  have hb := (F.edge_depth e hr).2
  omega

private theorem cut_head_depth (F : RootForest G) {r : ℕ} {e : E}
    (h : G.head e ∈ F.live r) (h' : G.tail e ∉ F.live r) :
    F.depth (G.head e) = r := by
  obtain ⟨hr, hd⟩ := Finset.mem_filter.mp h
  have hr' := (F.edge_reach e).mpr hr
  have hd' : ¬F.depth (G.tail e) ≤ r := fun hh => h' (Finset.mem_filter.mpr ⟨hr', hh⟩)
  have hb := (F.edge_depth e hr').1
  omega

private theorem cutDegree_zero_of_inner (F : RootForest G) {r : ℕ} {v : V}
    (hv : v ∈ F.live r) (hd : F.depth v ≠ r) : F.cutDegree r v = 0 := by
  have ht : ((F.cut r).filter (fun e => G.tail e = v)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he, hloc⟩ := Finset.mem_filter.mp he
    have hs : (G.tail e ∈ F.live r ∧ G.head e ∉ F.live r) ∨
        (G.head e ∈ F.live r ∧ G.tail e ∉ F.live r) := (Finset.mem_filter.mp he).2
    rcases hs with ⟨ha, hb⟩ | ⟨_, ha⟩
    · exact hd (hloc ▸ F.cut_tail_depth ha hb)
    · exact ha (hloc.symm ▸ hv)
  have hh : ((F.cut r).filter (fun e => G.head e = v)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he, hloc⟩ := Finset.mem_filter.mp he
    have hs : (G.tail e ∈ F.live r ∧ G.head e ∉ F.live r) ∨
        (G.head e ∈ F.live r ∧ G.tail e ∉ F.live r) := (Finset.mem_filter.mp he).2
    rcases hs with ⟨_, ha⟩ | ⟨ha, hb⟩
    · exact ha (hloc.symm ▸ hv)
    · exact hd (hloc ▸ F.cut_head_depth ha hb)
  simp [cutDegree, ht, hh]

/-- At a retained vertex there are at most three cut incidences. For a
nonroot the incoming tree wire stays inside the truncation. -/
theorem cutDegree_le_three (F : RootForest G) {r : ℕ} {v : V}
    (hv : v ∈ F.live r) : F.cutDegree r v ≤ 3 := by
  obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hv
  have hdeg := F.degree_le v hr
  let T := Finset.univ.filter (fun e : E => G.tail e = v)
  let H := Finset.univ.filter (fun e : E => G.head e = v)
  let Tc := (F.cut r).filter (fun e => G.tail e = v)
  let Hc := (F.cut r).filter (fun e => G.head e = v)
  have hTs : Tc ⊆ T := fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
  have hHs : Hc ⊆ H := fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
  have ht := Finset.card_le_card hTs
  have hh := Finset.card_le_card hHs
  change Tc.card + Hc.card ≤ 3
  change T.card + H.card + (if v ∈ F.terminal then 3 else 0) ≤ _ at hdeg
  by_cases h : F.depth v = 0
  · simp only [h, ite_true] at hdeg
    omega
  · rw [ite_eq_right h] at hdeg
    obtain ⟨e, he, heq⟩ := F.exists_parent hr (Nat.pos_of_ne_zero h)
    have htmem : G.tail e ∈ F.live r := by
      refine Finset.mem_filter.mpr ⟨F.tree_tail e he, ?_⟩
      have h := F.tree_depth e he
      rw [heq] at h
      omega
    have hnot : e ∉ Hc := by
      intro hm
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2 with ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hn (heq ▸ hv)
      · exact hn htmem
    have hH : e ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    have hstrict : Hc ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hHs, fun heq => hnot (heq ▸ hH)⟩
    have hh' := Finset.card_lt_card hstrict
    omega

private theorem boundary_perturb_sq_le [Fintype V] (F : RootForest G) (r : ℕ) (z : Fin 4 → ℝ) :
    (∑ v ∈ F.boundary r, F.perturb r z v ^ 2) ≤ (1 / 3 : ℝ) ^ r * centeredStar z := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := F.cell) (t := (Finset.univ : Finset (Fin 4)))
    (fun _ _ => Finset.mem_univ _) (fun v => F.perturb r z v ^ 2)]
  unfold centeredStar
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : (F.boundary r).filter (fun v => F.cell v = i) = F.layer i r := by
    ext v
    simp only [boundary, layer, Finset.mem_filter]
    tauto
  rw [he]
  have hsum : (∑ v ∈ F.layer i r, F.perturb r z v ^ 2) =
      (F.layer i r).card * (((1 / 3 : ℝ) ^ r * z i) ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hr, hc, hd⟩ := Finset.mem_filter.mp hv
    have ht : v ∈ F.live r := Finset.mem_filter.mpr ⟨hr, hd.le⟩
    simp [perturb, ht, hc, hd]
  rw [hsum]
  have hcard : ((F.layer i r).card : ℝ) ≤ (3 : ℝ) ^ r := by exact_mod_cast F.layer_card_le i r
  apply (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq
  rw [mul_pow, ← mul_assoc, pow_two ((1 / 3 : ℝ) ^ r), ← mul_assoc, ← mul_pow]
  norm_num

/-- The *entire* cutoff excess is at most the geometric remainder.
This uses the missing forward slots and the bound on the terminal layer. -/
theorem cutoff_excess_le [Fintype V] (F : RootForest G) (r : ℕ) (z : Fin 4 → ℝ) :
    (1 / 3 : ℝ) * (∑ e ∈ F.cut r, G.endSq (F.perturb r z) e) ≤
      (1 / 3 : ℝ) ^ r * centeredStar z := by
  have he : (∑ e ∈ F.cut r, G.endSq (F.perturb r z) e) =
      ∑ v, (F.cutDegree r v : ℝ) * F.perturb r z v ^ 2 := by
    unfold endSq cutDegree
    simp only [Finset.sum_add_distrib, Nat.cast_add, add_mul]
    rw [sum_by_end (F.cut r) G.tail (fun v => F.perturb r z v ^ 2),
        sum_by_end (F.cut r) G.head (fun v => F.perturb r z v ^ 2)]
  rw [he]
  have hc : (∑ v, (F.cutDegree r v : ℝ) * F.perturb r z v ^ 2) ≤
      3 * (∑ v ∈ F.boundary r, F.perturb r z v ^ 2) := by
    rw [Finset.mul_sum, show F.boundary r = Finset.univ.filter (fun v => v ∈ F.boundary r) by simp,
      Finset.sum_filter]
    apply Finset.sum_le_sum
    intro v _
    by_cases h : v ∈ F.live r
    · by_cases hd : F.depth v = r
      · have hb : v ∈ F.boundary r := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, hd⟩
        rw [ite_eq_left hb]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast F.cutDegree_le_three h) (sq_nonneg _)
      · have hb : v ∉ F.boundary r := fun hh => hd (Finset.mem_filter.mp hh).2
        simp [F.cutDegree_zero_of_inner h hd, hb]
    · have hb : v ∉ F.boundary r := fun hh => h
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2.le⟩)
      simp [perturb, h, hb]
  linarith only [hc, F.boundary_perturb_sq_le r z]


def roots (F : RootForest G) : Finset V := Finset.univ.map F.root

def treeInside (F : RootForest G) (r : ℕ) : Finset E := F.tree.filter fun e => G.head e ∈ F.live r

theorem root_mem_live (F : RootForest G) (r : ℕ) (i : Fin 4) : F.root i ∈ F.live r :=
  Finset.mem_filter.mpr ⟨F.root_reachable i, by simp [F.root_depth]⟩

theorem mem_roots_iff (F : RootForest G) {v : V} (hv : v ∈ F.reachable) :
    v ∈ F.roots ↔ F.depth v = 0 := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
    exact F.root_depth i
  · intro h
    exact Finset.mem_map.mpr ⟨F.cell v, Finset.mem_univ _, (F.depth_zero v hv h).symm⟩

theorem treeInside_tail (F : RootForest G) {r : ℕ} {e : E} (he : e ∈ F.treeInside r) :
    G.tail e ∈ F.live r := by
  obtain ⟨ht, hh⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨F.tree_tail e ht, ?_⟩
  have hd := (Finset.mem_filter.mp hh).2
  have hh' := F.tree_depth e ht
  omega

/-- Total deterministic slot allowance of the truncated forest. -/
theorem truncated_slot_budget [Fintype V] [DecidableEq E] (F : RootForest G)
    (r : ℕ) (z : Fin 4 → ℝ) :
    (∑ e ∈ F.treeInside r, G.wireSq (F.perturb r z) e) +
      (2 / 3) * (∑ e ∈ Finset.univ \ F.treeInside r, G.endSq (F.perturb r z) e) +
      2 * (∑ v ∈ F.terminal, F.perturb r z v ^ 2) ≤ 2 * centeredStar z := by
  have hroot : F.roots ⊆ F.live r := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    exact F.root_mem_live r i
  have hchild : (F.treeInside r).image G.head = F.live r \ F.roots := by
    classical
    ext v
    constructor
    · intro hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨het, hel⟩ := Finset.mem_filter.mp he
      have hd := F.tree_depth e het
      refine Finset.mem_sdiff.mpr ⟨hel, ?_⟩
      rw [F.mem_roots_iff (Finset.mem_filter.mp hel).1]
      omega
    · intro hv
      obtain ⟨hl, hn⟩ := Finset.mem_sdiff.mp hv
      have hr := (Finset.mem_filter.mp hl).1
      rw [F.mem_roots_iff hr] at hn
      obtain ⟨e, he, hhead⟩ := F.exists_parent hr (Nat.pos_of_ne_zero hn)
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hhead.symm ▸ hl⟩, hhead⟩
  have hdecay (e : E) (he : e ∈ F.treeInside r) :
      F.perturb r z (G.head e) = F.perturb r z (G.tail e) / 3 := by
    obtain ⟨ht, hh⟩ := Finset.mem_filter.mp he
    unfold perturb
    rw [ite_eq_left hh, ite_eq_left (F.treeInside_tail he), ← F.tree_depth e ht,
      ← F.tree_cell e ht, pow_succ]
    ring
  have hd (v : V) (hv : v ∈ F.live r) :
      G.degree v + (if v ∈ F.terminal then 3 else 0) ≤ if v ∈ F.roots then 3 else 4 := by
    have hv' := (Finset.mem_filter.mp hv).1
    have hs := F.degree_le v hv'
    by_cases h : F.depth v = 0
    · rw [ite_eq_left ((F.mem_roots_iff hv').2 h)]
      simpa only [ite_eq_left h] using hs
    · rw [ite_eq_right (fun hh => h ((F.mem_roots_iff hv').1 hh))]
      simpa only [ite_eq_right h] using hs
  have h := G.exterior_slot_budget (F.live r) F.roots F.terminal (F.treeInside r)
    (F.perturb r z) hroot (fun _ h => by simp [perturb, h]) hchild
    (F.tree_head_inj.mono (fun _ he => (Finset.mem_filter.mp he).1)) hdecay hd
  unfold roots at h
  simp only [Finset.sum_map, perturb, ite_eq_left (F.root_mem_live r _), F.root_depth,
    F.root_cell, pow_zero, one_mul] at h
  exact h


def cross (F : RootForest G) (r : ℕ) : Finset E :=
  Finset.univ.filter fun e =>
    G.tail e ∈ F.live r ∧ G.head e ∈ F.live r ∧ F.cell (G.tail e) ≠ F.cell (G.head e)

noncomputable def exteriorExcess [DecidableEq E] (F : RootForest G) (r : ℕ)
    (z : Fin 4 → ℝ) (e : E) : ℝ :=
  G.wireSq (F.perturb r z) e - (2 / 3) * G.endSq (F.perturb r z) e -
    if e ∈ F.cut r then (1 / 3) * G.endSq (F.perturb r z) e else 0

private theorem mean_mono_local {f g : Fin 3 → ℝ} (h : ∀ p, f p ≤ g p) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (by norm_num)

theorem exteriorExcess_mean_le [DecidableEq E] (F : RootForest G) (r : ℕ)
    (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0) (e : E) :
    uniformMean (fun p => F.exteriorExcess r (switchShift f p) e) ≤
      if e ∈ F.cross r then
        4 * centeredStar f * (1 / 3 : ℝ) ^ (F.depth (G.tail e) + F.depth (G.head e) + 3)
      else 0 := by
  by_cases h₁ : G.tail e ∈ F.live r <;> by_cases h₂ : G.head e ∈ F.live r
  · have hcut : e ∉ F.cut r := by simp [cut, h₁, h₂]
    have hd := F.edge_depth e (Finset.mem_filter.mp h₁).1
    by_cases hc : F.cell (G.tail e) = F.cell (G.head e)
    · have hcross : e ∉ F.cross r := by simp [cross, h₁, h₂, hc]
      rw [ite_eq_right hcross]
      trans uniformMean (fun _ => 0)
      · apply mean_mono_local
        intro p
        simp only [exteriorExcess, wireSq, endSq, perturb, ite_eq_right hcut, ite_eq_left h₁,
          ite_eq_left h₂, sub_zero, hc]
        let a := F.depth (G.tail e)
        let b := F.depth (G.head e)
        let z := switchShift f p (F.cell (G.head e))
        change ((1 / 3 : ℝ) ^ a * z - (1 / 3 : ℝ) ^ b * z) ^ 2 -
          (2 / 3) * (((1 / 3 : ℝ) ^ a * z) ^ 2 + ((1 / 3 : ℝ) ^ b * z) ^ 2) ≤ 0
        have h : a = b ∨ a = b + 1 ∨ b = a + 1 := by dsimp [a, b]; omega
        rcases h with h | h | h
        · rw [h]
          nlinarith only [sq_nonneg ((1 / 3 : ℝ) ^ b * z)]
        · rw [h, pow_succ (1 / 3 : ℝ) b]
          nlinarith only [sq_nonneg ((1 / 3 : ℝ) ^ b * z)]
        · rw [h, pow_succ (1 / 3 : ℝ) a]
          nlinarith only [sq_nonneg ((1 / 3 : ℝ) ^ a * z)]
      · simp [uniformMean]
    · have hcross : e ∈ F.cross r := by simp [cross, h₁, h₂, hc]
      rw [ite_eq_left hcross]
      simpa only [exteriorExcess, wireSq, endSq, perturb, ite_eq_right hcut, ite_eq_left h₁,
        ite_eq_left h₂, sub_zero] using centered_cross_edge_charge f hf
        (F.cell (G.tail e)) (F.cell (G.head e)) (F.depth (G.tail e)) (F.depth (G.head e)) hd.1 hd.2
  · have hcut : e ∈ F.cut r := by simp [cut, h₁, h₂]
    have hcross : e ∉ F.cross r := by simp [cross, h₂]
    simp only [exteriorExcess, wireSq, endSq, perturb, ite_eq_left hcut, ite_eq_right hcross,
      ite_eq_left h₁, ite_eq_right h₂]
    unfold uniformMean
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    apply Finset.sum_nonpos
    intro p _
    ring_nf
    exact le_rfl
  · have hcut : e ∈ F.cut r := by simp [cut, h₁, h₂]
    have hcross : e ∉ F.cross r := by simp [cross, h₁]
    simp only [exteriorExcess, wireSq, endSq, perturb, ite_eq_left hcut, ite_eq_right hcross,
      ite_eq_right h₁, ite_eq_left h₂]
    unfold uniformMean
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    apply Finset.sum_nonpos
    intro p _
    ring_nf
    exact le_rfl
  · have hcut : e ∉ F.cut r := by simp [cut, h₁, h₂]
    have hcross : e ∉ F.cross r := by simp [cross, h₁]
    simp [uniformMean, exteriorExcess, wireSq, endSq, perturb, hcut, hcross, h₁, h₂]


/-- A path following named parent pointers of the forest. The two lists
keep the vertex order and the actual wire names. -/
inductive ParentPath (F : RootForest G) : V → V → List E → List V → Prop
  | nil (v : V) : ParentPath F v v [] [v]
  | cons {e : E} {last : V} {es : List E} {vs : List V} (he : e ∈ F.tree)
      (next : ParentPath F (G.tail e) last es vs) :
      ParentPath F (G.head e) last (e :: es) (G.head e :: vs)

namespace ParentPath

variable {F : RootForest G} {a b : V} {es : List E} {vs : List V}

theorem length_add_depth (p : ParentPath F a b es vs) :
    es.length + F.depth b = F.depth a := by
  induction p with
  | nil => simp
  | cons he _ ih =>
    simp only [List.length_cons]
    have := F.tree_depth _ he
    omega

theorem vertex_depth_le (p : ParentPath F a b es vs) (v : V) (hv : v ∈ vs) :
    F.depth v ≤ F.depth a := by
  induction p with
  | nil => exact le_of_eq (congrArg F.depth (List.mem_singleton.mp hv))
  | cons he _ ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · rfl
    · have hd := F.tree_depth _ he
      exact (ih hv).trans (by omega)

theorem vertex_cell (p : ParentPath F a b es vs) (v : V) (hv : v ∈ vs) :
    F.cell v = F.cell a := by
  induction p with
  | nil => simpa using congrArg F.cell (List.mem_singleton.mp hv)
  | cons he _ ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · rfl
    · exact (ih hv).trans (F.tree_cell _ he)

theorem edge_head_mem (p : ParentPath F a b es vs) (e : E) (he : e ∈ es) :
    G.head e ∈ vs := by
  induction p with
  | nil => simp at he
  | cons _ _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih he)

theorem edge_stays_in_cell (p : ParentPath F a b es vs) (e : E) (he : e ∈ es) :
    F.cell (G.tail e) = F.cell (G.head e) := by
  induction p with
  | nil => simp at he
  | cons h _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact F.tree_cell _ h
    · exact ih he

theorem vertices_nodup (p : ParentPath F a b es vs) : vs.Nodup := by
  induction p with
  | nil => simp
  | cons he next ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro hm
    have hb := next.vertex_depth_le _ hm
    have ha := F.tree_depth _ he
    omega

theorem edges_nodup (p : ParentPath F a b es vs) : es.Nodup := by
  induction p with
  | nil => simp
  | cons he next ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro hm
    have hb := next.vertex_depth_le _ (next.edge_head_mem _ hm)
    have ha := F.tree_depth _ he
    omega

end ParentPath

theorem exists_parentPath (F : RootForest G) (v : V) (hv : v ∈ F.reachable) :
    ∃ es vs, ParentPath F v (F.root (F.cell v)) es vs := by
  generalize hd : F.depth v = d
  induction d using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hzero : d = 0
    · have he := F.depth_zero v hv (hd.trans hzero)
      exact ⟨[], [v], he ▸ ParentPath.nil v⟩
    · obtain ⟨e, he, rfl⟩ := F.exists_parent hv (by omega)
      obtain ⟨es, vs, hpath⟩ := ih (F.depth (G.tail e)) (by have := F.tree_depth e he; omega)
        (G.tail e) (F.tree_tail e he) rfl
      rw [F.tree_cell e he] at hpath
      exact ⟨_, _, ParentPath.cons he hpath⟩

structure Branch (F : RootForest G) (v : V) where
  edges : List E
  vertices : List V
  path : ParentPath F v (F.root (F.cell v)) edges vertices

noncomputable def branch (F : RootForest G) (v : V) (hv : v ∈ F.reachable) : Branch F v :=
  ⟨(F.exists_parentPath v hv).choose, (F.exists_parentPath v hv).choose_spec.choose,
    (F.exists_parentPath v hv).choose_spec.choose_spec⟩

theorem Branch.length_edges {F : RootForest G} {v : V} (p : Branch F v) :
    p.edges.length = F.depth v := by
  simpa only [F.root_depth, add_zero] using p.path.length_add_depth


private theorem mean_add_local (f g : Fin 3 → ℝ) :
    uniformMean (fun p => f p + g p) = uniformMean f + uniformMean g := by
  simp [uniformMean, Finset.sum_add_distrib, add_div]

private theorem mean_mul_local (c : ℝ) (f : Fin 3 → ℝ) :
    uniformMean (fun p => c * f p) = c * uniformMean f := by
  simp [uniformMean, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_sum_local (s : Finset K) (f : K → Fin 3 → ℝ) :
    uniformMean (fun p => ∑ e ∈ s, f e p) = ∑ e ∈ s, uniformMean (f e) := by
  unfold uniformMean
  rw [Finset.sum_comm, Finset.sum_div]

theorem cut_disjoint_treeInside [DecidableEq E] (F : RootForest G) (r : ℕ) :
    Disjoint (F.cut r) (F.treeInside r) := by
  apply Finset.disjoint_left.mpr
  intro e he ht
  have htail := F.treeInside_tail ht
  have hhead := (Finset.mem_filter.mp ht).2
  have hh : (G.tail e ∈ F.live r ∧ G.head e ∉ F.live r) ∨
      (G.head e ∈ F.live r ∧ G.tail e ∉ F.live r) := (Finset.mem_filter.mp he).2
  exact hh.elim (fun h => h.2 hhead) (fun h => h.2 htail)

theorem cross_disjoint_treeInside [DecidableEq E] (F : RootForest G) (r : ℕ) :
    Disjoint (F.cross r) (F.treeInside r) := by
  apply Finset.disjoint_left.mpr
  intro e he ht
  exact (Finset.mem_filter.mp he).2.2.2 (F.tree_cell e (Finset.mem_filter.mp ht).1)

/-- Full expected exterior estimate, including terminal penalties, all
non-tree edges, and the last-depth truncation. Each cross edge contributes
exactly its budget indexed by the circuit length it closes. -/
theorem exterior_mean_le_of_cutoff [Fintype V] [DecidableEq E] (F : RootForest G) (r : ℕ)
    (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0) (cutLoss : ℝ)
    (hcutLoss : ∀ p : Fin 3,
      (1 / 3 : ℝ) * (∑ e ∈ F.cut r, G.endSq (F.perturb r (switchShift f p)) e) ≤
        cutLoss * centeredStar (switchShift f p)) :
    let η := fun p => F.perturb r (switchShift f p)
    uniformMean (fun p => (∑ e, G.wireSq (η p) e) + 2 * (∑ v ∈ F.terminal, η p v ^ 2)) ≤
      2 * uniformMean (fun p => centeredStar (switchShift f p)) +
        (cutLoss / 8 +
          4 * ∑ e ∈ F.cross r, (1 / 3 : ℝ) ^ (F.depth (G.tail e) + F.depth (G.head e) + 3)) *
          centeredStar f := by
  let N := Finset.univ \ F.treeInside r
  let η := fun p => F.perturb r (switchShift f p)
  let B := fun p => centeredStar (switchShift f p)
  have hcut : N.filter (fun e => e ∈ F.cut r) = F.cut r := by
    ext e
    simp only [N, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨(Finset.disjoint_left.mp (F.cut_disjoint_treeInside r)) h, h⟩⟩
  have hcross : N.filter (fun e => e ∈ F.cross r) = F.cross r := by
    ext e
    simp only [N, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨(Finset.disjoint_left.mp (F.cross_disjoint_treeInside r)) h, h⟩⟩
  have hpoint (p : Fin 3) :
      (∑ e, G.wireSq (η p) e) + 2 * (∑ v ∈ F.terminal, η p v ^ 2) ≤
        (2 + cutLoss) * B p +
          ∑ e ∈ N, F.exteriorExcess r (switchShift f p) e := by
    have hE := F.truncated_slot_budget r (switchShift f p)
    have hT := hcutLoss p
    have hpartition := Finset.sum_sdiff (f := fun e => G.wireSq (η p) e)
      (Finset.subset_univ (F.treeInside r))
    change _ ≤ (2 + cutLoss) * B p + _
    have hsum :
        (∑ e ∈ N, F.exteriorExcess r (switchShift f p) e) =
          (∑ e ∈ N, G.wireSq (η p) e) - (2 / 3) * (∑ e ∈ N, G.endSq (η p) e) -
            (1 / 3) * (∑ e ∈ F.cut r, G.endSq (η p) e) := by
      simp only [exteriorExcess, Finset.sum_sub_distrib, ← Finset.mul_sum, η]
      rw [← Finset.sum_filter, hcut, ← Finset.mul_sum]
    rw [hsum]
    change _ + _ + _ ≤ 2 * B p at hE
    change _ ≤ cutLoss * B p at hT
    linarith only [hE, hT, hpartition]
  have hmean := mean_mono_local hpoint
  rw [mean_add_local, mean_mul_local, mean_sum_local] at hmean
  have hab :
      (∑ e ∈ N, uniformMean (fun p => F.exteriorExcess r (switchShift f p) e)) ≤
        4 * centeredStar f * ∑ e ∈ F.cross r,
          (1 / 3 : ℝ) ^ (F.depth (G.tail e) + F.depth (G.head e) + 3) := by
    calc
      _ ≤ ∑ e ∈ N, if e ∈ F.cross r then
        4 * centeredStar f * (1 / 3 : ℝ) ^ (F.depth (G.tail e) + F.depth (G.head e) + 3)
        else 0 := Finset.sum_le_sum fun e _ => F.exteriorExcess_mean_le r f hf e
      _ = _ := by rw [← Finset.sum_filter, hcross, ← Finset.mul_sum]
  have hb : uniformMean B = centeredStar f / 8 := switchShift_mean_total_sq f hf
  dsimp only
  change uniformMean (fun p => (∑ e, G.wireSq (η p) e) + 2 * (∑ v ∈ F.terminal, η p v ^ 2)) ≤
    2 * uniformMean B + _
  rw [mean_add_local, mean_sum_local, mean_mul_local]
  calc
    _ ≤ _ := hmean
    _ ≤ (2 + cutLoss) * uniformMean B + 4 * centeredStar f *
        ∑ e ∈ F.cross r, (1 / 3 : ℝ) ^ (F.depth (G.tail e) + F.depth (G.head e) + 3) := by
      rw [mean_add_local, mean_mul_local, mean_sum_local]
      exact add_le_add_right hab _
    _ = _ := by rw [hb]; ring

theorem exterior_mean_le [Fintype V] [DecidableEq E] (F : RootForest G) (r : ℕ)
    (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0) :
    let η := fun p => F.perturb r (switchShift f p)
    uniformMean (fun p => (∑ e, G.wireSq (η p) e) + 2 * (∑ v ∈ F.terminal, η p v ^ 2)) ≤
      2 * uniformMean (fun p => centeredStar (switchShift f p)) +
        ((1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r +
          4 * ∑ e ∈ F.cross r, (1 / 3 : ℝ) ^ (F.depth (G.tail e) + F.depth (G.head e) + 3)) *
          centeredStar f := by
  have hc : (1 / 3 : ℝ) ^ r / 8 = (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r := by ring
  simpa only [hc] using F.exterior_mean_le_of_cutoff r f hf ((1 / 3 : ℝ) ^ r)
    (fun p => F.cutoff_excess_le r (switchShift f p))


theorem cross_data (F : RootForest G) {r : ℕ} (e : F.cross r) :
    G.tail e.val ∈ F.live r ∧ G.head e.val ∈ F.live r ∧ F.cell (G.tail e.val) ≠ F.cell (G.head e.val) :=
  (Finset.mem_filter.mp e.property).2

noncomputable def crossTail (F : RootForest G) {r : ℕ} (e : F.cross r) : Branch F (G.tail e.val) :=
  F.branch _ (Finset.mem_filter.mp (F.cross_data e).1).1

noncomputable def crossHead (F : RootForest G) {r : ℕ} (e : F.cross r) : Branch F (G.head e.val) :=
  F.branch _ (Finset.mem_filter.mp (F.cross_data e).2.1).1

/-- The closed circuit visits the switched vertex, the reverse of the
tail branch, and then the head branch. It closes through the head spoke. -/
noncomputable def crossCircuitVertices (F : RootForest G) {r : ℕ} (e : F.cross r) : List (Option V) :=
  none :: (((F.crossTail e).vertices.reverse ++ (F.crossHead e).vertices).map some)

theorem crossCircuitVertices_nodup (F : RootForest G) {r : ℕ} (e : F.cross r) :
    (F.crossCircuitVertices e).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨by simp, List.Nodup.map (Option.some_injective _) ?_⟩
  refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (F.crossTail e).path.vertices_nodup,
    (F.crossHead e).path.vertices_nodup, ?_⟩
  intro x hx y hy he
  subst y
  exact (F.cross_data e).2.2 (((F.crossTail e).path.vertex_cell x
    (List.mem_reverse.mp hx)).symm.trans ((F.crossHead e).path.vertex_cell x hy))

/-- Preserve the named ordinary edges and the two named spokes of the
simple circuit. The support forgets which orientation was used. -/
noncomputable def crossCircuitSupport [DecidableEq E] (F : RootForest G) {r : ℕ}
    (e : F.cross r) : Finset (E ⊕ Fin 4) :=
  (insert e.val ((F.crossTail e).edges.toFinset ∪ (F.crossHead e).edges.toFinset)).map
    Function.Embedding.inl ∪
  ({F.cell (G.tail e.val), F.cell (G.head e.val)} : Finset (Fin 4)).map Function.Embedding.inr

private theorem cross_branches_disjoint [DecidableEq E] (F : RootForest G) {r : ℕ}
    (e : F.cross r) : Disjoint (F.crossTail e).edges.toFinset (F.crossHead e).edges.toFinset := by
  refine Finset.disjoint_left.mpr ?_
  intro j hj hj'
  have h₁ := (F.crossTail e).path.vertex_cell (G.head j)
    ((F.crossTail e).path.edge_head_mem j (List.mem_toFinset.mp hj))
  have h₂ := (F.crossHead e).path.vertex_cell (G.head j)
    ((F.crossHead e).path.edge_head_mem j (List.mem_toFinset.mp hj'))
  exact (F.cross_data e).2.2 (h₁.symm.trans h₂)

private theorem cross_edge_not_in_branches [DecidableEq E] (F : RootForest G) {r : ℕ}
    (e : F.cross r) : e.val ∉ (F.crossTail e).edges.toFinset ∪ (F.crossHead e).edges.toFinset := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact (F.cross_data e).2.2 ((F.crossTail e).path.edge_stays_in_cell _ (List.mem_toFinset.mp h))
  · exact (F.cross_data e).2.2 ((F.crossHead e).path.edge_stays_in_cell _ (List.mem_toFinset.mp h))

theorem crossCircuitSupport_card [DecidableEq E] (F : RootForest G) {r : ℕ} (e : F.cross r) :
    (F.crossCircuitSupport e).card = F.depth (G.tail e.val) + F.depth (G.head e.val) + 3 := by
  unfold crossCircuitSupport
  have hd : Disjoint
      ((insert e.val ((F.crossTail e).edges.toFinset ∪ (F.crossHead e).edges.toFinset)).map
        Function.Embedding.inl : Finset (E ⊕ Fin 4))
      (({F.cell (G.tail e.val), F.cell (G.head e.val)} : Finset (Fin 4)).map
        Function.Embedding.inr) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hj'
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨l, _, h⟩ := Finset.mem_map.mp hj'
    change Sum.inr l = Sum.inl k at h
    cases h
  rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map,
    Finset.card_insert_of_notMem (F.cross_edge_not_in_branches e),
    Finset.card_union_of_disjoint (F.cross_branches_disjoint e),
    List.toFinset_card_of_nodup (F.crossTail e).path.edges_nodup,
    List.toFinset_card_of_nodup (F.crossHead e).path.edges_nodup,
    (F.crossTail e).length_edges, (F.crossHead e).length_edges]
  have hne : F.cell (G.tail e.val) ∉ ({F.cell (G.head e.val)} : Finset (Fin 4)) :=
    fun h => (F.cross_data e).2.2 (Finset.mem_singleton.mp h)
  rw [Finset.card_insert_of_notMem hne, Finset.card_singleton]

/-- In the circuit support the original cross edge is the unique
ordinary wire that has endpoints in different cells. -/
theorem crossCircuitSupport_cross_mem [DecidableEq E] (F : RootForest G) {r : ℕ}
    (e : F.cross r) {j : E} (hj : j ∈ F.cross r) :
    Sum.inl j ∈ F.crossCircuitSupport e ↔ j = e.val := by
  unfold crossCircuitSupport
  constructor
  · intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨k, hk, h⟩ := Finset.mem_map.mp hm
      change Sum.inl k = Sum.inl j at h
      have he : k = j := Sum.inl.inj h
      subst k
      rcases Finset.mem_insert.mp hk with rfl | h
      · rfl
      · have hdiff : F.cell (G.tail j) ≠ F.cell (G.head j) := (F.cross_data ⟨j, hj⟩).2.2
        rcases Finset.mem_union.mp h with h | h
        · exact (hdiff ((F.crossTail e).path.edge_stays_in_cell j (List.mem_toFinset.mp h))).elim
        · exact (hdiff ((F.crossHead e).path.edge_stays_in_cell j (List.mem_toFinset.mp h))).elim
    · obtain ⟨k, _, h⟩ := Finset.mem_map.mp hm
      change Sum.inr k = Sum.inl j at h
      cases h
  · rintro rfl
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, Finset.mem_insert_self _ _, rfl⟩)

theorem crossCircuitSupport_injective [DecidableEq E] (F : RootForest G) (r : ℕ) :
    Function.Injective (F.crossCircuitSupport (r := r)) := by
  intro a b h
  apply Subtype.ext
  have hm := (F.crossCircuitSupport_cross_mem a a.property).2 rfl
  rw [h] at hm
  exact (F.crossCircuitSupport_cross_mem b a.property).1 hm

/-- The set of simple short circuit supports constructed from cross
edges. This is a subfamily of the circuits through the switch. -/
noncomputable def crossCircuitFamily [DecidableEq E] (F : RootForest G) (r : ℕ) :
    Finset (Finset (E ⊕ Fin 4)) := Finset.univ.image (F.crossCircuitSupport (r := r))

theorem crossCircuitFamily_card_le [DecidableEq E] (F : RootForest G) (r : ℕ)
    {s : Finset (E ⊕ Fin 4)} (hs : s ∈ F.crossCircuitFamily r) :
    s.card ≤ 2 * r + 3 := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
  rw [F.crossCircuitSupport_card e]
  have h := F.cross_data e
  have h₁ := (Finset.mem_filter.mp h.1).2
  have h₂ := (Finset.mem_filter.mp h.2.1).2
  omega

/-- Rewrite the sum of cross-edge weights as a sum over distinct simple
circuit supports, with the exponent their actual number of wires. -/
theorem cross_charge_eq_circuit_sum [DecidableEq E] (F : RootForest G) (r : ℕ) :
    (∑ e ∈ F.cross r, (1 / 3 : ℝ) ^ (F.depth (G.tail e) + F.depth (G.head e) + 3)) =
      ∑ s ∈ F.crossCircuitFamily r, (1 / 3 : ℝ) ^ s.card := by
  rw [crossCircuitFamily, Finset.sum_image (F.crossCircuitSupport_injective r).injOn]
  simp_rw [F.crossCircuitSupport_card]
  exact (Finset.sum_attach _ _).symm


theorem switch_perturb_mean_zero (F : RootForest G) (r : ℕ) (f : Fin 4 → ℝ)
    (hf : ∑ i, f i = 0) (v : V) :
    uniformMean (fun p => F.perturb r (switchShift f p) v) = 0 := by
  by_cases h : v ∈ F.live r
  · simp only [perturb, ite_eq_left h]
    rw [mean_mul_local, switchShift_mean_zero f hf, mul_zero]
  · simp [perturb, h, uniformMean]

private theorem affine_wire_mean [DecidableEq E] (F : RootForest G) (r : ℕ)
    (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0) (u : V → ℝ) (e : E) :
    let η := fun p => F.perturb r (switchShift f p)
    uniformMean (fun p => G.wireSq (fun v => u v + η p v) e - G.wireSq u e) =
      uniformMean (fun p => G.wireSq (η p) e) := by
  let η := fun p => F.perturb r (switchShift f p)
  let δ := fun p => η p (G.tail e) - η p (G.head e)
  have hδ : uniformMean δ = 0 := by
    unfold δ uniformMean
    rw [Finset.sum_sub_distrib, sub_div]
    change uniformMean (fun p => η p (G.tail e)) - uniformMean (fun p => η p (G.head e)) = 0
    rw [F.switch_perturb_mean_zero r f hf, F.switch_perturb_mean_zero r f hf, sub_zero]
  have he (p : Fin 3) : G.wireSq (fun v => u v + η p v) e - G.wireSq u e =
      ((u (G.tail e) - u (G.head e)) + δ p) ^ 2 - (u (G.tail e) - u (G.head e)) ^ 2 := by
    unfold wireSq δ
    ring
  change uniformMean (fun p => G.wireSq (fun v => u v + η p v) e - G.wireSq u e) = _
  simp_rw [he]
  exact mean_square_shift _ δ hδ

/-- Centered switch drift on the actual exterior wires of the
truncated forest, with the circuit charge written on unordered supports.
The ordinary switch removes the four spokes of the old vertex and
inserts the selected pairs. -/
theorem centered_switch_forest_drift_of_cutoff [Fintype V] [DecidableEq E] (F : RootForest G)
    (r : ℕ) (u : V → ℝ) (x cutLoss : ℝ)
    (hcutLoss : ∀ p : Fin 3,
      (1 / 3 : ℝ) * (∑ e ∈ F.cut r, G.endSq (F.perturb r (switchShift (centered (fun i =>
        u (F.root i))) p)) e) ≤ cutLoss * centeredStar (switchShift (centered (fun i => u (F.root i))) p)) :
    let ports := fun i => u (F.root i)
    let f := centered ports
    let η := fun p => F.perturb r (switchShift f p)
    let v := fun p w => u w + η p w
    let c := ∑ s ∈ F.crossCircuitFamily r, (1 / 3 : ℝ) ^ s.card
    uniformMean (fun p => pairedEnergy (fun i => v p (F.root i)) p +
      (∑ e, (G.wireSq (v p) e - G.wireSq u e)) + 2 * (∑ w ∈ F.terminal, η p w ^ 2) -
      (∑ i, (ports i - x) ^ 2)) ≤
      (4 * c + cutLoss / 8) * centeredStar f - 4 * (meanFour ports - x) ^ 2 := by
  let ports := fun i => u (F.root i)
  let f := centered ports
  let η := fun p => F.perturb r (switchShift f p)
  let v := fun p w => u w + η p w
  let c := ∑ s ∈ F.crossCircuitFamily r, (1 / 3 : ℝ) ^ s.card
  let ext := fun p => (∑ e, (G.wireSq (v p) e - G.wireSq u e)) +
    2 * (∑ w ∈ F.terminal, η p w ^ 2)
  have hf : ∑ i, f i = 0 := centered_sum ports
  have hext : uniformMean ext = uniformMean
      (fun p => (∑ e, G.wireSq (η p) e) + 2 * (∑ w ∈ F.terminal, η p w ^ 2)) := by
    dsimp only [ext]
    rw [mean_add_local, mean_add_local, mean_sum_local, mean_sum_local]
    have he (e : E) : uniformMean (fun p => G.wireSq (v p) e - G.wireSq u e) =
        uniformMean (fun p => G.wireSq (η p) e) := F.affine_wire_mean r f hf u e
    simp_rw [he]
  have hbudget := F.exterior_mean_le_of_cutoff r f hf cutLoss hcutLoss
  rw [F.cross_charge_eq_circuit_sum] at hbudget
  have h := centered_switch_drift_of_budget ports x ext (4 * c + cutLoss / 8)
    (by rw [hext]; convert hbudget using 1; ring)
  have hpair (p : Fin 3) : pairedEnergy (fun i => v p (F.root i)) p =
      pairedEnergy (fun i => f i + switchShift f p i) p := by
    unfold pairedEnergy
    have hroot (i : Fin 4) : η p (F.root i) = switchShift f p i := by
      simp [η, perturb, F.root_mem_live, F.root_depth, F.root_cell]
    simp only [v, hroot]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold f centered ports
    ring
  simp only [ext] at h
  dsimp only
  change uniformMean (fun p => pairedEnergy (fun i => v p (F.root i)) p +
    (∑ e, (G.wireSq (v p) e - G.wireSq u e)) + 2 * (∑ w ∈ F.terminal, η p w ^ 2) -
    (∑ i, (ports i - x) ^ 2)) ≤ _
  simpa only [add_assoc, hpair] using h


theorem centered_switch_forest_drift [Fintype V] [DecidableEq E] (F : RootForest G)
    (r : ℕ) (u : V → ℝ) (x : ℝ) :
    let ports := fun i => u (F.root i)
    let f := centered ports
    let η := fun p => F.perturb r (switchShift f p)
    let v := fun p w => u w + η p w
    let c := ∑ s ∈ F.crossCircuitFamily r, (1 / 3 : ℝ) ^ s.card
    uniformMean (fun p => pairedEnergy (fun i => v p (F.root i)) p +
      (∑ e, (G.wireSq (v p) e - G.wireSq u e)) + 2 * (∑ w ∈ F.terminal, η p w ^ 2) -
      (∑ i, (ports i - x) ^ 2)) ≤
      (4 * c + (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r) * centeredStar f - 4 * (meanFour ports - x) ^ 2 := by
  have h := F.centered_switch_forest_drift_of_cutoff r u x ((1 / 3 : ℝ) ^ r)
    (fun p => F.cutoff_excess_le r (switchShift (centered (fun i => u (F.root i))) p))
  have hc : (1 / 3 : ℝ) ^ r / 8 = (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r := by ring
  simpa only [hc] using h

/-- A finite radius containing every vertex reachable from a root. -/
def fullRadius (F : RootForest G) : ℕ := F.reachable.sup F.depth

theorem depth_le_fullRadius (F : RootForest G) {v : V} (hv : v ∈ F.reachable) :
    F.depth v ≤ F.fullRadius := Finset.le_sup hv

/-- A radius containing every reachable vertex has no cutoff charge. -/
theorem centered_switch_forest_drift_full [Fintype V] [DecidableEq E] (F : RootForest G)
    (r : ℕ) (hr : ∀ v ∈ F.reachable, F.depth v ≤ r) (u : V → ℝ) (x : ℝ) :
    let ports := fun i => u (F.root i)
    let f := centered ports
    let η := fun p => F.perturb r (switchShift f p)
    let v := fun p w => u w + η p w
    let c := ∑ s ∈ F.crossCircuitFamily r, (1 / 3 : ℝ) ^ s.card
    uniformMean (fun p => pairedEnergy (fun i => v p (F.root i)) p +
      (∑ e, (G.wireSq (v p) e - G.wireSq u e)) + 2 * (∑ w ∈ F.terminal, η p w ^ 2) -
      (∑ i, (ports i - x) ^ 2)) ≤
      4 * c * centeredStar f - 4 * (meanFour ports - x) ^ 2 := by
  have hlive : F.live r = F.reachable :=
    Finset.filter_true_of_mem (fun v hv => hr v hv)
  have hcut : F.cut r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have h := (Finset.mem_filter.mp he).2
    rw [hlive, F.edge_reach e] at h
    tauto
  simpa only [zero_div, add_zero] using F.centered_switch_forest_drift_of_cutoff r u x 0
    (fun p => by rw [hcut, Finset.sum_empty, mul_zero, zero_mul])



/-- The global square-variation bound, using the proved populations
of the four cells. This also supplies the weak-grid connection budget. -/
theorem centered_switch_forest_bracket [Fintype V] (F : RootForest G) (r : ℕ)
    (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0) :
    uniformMean (fun p => ∑ v, F.perturb r (switchShift f p) v ^ 2) ≤
      (3 / 16) * centeredStar f := by
  have hsum (z : Fin 4 → ℝ) :
      (∑ v, F.perturb r z v ^ 2) =
       ∑ i, ∑ k ∈ Finset.range (r + 1), ((F.layer i k).card : ℝ) * (((1 / 3 : ℝ) ^ k * z i) ^ 2) := by
    have hs : (∑ v ∈ F.live r, F.perturb r z v ^ 2) = ∑ v, F.perturb r z v ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by simp [perturb, hv])
    rw [← hs, ← Finset.sum_fiberwise_of_maps_to (g := F.cell)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _)
      (fun v => F.perturb r z v ^ 2)]
    apply Finset.sum_congr rfl
    intro i _
    let S := (F.live r).filter (fun v => F.cell v = i)
    have hmap (v : V) (hv : v ∈ S) : F.depth v ∈ Finset.range (r + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
    change (∑ v ∈ S, _) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := F.depth) hmap (fun v => F.perturb r z v ^ 2)]
    apply Finset.sum_congr rfl
    intro k hk
    have hset : S.filter (fun v => F.depth v = k) = F.layer i k := by
      ext v
      have hd := Finset.mem_range.mp hk
      simp only [S, live, layer, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hr, _⟩, hc⟩, he⟩
        exact ⟨hr, hc, he⟩
      · rintro ⟨hr, hc, he⟩
        exact ⟨⟨⟨hr, he.symm ▸ Nat.le_of_lt_succ hd⟩, hc⟩, he⟩
    rw [hset, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hr, hc, hd⟩ := Finset.mem_filter.mp hv
    have hl : v ∈ F.live r := Finset.mem_filter.mpr
      ⟨hr, hd.symm ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩
    simp [perturb, hl, hd, hc]
  simp_rw [hsum]
  exact centered_switch_bracket f hf (r + 1) (fun i k => (F.layer i k).card)
    (fun i k _ => F.layer_card_le i k)


theorem ParentPath.head_eq {F : RootForest G} {a b : V} {es : List E} {vs : List V}
    (p : ParentPath F a b es vs) : vs.head? = some a := by
  cases p <;> rfl

theorem ParentPath.last_eq {F : RootForest G} {a b : V} {es : List E} {vs : List V}
    (p : ParentPath F a b es vs) : vs.getLast? = some b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [List.getLast?_cons, ih]

theorem ParentPath.chain {F : RootForest G} {a b : V} {es : List E} {vs : List V}
    (p : ParentPath F a b es vs) {R : V → V → Prop}
    (h : ∀ e ∈ es, R (G.head e) (G.tail e)) : vs.IsChain R := by
  induction p with
  | nil => simp
  | cons _ rest ih =>
    apply List.isChain_cons.mpr
    refine ⟨?_, ih (fun e he => h e (List.mem_cons_of_mem _ he))⟩
    intro v hv
    rw [rest.head_eq] at hv
    obtain rfl := Option.mem_some_iff.mp hv
    exact h _ List.mem_cons_self

/-- Both endpoints of each named wire, with the removed switch
represented by `none` and its four spokes named separately. -/
def circuitWireEnds (F : RootForest G) : E ⊕ Fin 4 → Option V × Option V
  | .inl e => (some (G.tail e), some (G.head e))
  | .inr i => (none, some (F.root i))

def Linked (F : RootForest G) (support : Finset (E ⊕ Fin 4)) (x y : Option V) : Prop :=
  ∃ e ∈ support, F.circuitWireEnds e = (x, y) ∨ F.circuitWireEnds e = (y, x)

theorem Linked.symm {F : RootForest G} {S : Finset (E ⊕ Fin 4)} {x y : Option V} :
    F.Linked S x y → F.Linked S y x := by
  rintro ⟨e, he, h⟩
  exact ⟨e, he, h.symm⟩

/-- The cross-edge witness is a closed walk using the named wires in
its support. Together with `crossCircuitVertices_nodup` it is a simple
circuit through the switched vertex. -/
theorem crossCircuit_isClosedChain [DecidableEq E] (F : RootForest G) {r : ℕ} (e : F.cross r) :
    (F.crossCircuitVertices e ++ [none]).IsChain (F.Linked (F.crossCircuitSupport e)) := by
  let S := F.crossCircuitSupport e
  let L := (F.crossTail e).vertices
  let R := (F.crossHead e).vertices
  have hL : L.IsChain (fun a b => F.Linked S (some a) (some b)) := by
    apply (F.crossTail e).path.chain
    intro j hj
    refine ⟨.inl j, Finset.mem_union_left _ ?_, Or.inr rfl⟩
    exact Finset.mem_map.mpr ⟨j, Finset.mem_insert_of_mem (Finset.mem_union_left _
      (List.mem_toFinset.mpr hj)), rfl⟩
  have hR : R.IsChain (fun a b => F.Linked S (some a) (some b)) := by
    apply (F.crossHead e).path.chain
    intro j hj
    refine ⟨.inl j, Finset.mem_union_left _ ?_, Or.inr rfl⟩
    exact Finset.mem_map.mpr ⟨j, Finset.mem_insert_of_mem (Finset.mem_union_right _
      (List.mem_toFinset.mpr hj)), rfl⟩
  have hLrev : L.reverse.IsChain (fun a b => F.Linked S (some a) (some b)) :=
    List.isChain_reverse.mpr (by
      apply hL.imp
      intro a b h
      exact Linked.symm h)
  have hmid : (L.reverse ++ R).IsChain (fun a b => F.Linked S (some a) (some b)) := by
    apply hLrev.append hR
    intro a ha b hb
    have hleft : L.reverse.getLast? = some (G.tail e.val) :=
      List.getLast?_reverse.trans (F.crossTail e).path.head_eq
    have hright : R.head? = some (G.head e.val) := (F.crossHead e).path.head_eq
    rw [hleft] at ha
    rw [hright] at hb
    obtain rfl := Option.mem_some_iff.mp ha
    obtain rfl := Option.mem_some_iff.mp hb
    exact ⟨.inl e.val, Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨_, Finset.mem_insert_self _ _, rfl⟩), Or.inl rfl⟩
  have hmap : ((L.reverse ++ R).map some).IsChain (F.Linked S) := (List.isChain_map _).mpr hmid
  have hfirst : ((L.reverse ++ R).map some).head? =
      some (some (F.root (F.cell (G.tail e.val)))) := by
    rw [List.head?_map, List.head?_append, List.head?_reverse]
    rw [show L.getLast? = _ from (F.crossTail e).path.last_eq]
    rfl
  have hlast : ((L.reverse ++ R).map some).getLast? =
      some (some (F.root (F.cell (G.head e.val)))) := by
    rw [List.getLast?_map, List.getLast?_append]
    rw [show R.getLast? = _ from (F.crossHead e).path.last_eq]
    rfl
  have hprefix : (none :: (L.reverse ++ R).map some).IsChain (F.Linked S) := by
    apply List.isChain_cons.mpr
    refine ⟨?_, hmap⟩
    intro a ha
    rw [hfirst] at ha
    obtain rfl := Option.mem_some_iff.mp ha
    exact ⟨.inr (F.cell (G.tail e.val)), Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨_, by simp, rfl⟩), Or.inl rfl⟩
  change ((none :: (L.reverse ++ R).map some) ++ [none]).IsChain (F.Linked S)
  apply hprefix.append (by simp)
  intro a ha b hb
  rw [List.getLast?_cons, hlast] at ha
  change a ∈ some (some (F.root (F.cell (G.head e.val)))) at ha
  change b ∈ some none at hb
  obtain rfl := Option.mem_some_iff.mp ha
  obtain rfl := Option.mem_some_iff.mp hb
  exact ⟨.inr (F.cell (G.head e.val)), Finset.mem_union_right _
    (Finset.mem_map.mpr ⟨_, by simp, rfl⟩), Or.inr rfl⟩


end RootForest
end Exterior
end Lorentz.Network
