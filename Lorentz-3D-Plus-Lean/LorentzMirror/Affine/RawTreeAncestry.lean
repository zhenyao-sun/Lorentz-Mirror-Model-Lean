import LorentzMirror.Affine.RawExploration
import LorentzMirror.Affine.DanglingSelector
import LorentzMirror.Affine.RawErasedEdges
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- Lift the erased interior graph from volume sites to lattice sites.
The embedding leaves every vertex outside the volume isolated. -/
def latticeTree {A : Finset (Site d)} (G : SimpleGraph (↥A)) : SimpleGraph (Site d) :=
  G.map Subtype.val

/-- The bounds carried by the scheduler. An initial search still has full
depth. A descendant starts from a previously reached marked vertex and
its depth plus the route to its anchor is strictly below the initial
depth. Initial anchors are the two sides of the two midpoints. -/
structure Ancestry (G : SimpleGraph (Site d)) (roots : Set (Site d))
    (budget : ℕ) (s : SearchState d) : Prop where
  discovered : ∀ x ∈ s.discoveries, ∃ r ∈ roots, ∃ w : G.Walk r x, w.length ≤ budget
  pending : ∀ t ∈ s.pending, t.depth = budget ∨
    ∃ r ∈ roots, ∃ w : G.Walk r t.anchor, w.length + t.depth < budget

/-- Certificates at accepted hits supplied by the two midpoint roots
or by a distance-one child scan, respectively. -/
def HitEdges (G : SimpleGraph (Site d)) (roots : Set (Site d)) (budget : ℕ)
    (s : SearchState d) : Prop :=
  ∀ t rest, s.pending = t :: rest → ¬conflicts t s →
    (t.depth = budget → t.site ∈ roots) ∧
    (t.depth < budget → G.Adj t.anchor t.site)

theorem children_of_ancestral_hit (G : SimpleGraph (Site d)) (roots : Set (Site d))
    (budget : ℕ) (task : RayTask d) (h : ∃ r ∈ roots, ∃ w : G.Walk r task.site,
      w.length + task.depth ≤ budget) :
    ∀ t ∈ task.children, ∃ r ∈ roots, ∃ w : G.Walk r t.anchor, w.length + t.depth < budget := by
  obtain ⟨r, hr, w, hw⟩ := h
  intro t ht
  cases hdep : task.depth with
  | zero => simp [RayTask.children, hdep] at ht
  | succ n =>
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp (by simpa only [RayTask.children, hdep] using ht)
    exact ⟨r, hr, w, by simp [hdep] at hw; dsimp; omega⟩

theorem Ancestry.step (G : SimpleGraph (Site d)) (roots : Set (Site d)) (budget cutoff : ℕ)
    (s : SearchState d) (flag : Bool) (h : Ancestry G roots budget s)
    (hedge : flag = true → HitEdges G roots budget s) :
    Ancestry G roots budget (recordFlag cutoff s flag) := by
  cases hp : s.pending with
  | nil => simpa [recordFlag, hp] using h
  | cons t ts =>
    have hrest (q : RayTask d) (hq : q ∈ ts) := h.pending q
      (by rw [hp]; exact List.mem_cons_of_mem _ hq)
    have htask := h.pending t (by rw [hp]; exact List.mem_cons_self)
    cases flag
    · by_cases hf : t.distance + 1 ≥ cutoff
      · exact ⟨by simpa [recordFlag, hp, hf] using h.discovered, by simp [recordFlag, hp, hf]⟩
      · refine ⟨by simpa [recordFlag, hp, hf] using h.discovered, ?_⟩
        intro q hq
        simp only [recordFlag, hp, Bool.false_eq_true, ite_false, ite_eq_right hf] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact htask
        · exact hrest q hq
    · by_cases hf : conflicts t s
      · exact ⟨by simpa [recordFlag, hp, hf] using h.discovered, by simp [recordFlag, hp, hf]⟩
      · have hs : ∃ r ∈ roots, ∃ w : G.Walk r t.site, w.length + t.depth ≤ budget := by
          rcases htask with he | ⟨r, hr, w, hw⟩
          · exact ⟨t.site, (hedge rfl t ts hp hf).1 he, .nil, by simp [he]⟩
          · have adj := (hedge rfl t ts hp hf).2 (by omega)
            exact ⟨r, hr, w.concat adj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [recordFlag, hp, ite_true, ite_eq_right hf, List.mem_append] at hx
          rcases hx with hx | hx
          · exact h.discovered x hx
          · have he : x = t.site := List.mem_singleton.mp hx
            obtain ⟨r, hr, w, hw⟩ := hs
            subst x
            exact ⟨r, hr, w, by omega⟩
        · intro q hq
          simp only [recordFlag, hp, ite_true, ite_eq_right hf, List.mem_append] at hq
          rcases hq with hq | hq
          · exact hrest q hq
          · exact Or.inr (children_of_ancestral_hit G roots budget t hs q hq)

def CertifiedHits (G : SimpleGraph (Site d)) (roots : Set (Site d)) (budget cutoff : ℕ)
    (s : SearchState d) : List Bool → Prop
  | [] => True
  | bit :: flags => (bit = true → HitEdges G roots budget s) ∧
      CertifiedHits G roots budget cutoff (recordFlag cutoff s bit) flags

theorem Ancestry.replay (G : SimpleGraph (Site d)) (roots : Set (Site d)) (budget cutoff : ℕ)
    (s : SearchState d) (flags : List Bool) (h : Ancestry G roots budget s)
    (hh : CertifiedHits G roots budget cutoff s flags) :
    Ancestry G roots budget (Raw.replay cutoff s flags) := by
  induction flags generalizing s with
  | nil => exact h
  | cons b flags ih => exact ih _ (h.step G roots budget cutoff s b hh.1) hh.2

/-- Once actual straight scan certificates are supplied at the marked hits,
the queue's decreasing depth certifies a bounded walk from a midpoint
endpoint to every mark returned by the exploration. -/
theorem discoveries_bounded_walk (G : SimpleGraph (Site d)) (roots : Set (Site d))
    (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (flags : List Bool)
    (hh : CertifiedHits G roots K cutoff (initial lo₁ lo₂ normal K) flags) :
    ∀ x ∈ (replay cutoff (initial lo₁ lo₂ normal K) flags).discoveries,
      ∃ r ∈ roots, ∃ w : G.Walk r x, w.length ≤ K := by
  have hinit : Ancestry G roots K (initial lo₁ lo₂ normal K) := by
    refine ⟨by simp [initial], fun t ht => Or.inl ?_⟩
    simp [initial] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rfl
  exact (Ancestry.replay G roots K cutoff _ flags hinit hh).discovered

theorem certifiedHits_of_prefixes (G : SimpleGraph (Site d)) (roots : Set (Site d))
    (budget cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hh : ∀ j (hj : j < flags.length), flags[j] = true →
      HitEdges G roots budget (replay cutoff s (flags.take j))) :
    CertifiedHits G roots budget cutoff s flags := by
  induction flags generalizing s with
  | nil => trivial
  | cons b rest ih =>
    constructor
    · intro hb
      exact hh 0 (by simp) hb
    · apply ih
      intro j hj hb
      have he : (b :: rest).take (j + 1) = b :: rest.take j := rfl
      have he' : (b :: rest)[j + 1]'(by simp; omega) = rest[j] := rfl
      simpa only [he, replay, List.foldl_cons] using hh (j + 1) (by simp; omega) (he'.trans hb)

open Moments

variable {V : CutVolume d} {ω : Environment d} {erased : Finset (Site d)}

/-- A physical erased route between two registered ports with distinct
sites gives an edge of the ancestry graph on the actual lattice sites. -/
theorem latticeTree_adj_of_route {registered : V.PortAt → Prop} {x y : V.PortAt}
    (hne : x.1 ≠ y.1) (hx : registered x) (hy : registered y)
    (h : ErasedRoute V ω erased x y) :
    (latticeTree (interiorGraph V ω erased registered)).Adj x.1.val y.1.val :=
  ⟨fun he => hne (Subtype.ext he), x.1, y.1, ⟨hne, x.2, y.2, hx, hy, h⟩, rfl, rfl⟩

/-- A lattice walk from two volume vertices lifts back to the original
finite graph with its length unchanged. -/
theorem latticeTree_walk_back {A : Finset (Site d)} {G : SimpleGraph (↥A)}
    {x y : ↥A} (w : (latticeTree G).Walk x.val y.val) :
    ∃ q : G.Walk x y, q.length = w.length := by
  classical
  let f (z : Site d) : ↥A := if hz : z ∈ A then ⟨z, hz⟩ else x
  have hf (z : ↥A) : f z.val = z := by simp [f, z.property]
  let lift : latticeTree G →g G := ⟨f, by
    intro a b h
    obtain ⟨_, a', b', hab, rfl, rfl⟩ := h
    simpa only [hf] using hab⟩
  refine ⟨(w.map lift).copy (hf x) (hf y), ?_⟩
  simp

/-- Two discoveries certified from the same midpoint mark yield an
actual finite-tree walk with at most twice the exploration depth. An
exterior return between their dangling ports thus forces at most 2K+1
pairs, independently of the total number of discovered marks. -/
theorem bounded_circuit_from_common_root {registered : V.PortAt → Prop}
    {allowed : V.PortAt → V.PortAt → Prop} {x y : V.PortAt}
    (h : selectedDangling V ω erased registered allowed = some (x, y))
    (r : VolumeSite V) (K : ℕ)
    (wx : (latticeTree (interiorGraph V ω erased registered)).Walk r.val x.1.val)
    (wy : (latticeTree (interiorGraph V ω erased registered)).Walk r.val y.1.val)
    (hx : wx.length ≤ K) (hy : wy.length ≤ K) :
    ∃ n ≤ 2 * K + 1, ∃ C : ExteriorCircuit V ω erased n, ∃ i : Fin n,
      (C.sites i, C.leave i) = y := by
  obtain ⟨w, hw⟩ := latticeTree_walk_back (wx.reverse.append wy)
  have hlen : w.length ≤ 2 * K := by
    rw [hw, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  obtain ⟨n, hn, C, i, hi⟩ := selectedDangling_circuit h w
  exact ⟨n, hn.trans (Nat.succ_le_succ hlen), C, i, hi⟩

/-- Joining opposite midpoint halves adds just the certified central edge
to the two discovery walks. The closing circuit therefore has at most
2K+2 distinct marked vertices. -/
theorem bounded_circuit_across_midpoint {registered : V.PortAt → Prop}
    {allowed : V.PortAt → V.PortAt → Prop} {x y a b : V.PortAt}
    (h : selectedDangling V ω erased registered allowed = some (x, y))
    (hab : a.1 ≠ b.1) (ha : registered a) (hb : registered b)
    (central : ErasedRoute V ω erased a b) (K : ℕ)
    (wx : (latticeTree (interiorGraph V ω erased registered)).Walk a.1.val x.1.val)
    (wy : (latticeTree (interiorGraph V ω erased registered)).Walk b.1.val y.1.val)
    (hx : wx.length ≤ K) (hy : wy.length ≤ K) :
    ∃ n ≤ 2 * K + 2, ∃ C : ExteriorCircuit V ω erased n, ∃ i : Fin n,
      (C.sites i, C.leave i) = y := by
  have hmid := latticeTree_adj_of_route hab ha hb central
  obtain ⟨w, hw⟩ := latticeTree_walk_back ((wx.reverse.concat hmid).append wy)
  have hlen : w.length ≤ 2 * K + 1 := by
    rw [hw, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_reverse]
    omega
  obtain ⟨n, hn, C, i, hi⟩ := selectedDangling_circuit h w
  exact ⟨n, hn.trans (Nat.succ_le_succ hlen), C, i, hi⟩

/-- Every recorded discovery in a physical transcript is an actual mark.
Discarded hits and dummy post-stop reads cannot enter the discovery set. -/
theorem physical_report_discoveries_marked (cutoff : ℕ) (s : SearchState d)
    (field : Site d → Bool) (flags : List Bool)
    (hs : ∀ x ∈ s.discoveries, field x = true)
    (h : PhysicalReport (query cutoff s) field flags) :
    ∀ x ∈ (replay cutoff s flags).discoveries, field x = true := by
  induction flags using List.reverseRecOn with
  | nil => exact hs
  | append_singleton flags b ih =>
    have hp : PhysicalReport (query cutoff s) field flags := by
      intro j hj
      have hlen : j < (flags ++ [b]).length := by simp; omega
      have he := h j hlen
      rwa [List.take_append_of_le_length hj.le, List.getElem_append_left hj] at he
    have hb : field (query cutoff s flags) = b := by
      have hlen : flags.length < (flags ++ [b]).length := by simp
      have he := h flags.length hlen
      simpa [List.take_append_of_le_length le_rfl, List.getElem_append_right le_rfl] using he
    have ih' := ih hp
    rw [replay_append, replay_singleton]
    cases hq : (replay cutoff s flags).pending with
    | nil => simpa [recordFlag, hq] using ih'
    | cons t ts =>
      cases b
      · by_cases hf : t.distance + 1 ≥ cutoff <;> simpa [recordFlag, hq, hf] using ih'
      · by_cases hf : conflicts t (replay cutoff s flags)
        · simpa [recordFlag, hq, hf] using ih'
        · intro x hx
          simp only [recordFlag, hq, ite_true, ite_eq_right hf, List.mem_append] at hx
          rcases hx with hx | hx
          · exact ih' x hx
          · have hsite : x = t.site := List.mem_singleton.mp hx
            simpa [hsite, query, hq] using hb

end LorentzMirror.Affine.Raw
