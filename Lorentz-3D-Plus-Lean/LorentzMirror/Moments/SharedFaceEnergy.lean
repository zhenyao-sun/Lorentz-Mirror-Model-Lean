import LorentzMirror.Moments.PhysicalAxialInterval
import LorentzMirror.Moments.IntervalCongestion
import LorentzMirror.Moments.MarkedEnumeration
import LorentzMirror.Escape.Retention.SharedFace

namespace LorentzMirror.Moments.CutVolume

open scoped Classical BigOperators

variable {d B : ℕ} (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
variable (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)

local notation "core" => V.retainedCore ω mark corners hcell

/-- Site on the line through the corresponding shared port. Its axial
coordinate can range over both cells of the face. -/
def CellLine.faceRowSite (L : CellLine d B) (c : Site d) (k : ℕ) : Site d :=
  fun i => c i + if i = L.axis then (k : ℤ) else (L.base i : ℤ)

theorem CellLine.faceRowSite_left (L : CellLine d B) (c : Site d) (k : Fin B) :
    L.faceRowSite c k = L.site c k := by
  funext i
  by_cases hi : i = L.axis <;> simp [faceRowSite, CellLine.site, hi]

/-- Positive neighboring cell across the normal axis. -/
def faceNeighbor (c : Site d) (i : Fin d) (B : ℕ) : Site d :=
  fun k => c k + if k = i then (B : ℤ) else 0

theorem CellLine.faceRowSite_right (L : CellLine d B) (c : Site d) (k : Fin B) :
    L.faceRowSite c (B + k.val) = L.site (faceNeighbor c L.axis B) k := by
  funext i
  by_cases hi : i = L.axis <;> simp [faceRowSite, faceNeighbor, CellLine.site, hi, add_assoc]

theorem CellLine.faceRowSite_succ (L : CellLine d B) (c : Site d) (k : ℕ) :
    L.faceRowSite c (k + 1) = L.faceRowSite c k + Port.displacement (L.axis, true) := by
  funext i
  by_cases hi : i = L.axis <;> simp [faceRowSite, Port.displacement, hi, add_assoc]

private theorem not_core_of_blank (x : Site d) (hb : mark x = false) : x ∉ core := by
  intro h
  have hm := (Finset.mem_filter.mp h).2.1
  rw [hb] at hm
  contradiction

include hcell in
/-- The actual blank interval joining the nearest marked ends of
the two rows facing each other. Its indexing crosses the cell
face in a single physical bond. -/
theorem sharedFace_axial_points (c : Site d) (L : CellLine d B)
    (hc : c ∈ corners) (hc' : faceNeighbor c L.axis B ∈ corners)
    (l r : Fin B)
    (leftBlank : ∀ k : Fin B, l < k → mark (L.site c k) = false)
    (rightBlank : ∀ k : Fin B, k < r → mark (L.site (faceNeighbor c L.axis B) k) = false) :
    ∃ (N : ℕ) (x : ℕ → {x : Site d // x ∈ V.sites}),
      (x 0).val = L.site c l ∧ (x (N + 1)).val = L.site (faceNeighbor c L.axis B) r ∧
      (∀ j ≤ N, (x (j + 1)).val = (x j).val + Port.displacement (L.axis, true)) ∧
      ∀ j < N, mark (x (j + 1)).val = false := by
  let c' := faceNeighbor c L.axis B
  let N := B + r.val - l.val - 1
  have hN : l.val + (N + 1) = B + r.val := by have := l.isLt; omega
  have hmem (k : ℕ) (hk : k < 2 * B) : L.faceRowSite c k ∈ V.sites := by
    by_cases hleft : k < B
    · have he := L.faceRowSite_left c ⟨k, hleft⟩
      rw [he]
      exact hcell c hc (L.site_mem_cell c ⟨k, hleft⟩)
    · let j : Fin B := ⟨k - B, by omega⟩
      have he := L.faceRowSite_right c j
      have hq : B + j.val = k := by dsimp [j]; omega
      rw [hq] at he
      rw [he]
      exact hcell c' hc' (L.site_mem_cell c' j)
  let x (j : ℕ) : {x : Site d // x ∈ V.sites} :=
    ⟨L.faceRowSite c (l.val + min j (N + 1)), hmem _ (by
      have := r.isLt
      have hm := min_le_right j (N + 1)
      omega)⟩
  have hx (j : ℕ) (hj : j ≤ N + 1) : (x j).val = L.faceRowSite c (l.val + j) := by
    simp [x, min_eq_left hj]
  have h₀ : (x 0).val = L.site c l := by
    rw [hx 0 (Nat.zero_le _), Nat.add_zero]
    exact L.faceRowSite_left c l
  have h₁ : (x (N + 1)).val = L.site c' r := by
    rw [hx _ le_rfl, hN, L.faceRowSite_right]
  have hstep (j : ℕ) (hj : j ≤ N) :
      (x (j + 1)).val = (x j).val + Port.displacement (L.axis, true) := by
    rw [hx (j + 1) (by omega), hx j (by omega)]
    simpa only [Nat.add_assoc] using L.faceRowSite_succ c (l.val + j)
  have hb (j : ℕ) (hj : j < N) : mark (x (j + 1)).val = false := by
    rw [hx _ (by omega)]
    let k := l.val + (j + 1)
    change mark (L.faceRowSite c k) = false
    by_cases hk : k < B
    · rw [L.faceRowSite_left c ⟨k, hk⟩]
      exact leftBlank _ (show l.val < k by dsimp [k]; omega)
    · let q : Fin B := ⟨k - B, by have := r.isLt; dsimp [k] at *; omega⟩
      have he : B + q.val = k := by dsimp [q]; omega
      rw [← he, L.faceRowSite_right]
      exact rightBlank q (show q.val < r.val by dsimp [q, k]; omega)
  exact ⟨N, x, h₀, h₁, hstep, hb⟩

/-- Nearest marked values on the two sides of a shared complete port
are joined in the actual cut graph through the face, or grounded
separately at the first cut on each side. -/
theorem sharedFace_mark_jumps (c : Site d) (L : CellLine d B)
    (hc : c ∈ corners) (hc' : faceNeighbor c L.axis B ∈ corners)
    (hL : V.CompleteLine ω (hcell c hc) L)
    (hR : V.CompleteLine ω (hcell _ hc') L)
    (l r : Fin B) (hl : mark (L.site c l) = true)
    (hr : mark (L.site (faceNeighbor c L.axis B) r) = true)
    (leftBlank : ∀ k : Fin B, l < k → mark (L.site c k) = false)
    (rightBlank : ∀ k : Fin B, k < r → mark (L.site (faceNeighbor c L.axis B) k) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d) :
    let e := V.lineMarkJump ω mark corners hcell hc L hL l true hl
    let f := V.lineMarkJump ω mark corners hcell hc' L hR r false hr
    V.reverseJump ω core e = f ∨
      ∃ t t' : V.Terminal, V.reverseJump ω core e = V.terminalJump ω core t ∧
        V.reverseJump ω core f = V.terminalJump ω core t' := by
  intro e f
  obtain ⟨N, x, h₀, h₁, hstep, hb⟩ :=
    V.sharedFace_axial_points mark corners hcell c L hc hc' l r leftBlank rightBlank
  apply V.axial_interval_jumps ω core e f x (L.axis, true) N
  · exact congrArg Sum.inl (Prod.ext (Subtype.ext h₀.symm) rfl)
  · exact congrArg Sum.inl (Prod.ext (Subtype.ext h₁.symm) rfl)
  · exact hstep
  · exact fun j hj => ⟨V.not_core_of_blank ω mark corners hcell _ (hb j hj), blank _ (hb j hj)⟩

/-- The nearest marked values across a retained shared face are paid
for by the actual jump energy, with no interpolation across a cut. -/
theorem sharedFace_mark_comparison (c : Site d) (L : CellLine d B)
    (hc : c ∈ corners) (hc' : faceNeighbor c L.axis B ∈ corners)
    (hL : V.CompleteLine ω (hcell c hc) L)
    (hR : V.CompleteLine ω (hcell _ hc') L)
    (l r : Fin B) (hl : mark (L.site c l) = true)
    (hr : mark (L.site (faceNeighbor c L.axis B) r) = true)
    (leftBlank : ∀ k : Fin B, l < k → mark (L.site c k) = false)
    (rightBlank : ∀ k : Fin B, k < r → mark (L.site (faceNeighbor c L.axis B) k) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (u : V.Interior ω core → ℝ) :
    let e := V.lineMarkJump ω mark corners hcell hc L hL l true hl
    let f := V.lineMarkJump ω mark corners hcell hc' L hR r false hr
    (DirectedNetwork.zeroExtend u (V.activeTail ω core e) -
      DirectedNetwork.zeroExtend u (V.activeTail ω core f)) ^ 2 ≤
      2 * ((V.jumpDrop ω core u e) ^ 2 + (V.jumpDrop ω core u f) ^ 2) := by
  intro e f
  rcases V.sharedFace_mark_jumps ω mark corners hcell c L hc hc' hL hR l r hl hr leftBlank rightBlank blank
    with hjoin | ⟨t, t', he, hf⟩
  · have hdrop : DirectedNetwork.zeroExtend u (V.activeTail ω core e) -
        DirectedNetwork.zeroExtend u (V.activeTail ω core f) = -V.jumpDrop ω core u e := by
      rw [jumpDrop, hjoin, neg_sub]
    rw [hdrop, neg_sq]
    nlinarith [sq_nonneg (V.jumpDrop ω core u e), sq_nonneg (V.jumpDrop ω core u f)]
  · exact V.split_drop_le_grounding_jumps ω core u e f t t' he hf

/-- One selected signed-jump budget serves marked intervals, shared
faces, and the straight runs from exterior faces to ground. -/
structure FaceJumpBudget (u : V.Interior ω core → ℝ) (C : ℝ)
    extends V.LineJumpBudget ω mark corners hcell u C where
  shared : ∀ (c : Site d) (L : CellLine d B) (hc : c ∈ corners)
    (hc' : faceNeighbor c L.axis B ∈ corners)
    (hL : V.CompleteLine ω (hcell c hc) L) (hR : V.CompleteLine ω (hcell _ hc') L)
    (l r : Fin B) (hl : mark (L.site c l) = true)
    (hr : mark (L.site (faceNeighbor c L.axis B) r) = true)
    (_leftBlank : ∀ k : Fin B, l < k → mark (L.site c k) = false)
    (_rightBlank : ∀ k : Fin B, k < r → mark (L.site (faceNeighbor c L.axis B) k) = false)
    (_blank : ∀ x, mark x = false → ω x = Matching.straight d),
    selected (V.lineMarkJump ω mark corners hcell hc L hL l true hl) ∧
    selected (V.lineMarkJump ω mark corners hcell hc' L hR r false hr)
  boundary : ∀ (c : Site d) (L : CellLine d B) (hc : c ∈ corners)
    (hL : V.CompleteLine ω (hcell c hc) L) (side : Bool) (idx : ℕ → Fin B) (N : ℕ)
    (hm : mark (L.site c (idx 0)) = true)
    (_hnext : ∀ j < N, AxialStep side (idx j) (idx (j+1)))
    (_hblank : ∀ j < N, mark (L.site c (idx (j+1))) = false)
    (_blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (_hend : V.IsTerminated (V.lineDart (hcell c hc) L (idx N) side)),
    selected (V.lineMarkJump ω mark corners hcell hc L hL (idx 0) side hm)

noncomputable def totalFaceJumpBudget (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    V.FaceJumpBudget ω mark corners hcell u ((V.directed ω core O).energy u) where
  toLineJumpBudget := V.totalLineJumpBudget ω mark corners hcell O u
  shared := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨trivial,trivial⟩
  boundary := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- Across all positively oriented shared ports, each signed endpoint
dart is charged at most once. Distinct parallel jumps keep their
physical labels. -/
theorem sharedFaces_mark_charge {F : Type*} [Fintype F]
    (c : F → Site d) (L : F → CellLine d B) (unique : Function.Injective (fun f => (c f, L f)))
    (hc : ∀ f, c f ∈ corners) (hc' : ∀ f, faceNeighbor (c f) (L f).axis B ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' → Disjoint (cellSites c B) (cellSites c' B))
    (hL : ∀ f, V.CompleteLine ω (hcell _ (hc f)) (L f))
    (hR : ∀ f, V.CompleteLine ω (hcell _ (hc' f)) (L f))
    (l r : F → Fin B) (hl : ∀ f, mark ((L f).site (c f) (l f)) = true)
    (hr : ∀ f, mark ((L f).site (faceNeighbor (c f) (L f).axis B) (r f)) = true)
    (leftBlank : ∀ f (k : Fin B), l f < k → mark ((L f).site (c f) k) = false)
    (rightBlank : ∀ f (k : Fin B), k < r f → mark ((L f).site (faceNeighbor (c f) (L f).axis B) k) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (u : V.Interior ω core → ℝ) {C₀ : ℝ} (budget : V.FaceJumpBudget ω mark corners hcell u C₀) :
    (∑ f, (u (V.markedLineVertex ω mark corners hcell (hc f) (L f) (hL f) (l f) (hl f)) -
      u (V.markedLineVertex ω mark corners hcell (hc' f) (L f) (hR f) (r f) (hr f))) ^ 2) ≤
      4 * C₀ := by
  classical
  let e (f : F) := V.lineMarkJump ω mark corners hcell (hc f) (L f) (hL f) (l f) true (hl f)
  let t (f : F) := V.lineMarkJump ω mark corners hcell (hc' f) (L f) (hR f) (r f) false (hr f)
  let corner (f : F) (side : Bool) := if side then c f else faceNeighbor (c f) (L f).axis B
  let point (f : F) (side : Bool) := if side then l f else r f
  have hcorn (f : F) (s : Bool) : corner f s ∈ corners := by
    cases s
    · exact hc' f
    · exact hc f
  let legs (z : F × Bool) := if z.2 then e z.1 else t z.1
  have hraw (f : F) (side : Bool) : (legs (f, side)).val.val =
      .inl (V.lineDart (hcell _ (hcorn f side)) (L f) (point f side) side) := by
    cases side <;> rfl
  have hi : Function.Injective legs := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ he
    have h := congrArg (fun z : V.Jump ω core => z.val.val) he
    rw [hraw, hraw] at h
    have hh := Sum.inl.inj h
    have hsite : (L i).site (corner i b) (point i b) = (L j).site (corner j b') (point j b') :=
      congrArg (fun a : V.PortAt => a.1.val) hh
    have ha : (L i).axis = (L j).axis := congrArg (fun a : V.PortAt => a.2.1) hh
    have hside : b = b' := congrArg (fun a : V.PortAt => a.2.2) hh
    subst b'
    have hec : corner i b = corner j b := by
      by_contra hneq
      have hD := Finset.disjoint_left.mp (disjoint _ (hcorn i b) _ (hcorn j b) hneq)
      exact hD ((L i).site_mem_cell (corner i b) (point i b))
        (by rw [hsite]; exact (L j).site_mem_cell (corner j b) (point j b))
    have heL : L i = L j := CellLine.eq_of_site_eq_of_axis_eq (by simpa only [hec] using hsite) ha
    have hec' : c i = c j := by
      cases b
      · funext k
        have hg := congrFun hec k
        change c i k + (if k = (L i).axis then (B : ℤ) else 0) =
          c j k + (if k = (L j).axis then (B : ℤ) else 0) at hg
        rw [ha] at hg
        exact add_right_cancel hg
      · exact hec
    exact Prod.ext (unique (Prod.ext hec' heL)) rfl
  have hsel (z : F × Bool) : budget.selected (legs z) := by
    rcases z with ⟨f,b⟩
    have h := budget.shared (c f) (L f) (hc f) (hc' f) (hL f) (hR f) (l f) (r f)
      (hl f) (hr f) (leftBlank f) (rightBlank f) blank
    cases b
    · exact h.2
    · exact h.1
  have hs := JumpCharge.injective_sum V ω core budget.charge legs hi hsel
  rw [Fintype.sum_prod_type] at hs
  have hsum : (∑ i : F, ((V.jumpDrop ω core u (e i)) ^ 2 + (V.jumpDrop ω core u (t i)) ^ 2)) ≤
      2 * C₀ := by
    simpa [legs, Fintype.sum_bool, add_comm] using hs
  calc
    _ ≤ ∑ f, 2 * ((V.jumpDrop ω core u (e f)) ^ 2 + (V.jumpDrop ω core u (t f)) ^ 2) := by
      apply Finset.sum_le_sum
      intro f _
      simpa only [e, t, V.activeTail_lineMarkJump, DirectedNetwork.zeroExtend_inl] using
        V.sharedFace_mark_comparison ω mark corners hcell (c f) (L f)
          (hc f) (hc' f) (hL f) (hR f) (l f) (r f) (hl f) (hr f)
          (leftBlank f) (rightBlank f) blank u
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith


/-- The face comparison using all physical jump labels. -/
theorem sharedFaces_mark_comparison_sum {F : Type*} [Fintype F]
    (c : F → Site d) (L : F → CellLine d B) (unique : Function.Injective (fun f => (c f, L f)))
    (hc : ∀ f, c f ∈ corners) (hc' : ∀ f, faceNeighbor (c f) (L f).axis B ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' → Disjoint (cellSites c B) (cellSites c' B))
    (hL : ∀ f, V.CompleteLine ω (hcell _ (hc f)) (L f))
    (hR : ∀ f, V.CompleteLine ω (hcell _ (hc' f)) (L f))
    (l r : F → Fin B) (hl : ∀ f, mark ((L f).site (c f) (l f)) = true)
    (hr : ∀ f, mark ((L f).site (faceNeighbor (c f) (L f).axis B) (r f)) = true)
    (leftBlank : ∀ f (k : Fin B), l f < k → mark ((L f).site (c f) k) = false)
    (rightBlank : ∀ f (k : Fin B), k < r f → mark ((L f).site (faceNeighbor (c f) (L f).axis B) k) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    (∑ f, (u (V.markedLineVertex ω mark corners hcell (hc f) (L f) (hL f) (l f) (hl f)) -
      u (V.markedLineVertex ω mark corners hcell (hc' f) (L f) (hR f) (r f) (hr f))) ^ 2) ≤
      4 * (V.directed ω core O).energy u := by
  exact V.sharedFaces_mark_charge ω mark corners hcell c L unique hc hc' disjoint hL hR l r hl hr leftBlank rightBlank blank u
    (V.totalFaceJumpBudget ω mark corners hcell O u)

set_option maxHeartbeats 800000 in
/-- Comparing means using the same shared complete ports divides all
three charges by the shared-port count: the two endpoint deviations
and the actual cut-graph charge between the endpoint marks. -/
theorem sharedFaces_cellMean_charge {F : Type*} [Fintype F] {P : F → Type*} [∀ f, Fintype (P f)]
    (c : F → Site d) (L : (Σ f, P f) → CellLine d B)
    (unique : Function.Injective (fun f : Σ f, P f => (c f.1, L f)))
    (hc : ∀ f, c f ∈ corners)
    (hc' : ∀ f : Σ f, P f, faceNeighbor (c f.1) (L f).axis B ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' → Disjoint (cellSites c B) (cellSites c' B))
    (hL : ∀ f : Σ f, P f, V.CompleteLine ω (hcell _ (hc f.1)) (L f))
    (hR : ∀ f : Σ f, P f, V.CompleteLine ω (hcell _ (hc' f)) (L f))
    (l r : (Σ f, P f) → Fin B) (hl : ∀ f : Σ f, P f, mark ((L f).site (c f.1) (l f)) = true)
    (hr : ∀ f : Σ f, P f, mark ((L f).site (faceNeighbor (c f.1) (L f).axis B) (r f)) = true)
    (leftBlank : ∀ f : Σ f, P f, ∀ k : Fin B, l f < k → mark ((L f).site (c f.1) k) = false)
    (rightBlank : ∀ f : Σ f, P f, ∀ k : Fin B,
      k < r f → mark ((L f).site (faceNeighbor (c f.1) (L f).axis B) k) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (u : V.Interior ω core → ℝ) {C₀ : ℝ} (budget : V.FaceJumpBudget ω mark corners hcell u C₀)
    (C D : F → ℝ) (K : ℝ) (hK : 0 < K) (hport : ∀ f, K ≤ Fintype.card (P f)) :
    let left := fun f : Σ f, P f =>
      u (V.markedLineVertex ω mark corners hcell (hc f.1) (L f) (hL f) (l f) (hl f))
    let right := fun f : Σ f, P f =>
      u (V.markedLineVertex ω mark corners hcell (hc' f) (L f) (hR f) (r f) (hr f))
    (∑ f, (C f - D f) ^ 2) ≤
      (3 / K) * ((∑ f : Σ f, P f, ((C f.1 - left f) ^ 2 + (right f - D f.1) ^ 2)) +
        4 * C₀) := by
  classical
  intro left right
  have hcost := V.sharedFaces_mark_charge ω mark corners hcell (fun f => c f.1) L unique
    (fun f => hc f.1) hc' disjoint hL hR l r hl hr leftBlank rightBlank blank u budget
  change (∑ f : Σ f, P f, (left f - right f)^2) ≤ _ at hcost
  have hlower (f : F) : K * (C f - D f)^2 ≤
      ∑ p : P f, (C f - D f)^2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hport f) (sq_nonneg _)
  have htriangle (f : Σ f, P f) : (C f.1 - D f.1)^2 ≤
      3 * ((C f.1 - left f)^2 + (left f - right f)^2 + (right f - D f.1)^2) := by
    nlinarith only [sq_nonneg ((C f.1 - left f) - (left f - right f)),
      sq_nonneg ((C f.1 - left f) - (right f - D f.1)),
      sq_nonneg ((left f - right f) - (right f - D f.1))]
  have htotal : K * (∑ f, (C f - D f)^2) ≤
      3 * ((∑ f : Σ f, P f, ((C f.1 - left f)^2 + (right f - D f.1)^2)) +
        4 * C₀) := by
    calc
      _ ≤ ∑ f, ∑ _p : P f, (C f - D f)^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun f _ => hlower f)
      _ = ∑ f : Σ f, P f, (C f.1 - D f.1)^2 :=
        (Fintype.sum_sigma (fun f : Σ f, P f => (C f.1 - D f.1)^2)).symm
      _ ≤ _ := by
        have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Σ f, P f))) (fun f _ => htriangle f)
        simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
        simp only [Finset.sum_add_distrib]
        linarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hK).mpr
  simpa only [mul_comm (∑ f, (C f - D f)^2) K] using htotal


/-- The face comparison using all physical jump labels. -/
theorem sharedFaces_cellMean_energy {F : Type*} [Fintype F] {P : F → Type*} [∀ f, Fintype (P f)]
    (c : F → Site d) (L : (Σ f, P f) → CellLine d B)
    (unique : Function.Injective (fun f : Σ f, P f => (c f.1, L f)))
    (hc : ∀ f, c f ∈ corners)
    (hc' : ∀ f : Σ f, P f, faceNeighbor (c f.1) (L f).axis B ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' → Disjoint (cellSites c B) (cellSites c' B))
    (hL : ∀ f : Σ f, P f, V.CompleteLine ω (hcell _ (hc f.1)) (L f))
    (hR : ∀ f : Σ f, P f, V.CompleteLine ω (hcell _ (hc' f)) (L f))
    (l r : (Σ f, P f) → Fin B) (hl : ∀ f : Σ f, P f, mark ((L f).site (c f.1) (l f)) = true)
    (hr : ∀ f : Σ f, P f, mark ((L f).site (faceNeighbor (c f.1) (L f).axis B) (r f)) = true)
    (leftBlank : ∀ f : Σ f, P f, ∀ k : Fin B, l f < k → mark ((L f).site (c f.1) k) = false)
    (rightBlank : ∀ f : Σ f, P f, ∀ k : Fin B,
      k < r f → mark ((L f).site (faceNeighbor (c f.1) (L f).axis B) k) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ)
    (C D : F → ℝ) (K : ℝ) (hK : 0 < K) (hport : ∀ f, K ≤ Fintype.card (P f)) :
    let left := fun f : Σ f, P f =>
      u (V.markedLineVertex ω mark corners hcell (hc f.1) (L f) (hL f) (l f) (hl f))
    let right := fun f : Σ f, P f =>
      u (V.markedLineVertex ω mark corners hcell (hc' f) (L f) (hR f) (r f) (hr f))
    (∑ f, (C f - D f) ^ 2) ≤
      (3 / K) * ((∑ f : Σ f, P f, ((C f.1 - left f) ^ 2 + (right f - D f.1) ^ 2)) +
        4 * (V.directed ω core O).energy u) := by
  exact V.sharedFaces_cellMean_charge ω mark corners hcell c L unique hc hc' disjoint hL hR l r hl hr leftBlank rightBlank blank u
    (V.totalFaceJumpBudget ω mark corners hcell O u) C D K hK hport

/-- An outward interval from the nearest mark on a complete boundary
row reaches ground, even when an internal cut stops it before the
exterior. The interval uses the actual signed row and terminal. -/
theorem boundaryFace_mark_to_terminal (c : Site d) (L : CellLine d B)
    (hc : c ∈ corners) (hL : V.CompleteLine ω (hcell c hc) L)
    (side : Bool) (idx : ℕ → Fin B) (N : ℕ)
    (hm : mark (L.site c (idx 0)) = true)
    (hnext : ∀ j < N, AxialStep side (idx j) (idx (j + 1)))
    (hblank : ∀ j < N, mark (L.site c (idx (j + 1))) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hend : V.IsTerminated (V.lineDart (hcell c hc) L (idx N) side)) :
    let e := V.lineMarkJump ω mark corners hcell hc L hL (idx 0) side hm
    ∃ t : V.Terminal, V.reverseJump ω core e = V.terminalJump ω core t := by
  intro e
  have hex : ∃ j ≤ N, V.IsTerminated (V.lineDart (hcell c hc) L (idx j) side) :=
    ⟨N, le_rfl, hend⟩
  let j := Nat.find hex
  have hj : j ≤ N ∧ V.IsTerminated (V.lineDart (hcell c hc) L (idx j) side) := Nat.find_spec hex
  have hclear (i : ℕ) (hi : i < j) :
      ¬ V.IsTerminated (V.lineDart (hcell c hc) L (idx i) side) :=
    fun he => Nat.find_min hex hi ⟨hi.le.trans hj.1, he⟩
  exact ⟨⟨V.lineDart (hcell c hc) L (idx j) side, hj.2⟩,
    (V.lineMarked_axial_jump_to_first_cut ω mark corners hcell hc L hL side j idx hm
      (fun i hi => hnext _ (hi.trans_le hj.1)) hclear
      (fun i hi => hblank _ (hi.trans_le hj.1))
      (fun i hi => blank _ (hblank _ (hi.trans_le hj.1))) hj.2).2⟩

/-- The corresponding exterior face drop is exactly the squared mark
value in its actual grounded jump energy. -/
theorem boundaryFace_mark_drop (c : Site d) (L : CellLine d B)
    (hc : c ∈ corners) (hL : V.CompleteLine ω (hcell c hc) L)
    (side : Bool) (idx : ℕ → Fin B) (N : ℕ)
    (hm : mark (L.site c (idx 0)) = true)
    (hnext : ∀ j < N, AxialStep side (idx j) (idx (j + 1)))
    (hblank : ∀ j < N, mark (L.site c (idx (j + 1))) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hend : V.IsTerminated (V.lineDart (hcell c hc) L (idx N) side))
    (u : V.Interior ω core → ℝ) :
    let e := V.lineMarkJump ω mark corners hcell hc L hL (idx 0) side hm
    (u (V.markedLineVertex ω mark corners hcell hc L hL (idx 0) hm))^2 =
      (V.jumpDrop ω core u e)^2 := by
  intro e
  obtain ⟨t, ht⟩ := V.boundaryFace_mark_to_terminal ω mark corners hcell c L hc hL
    side idx N hm hnext hblank blank hend
  rw [jumpDrop, ht, V.activeTail_terminalJump, V.activeTail_lineMarkJump,
    DirectedNetwork.zeroExtend_inr, DirectedNetwork.zeroExtend_inl, zero_sub, neg_sq]

/-- Distinct signed boundary ports charge distinct actual terminal
jumps, including when the first stopping cut is strictly internal. -/
theorem boundaryFaces_mark_charge {F : Type*} [Fintype F]
    (c : F → Site d) (L : F → CellLine d B) (side : F → Bool)
    (unique : Function.Injective (fun f => (c f, L f, side f)))
    (hc : ∀ f, c f ∈ corners)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (complete : ∀ f, V.CompleteLine ω (hcell _ (hc f)) (L f))
    (idx : F → ℕ → Fin B) (N : F → ℕ)
    (hm : ∀ f, mark ((L f).site (c f) (idx f 0)) = true)
    (hnext : ∀ f j, j < N f → AxialStep (side f) (idx f j) (idx f (j + 1)))
    (hblank : ∀ f j, j < N f → mark ((L f).site (c f) (idx f (j + 1))) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hend : ∀ f, V.IsTerminated (V.lineDart (hcell _ (hc f)) (L f) (idx f (N f)) (side f)))
    (u : V.Interior ω core → ℝ) {C₀ : ℝ} (budget : V.FaceJumpBudget ω mark corners hcell u C₀) :
    (∑ f, (u (V.markedLineVertex ω mark corners hcell (hc f) (L f) (complete f) (idx f 0) (hm f)))^2) ≤
      2 * C₀ := by
  classical
  let jump (f : F) := V.lineMarkJump ω mark corners hcell (hc f) (L f) (complete f) (idx f 0) (side f) (hm f)
  have hinj : Function.Injective jump := by
    intro f g he
    have he' := congrArg (fun a : V.Jump ω core => a.val.val) he
    change Sum.inl (V.lineDart (hcell _ (hc f)) (L f) (idx f 0) (side f)) =
      Sum.inl (V.lineDart (hcell _ (hc g)) (L g) (idx g 0) (side g)) at he'
    have hraw := Sum.inl.inj he'
    have hs : (L f).site (c f) (idx f 0) = (L g).site (c g) (idx g 0) :=
      congrArg (fun p : V.PortAt => p.1.val) hraw
    have hdir : (L f).axis = (L g).axis := congrArg (fun p : V.PortAt => p.2.1) hraw
    have hsign : side f = side g := congrArg (fun p : V.PortAt => p.2.2) hraw
    have hc' : c f = c g := by
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint _ (hc f) _ (hc g) hne)
        ((L f).site_mem_cell (c f) (idx f 0)) (by rw [hs]; exact (L g).site_mem_cell (c g) (idx g 0))
    have hL : L f = L g := CellLine.eq_of_site_eq_of_axis_eq (by simpa only [hc'] using hs) hdir
    exact unique (Prod.ext hc' (Prod.ext hL hsign))
  have hmeasure (f : F) :
      (u (V.markedLineVertex ω mark corners hcell (hc f) (L f) (complete f) (idx f 0) (hm f)))^2 =
        (V.jumpDrop ω core u (jump f))^2 :=
    V.boundaryFace_mark_drop ω mark corners hcell (c f) (L f) (hc f) (complete f)
      (side f) (idx f) (N f) (hm f) (hnext f) (hblank f) blank (hend f) u
  simp_rw [hmeasure]
  exact JumpCharge.injective_sum V ω core budget.charge jump hinj
    (fun f => budget.boundary (c f) (L f) (hc f) (complete f) (side f) (idx f) (N f)
      (hm f) (hnext f) (hblank f) blank (hend f))

/-- The face comparison using all physical jump labels. -/
theorem boundaryFaces_mark_energy {F : Type*} [Fintype F]
    (c : F → Site d) (L : F → CellLine d B) (side : F → Bool)
    (unique : Function.Injective (fun f => (c f, L f, side f)))
    (hc : ∀ f, c f ∈ corners)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (complete : ∀ f, V.CompleteLine ω (hcell _ (hc f)) (L f))
    (idx : F → ℕ → Fin B) (N : F → ℕ)
    (hm : ∀ f, mark ((L f).site (c f) (idx f 0)) = true)
    (hnext : ∀ f j, j < N f → AxialStep (side f) (idx f j) (idx f (j + 1)))
    (hblank : ∀ f j, j < N f → mark ((L f).site (c f) (idx f (j + 1))) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hend : ∀ f, V.IsTerminated (V.lineDart (hcell _ (hc f)) (L f) (idx f (N f)) (side f)))
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    (∑ f, (u (V.markedLineVertex ω mark corners hcell (hc f) (L f) (complete f) (idx f 0) (hm f)))^2) ≤
      2 * (V.directed ω core O).energy u := by
  exact V.boundaryFaces_mark_charge ω mark corners hcell c L side unique hc disjoint complete idx N hm hnext hblank blank hend u
    (V.totalFaceJumpBudget ω mark corners hcell O u)

set_option maxHeartbeats 800000 in
/-- Average over the actual complete ports on each exterior face. -/
theorem boundaryFaces_cellMean_charge {F : Type*} [Fintype F]
    {P : F → Type*} [∀ f, Fintype (P f)]
    (c : F → Site d) (L : (Σ f, P f) → CellLine d B) (side : (Σ f, P f) → Bool)
    (unique : Function.Injective (fun f : Σ f, P f => (c f.1, L f, side f)))
    (hc : ∀ f, c f ∈ corners)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (complete : ∀ f : Σ f, P f, V.CompleteLine ω (hcell _ (hc f.1)) (L f))
    (idx : (Σ f, P f) → ℕ → Fin B) (N : (Σ f, P f) → ℕ)
    (hm : ∀ f, mark ((L f).site (c f.1) (idx f 0)) = true)
    (hnext : ∀ f j, j < N f → AxialStep (side f) (idx f j) (idx f (j + 1)))
    (hblank : ∀ f j, j < N f → mark ((L f).site (c f.1) (idx f (j + 1))) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hend : ∀ f, V.IsTerminated (V.lineDart (hcell _ (hc f.1)) (L f) (idx f (N f)) (side f)))
    (u : V.Interior ω core → ℝ) {C₀ : ℝ} (budget : V.FaceJumpBudget ω mark corners hcell u C₀)
    (mean : F → ℝ) (K : ℝ) (hK : 0 < K) (hport : ∀ f, K ≤ Fintype.card (P f)) :
    let value := fun f : Σ f, P f =>
      u (V.markedLineVertex ω mark corners hcell (hc f.1) (L f) (complete f) (idx f 0) (hm f))
    (∑ f, (mean f)^2) ≤ (2 / K) * ((∑ f : Σ f, P f, (mean f.1 - value f)^2) +
      2 * C₀) := by
  classical
  intro value
  have hg := V.boundaryFaces_mark_charge ω mark corners hcell (fun f => c f.1) L side unique
    (fun f => hc f.1) disjoint complete idx N hm hnext hblank blank hend u budget
  change (∑ f, (value f)^2) ≤ _ at hg
  rw [div_mul_eq_mul_div, le_div_iff₀ hK, mul_comm _ K]
  calc
    _ = ∑ f, K * (mean f)^2 := (Finset.mul_sum Finset.univ (fun f => (mean f)^2) K)
    _ ≤ ∑ f, ∑ _ : P f, (mean f)^2 := by
      apply Finset.sum_le_sum
      intro f _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hport f) (sq_nonneg _)
    _ = ∑ f : Σ f, P f, (mean f.1)^2 := (Fintype.sum_sigma (fun f : Σ f, P f => (mean f.1)^2)).symm
    _ ≤ ∑ f : Σ f, P f, (2 * (mean f.1 - value f)^2 + 2 * (value f)^2) := by
      apply Finset.sum_le_sum
      intro f _
      nlinarith only [sq_nonneg (mean f.1 - 2 * value f)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by norm_num))

/-- The face comparison using all physical jump labels. -/
theorem boundaryFaces_cellMean_energy {F : Type*} [Fintype F]
    {P : F → Type*} [∀ f, Fintype (P f)]
    (c : F → Site d) (L : (Σ f, P f) → CellLine d B) (side : (Σ f, P f) → Bool)
    (unique : Function.Injective (fun f : Σ f, P f => (c f.1, L f, side f)))
    (hc : ∀ f, c f ∈ corners)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (complete : ∀ f : Σ f, P f, V.CompleteLine ω (hcell _ (hc f.1)) (L f))
    (idx : (Σ f, P f) → ℕ → Fin B) (N : (Σ f, P f) → ℕ)
    (hm : ∀ f, mark ((L f).site (c f.1) (idx f 0)) = true)
    (hnext : ∀ f j, j < N f → AxialStep (side f) (idx f j) (idx f (j + 1)))
    (hblank : ∀ f j, j < N f → mark ((L f).site (c f.1) (idx f (j + 1))) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hend : ∀ f, V.IsTerminated (V.lineDart (hcell _ (hc f.1)) (L f) (idx f (N f)) (side f)))
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ)
    (mean : F → ℝ) (K : ℝ) (hK : 0 < K) (hport : ∀ f, K ≤ Fintype.card (P f)) :
    let value := fun f : Σ f, P f =>
      u (V.markedLineVertex ω mark corners hcell (hc f.1) (L f) (complete f) (idx f 0) (hm f))
    (∑ f, (mean f)^2) ≤ (2 / K) * ((∑ f : Σ f, P f, (mean f.1 - value f)^2) +
      2 * (V.directed ω core O).energy u) := by
  exact V.boundaryFaces_cellMean_charge ω mark corners hcell c L side unique hc disjoint complete idx N hm hnext hblank blank hend u
    (V.totalFaceJumpBudget ω mark corners hcell O u) mean K hK hport

end LorentzMirror.Moments.CutVolume
