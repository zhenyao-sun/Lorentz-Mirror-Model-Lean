module

public import Lorentz.NominatedPhysicalSwitches
public import Lorentz.MarkedIntervalExtreme

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry Exposure Surgery Function
open scoped Classical

theorem square_subset_add_radii {a x : Vertex} {r s : ℕ}
    (hx : x ∈ square a r) : square x s ⊆ square a (r + s) := by
  intro y hy
  rw [mem_square] at hx hy ⊢
  push_cast
  omega

/-- The first physical blank return supplies a normalized supporting
interval, whose extremum and all darts fit the fixed tile catalog. -/
theorem nominated_firstLoss_normalized_geometry (a x : Vertex) (ω : Config) (b v : ℕ)
    (hRange : b + 10 ≤ v) (hx : x ∈ square a (2 ^ b))
    (hno : ¬ blankReturn ω x v) (hret : blankReturn ω x (v + 1)) :
    ∃ (n : Fin 4) (near : Vertex) (first last : Dart) (middle walk : List Dart),
      let Ω := nominatedFrameField a n.val ω
      let X := nominatedFrameSite a n.val x
      first.tail = X ∧ last.head = X ∧
      TraceSegment.follows Ω (first :: middle ++ [last]) ∧
      near ∈ square 0 (2 ^ (v + 2)) ∧
      (∀ d ∈ first :: middle ++ [last],
        (d.tail ∈ square 0 (2 ^ (v + 2)) ∧ near.2 ≤ d.tail.2) ∧
        (d.head ∈ square 0 (2 ^ (v + 2)) ∧ near.2 ≤ d.head.2)) ∧
      EdgeWalk near walk last.tail ∧ (∀ d ∈ walk, d ∈ first :: middle) ∧
      near.2 + ((2 ^ v - 1 : ℕ) : ℤ) < last.tail.2 := by
  let Ω := translateConfig a ω
  have hx' : x - a ∈ square 0 (2 ^ b) := nominatedFrame_square_zero_iff a x 0 _ |>.mpr hx
  obtain ⟨F,L,M,hF,hL,hFollow,hConf,hFar⟩ := firstBlankReturn_marked_interval Ω (x-a) v
    (fun h ↦ hno ((blankReturn_translate_iff a x ω v).mp h))
    ((blankReturn_translate_iff a x ω (v + 1)).mpr hret)
  have hrad : 1 ≤ (2 : ℕ) ^ v - 1 := by
    have h : (2 : ℕ) ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨n, near, walk, hNear, hWalk, hOn, hDepth, hMin⟩ :=
    markedInterval_exists_rotated_extreme F L M hFollow (2 ^ v - 1) hrad hFar
  let E := Dart.rotate^[n.val]
  have hbound : square (x-a) (2 ^ (v + 1)) ⊆ square 0 (2 ^ (v + 2)) :=
    (square_subset_add_radii hx').trans (square_mono _ (by
      have h : (2 : ℕ)^b ≤ 2 ^ (v + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show v+2 = (v+1)+1 by omega, pow_succ]
      omega))
  have hRaw (d : Dart) (hd : d ∈ F :: M ++ [L]) :
      (E d).tail ∈ square 0 (2 ^ (v + 2)) ∧ (E d).head ∈ square 0 (2 ^ (v + 2)) := by
    rw [show (E d).tail = (rotateVertex^[n.val]) d.tail from iterated_rotatedDart_tail d _,
      show (E d).head = (rotateVertex^[n.val]) d.head from iterated_rotatedDart_head d _,
      iterated_rotateVertex_mem_centered_square, iterated_rotateVertex_mem_centered_square]
    exact ⟨hbound (hConf d hd).1, hbound (hConf d hd).2⟩
  have hMapped : (F :: M ++ [L]).map E = E F :: M.map E ++ [E L] := by simp
  have hn' : near ∈ square 0 (2 ^ (v + 2)) := by
    simp only [walkVertices, List.mem_cons] at hNear
    rcases hNear with he | hm
    · exact he ▸ (hRaw F (by simp)).1
    · obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp hd
      exact he ▸ (hRaw e (List.mem_append_left _ he')).2
  refine ⟨n, near, E F, E L, M.map E, walk, ?_, ?_, ?_, hn', ?_, hWalk, ?_, hDepth⟩
  · rw [nominatedFrameSite_apply, show (E F).tail = (rotateVertex^[n.val]) F.tail from
      iterated_rotatedDart_tail F _, hF]
  · rw [nominatedFrameSite_apply, show (E L).head = (rotateVertex^[n.val]) L.head from
      iterated_rotatedDart_head L _, hL]
  · rw [nominatedFrameField_eq, ← hMapped]
    exact iterated_rotate_follows Ω _ hFollow n.val
  · intro d hd
    rw [← hMapped] at hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    exact ⟨⟨(hRaw e he).1, (hMin _ hd).1⟩, ⟨(hRaw e he).2, (hMin _ hd).2⟩⟩
  · simpa [E] using hOn

/-- Each supporting return at the actual first-loss mesh induces a
physical switch away from the nominated tile. The inverse permits the
confined-circuit outcome of the support cut. -/
theorem nominated_firstLoss_support_switches {sites : Finset Vertex}
    (a x : Vertex) (ω : Config) (tile : Finset Vertex) (b v m₀ : ℕ)
    (hv : 17 ≤ v) (hRange : b + 10 ≤ v) (hTile : tile ⊆ square a (2 ^ b)) (hx : x ∈ tile)
    (hno : ¬ blankReturn ω x v) (hret : blankReturn ω x (v + 1))
    (hSites : ∀ n : Fin 4, square 0 (2 ^ (v + 3)) ⊆
      sites.map (nominatedFrameSite a n.val).toEmbedding)
    (hReturns : ∀ (n : Fin 4) near, near ∈ square 0 (2 ^ (v + 2)) →
      let s := 2 ^ (v - 11)
      m₀ ≤ (lowerReturnStarts (nominatedSupportCut v s (externalLineIndex (-near.2) s))
        near s (nominatedFrameField a n.val ω)).card) :
    ∃ (n : Fin 4) (near : Vertex), near ∈ square 0 (2 ^ (v + 2)) ∧
      let s := 2 ^ (v - 11)
      let cut := nominatedSupportCut v s (externalLineIndex (-near.2) s)
      ∃ D : Finset sites, m₀ ≤ D.card ∧ ∀ z ∈ D, z.val ∉ tile ∧
        ∃ p, p ≠ ω z.val ∧ ω ∈ nominatedFrameCandidates a n.val
          (nomineeAtLineCandidates cut) (switch ω z.val p) x x := by
  obtain ⟨n,near,F,L,M,W,hF,hL,hFollow,hNear,hBounds,hWalk,hOn,hDepth⟩ :=
    nominated_firstLoss_normalized_geometry a x ω b v hRange (hTile hx) hno hret
  let s : ℕ := 2 ^ (v - 11)
  let r : ℕ := 2 ^ (v - 2)
  let cut := nominatedSupportCut v s (externalLineIndex (-near.2) s)
  let V := nominatedFrameSite a n.val
  let Ω := nominatedFrameField a n.val ω
  let mask := square 0 r
  have hs : 0 < s := by dsimp [s]; positivity
  have hsite : cut ⊆ sites.map V.toEmbedding := (Finset.filter_subset _ _).trans (hSites n)
  have hCut (d : Dart) (hd : d ∈ F :: M ++ [L]) : d.tail ∈ cut ∧ d.head ∈ cut :=
    let h := hBounds d hd
    ⟨mem_nominatedSupportCut_of_above_near near d.tail v s hs h.1.1 h.1.2,
      mem_nominatedSupportCut_of_above_near near d.head v s hs h.2.1 h.2.2⟩
  have hstep (d : Dart) : d.head ∈ square d.tail 1 ∧ d.tail ∈ square d.head 1 := by
    rcases d with ⟨⟨α,β⟩,e⟩
    cases e <;> simp [Dart.head, Direction.step] <;> omega
  have hX : V x ∈ square 0 (2 ^ b) := (nominatedFrame_square_zero_iff a x n.val _).mpr (hTile hx)
  have hR : 2 ^ b + 1 ≤ r := by
    have h : (2 : ℕ)^b ≤ 2 ^ (v - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have hp : (1 : ℕ) ≤ 2 ^ (v - 3) := one_le_pow₀ (by decide)
    dsimp [r]
    rw [show v-2 = (v-3)+1 by omega, pow_succ]
    omega
  have hMask (d : Vertex) (hd : d ∈ square (V x) 1) : d ∈ mask :=
    square_mono 0 hR (square_subset_add_radii hX hd)
  have hFmask : F.tail ∈ mask ∧ F.head ∈ mask := by
    refine ⟨?_,hMask _ (hF ▸ (hstep F).1)⟩
    rw [hF]
    exact hMask _ (by change V x ∈ square (V x) 1; simp)
  have hLmask : L.tail ∈ mask := hMask _ (hL ▸ (hstep L).2)
  have hSmall : (2 ^ v - 1 : ℕ) + 1 = 2 ^ v := by
    have h : (1 : ℕ) ≤ 2 ^ v := one_le_pow₀ (by decide)
    omega
  have hExact : ((2 ^ v : ℕ) : ℤ) = 4 * (r : ℤ) := by
    dsimp [r]
    conv_lhs => rw [show v = (v - 2) + 2 by omega, pow_add]
    ring
  have hLast : L.tail.2 ≤ (r : ℤ) := by
    have h := (mem_square _ _ _).mp hLmask
    simpa using h.2.2.2
  have hd : near.2 + (((2 ^ v - 1 : ℕ) : ℤ)) < L.tail.2 := hDepth
  have hh : (((2 ^ v - 1 : ℕ) : ℤ)) + 1 = 4 * (r : ℤ) := by
    exact (by exact_mod_cast hSmall : _ = ((2 ^ v : ℕ) : ℤ)).trans hExact
  have hNearRadius : 2 * (r : ℝ) ≤ pointRadius 0 near.toPoint := by
    have h : -near.2 ≥ 2 * (r : ℤ) := by omega
    have h' : -(near.2 : ℝ) ≥ 2 * (r : ℝ) := by exact_mod_cast h
    exact h'.trans ((neg_le_abs _).trans (by simp [pointRadius, Vertex.toPoint]))
  have hMesh : 12 * (s : ℝ) + 1/2 < r := by
    have he : (r : ℝ) = 512 * (s : ℝ) := by
      dsimp [r,s]
      rw [show v-2 = (v-11)+9 by omega, pow_add, Nat.cast_mul]
      ring
    have hp : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hSpan : near.2 + 8 * (s : ℤ) ≤ L.tail.2 := by
    have he : (r : ℤ) = 512 * (s : ℤ) := by
      dsimp [r,s]
      rw [show v-2 = (v-11)+9 by omega, pow_add]
      ring
    omega
  let R := lowerReturnSupply cut near s Ω
  have hAvoid (t : R.returns) (d : Dart) (hd : d ∈ t.val.trace Ω) :
      d.head ∉ mask :=
    (supportTube_midpoint_avoids_square near s r hs hNearRadius hMesh d (R.tube t d hd)).2
  have hInner (d : Dart) (hd : d ∈ W) : near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2 :=
    let h := hBounds d (List.mem_append_left _ (hOn d hd))
    ⟨h.1.2,h.2.2⟩
  have hS (z : sites.map V.toEmbedding) (h : z.val ∉ mask) :
      z.val ∉ (tile ∪ tile).map V.toEmbedding := by
    intro hh
    obtain ⟨y, hy, hEq⟩ := Finset.mem_map.mp hh
    have hY := (nominatedFrame_square_zero_iff a y n.val _).mpr (hTile (by simpa using hy))
    apply h
    rw [← hEq]
    exact square_mono 0 (by omega : 2 ^ b ≤ r) hY
  have hOut : ∃ C : Finset (sites.map V.toEmbedding), C.card = R.returns.card ∧
      ∀ z ∈ C, z.val ∉ (tile ∪ tile).map V.toEmbedding ∧ ∃ p, p ≠ Ω z.val ∧
        Ω ∈ nomineeAtLineCandidates cut (switch Ω z.val p) (V x) (V x) := by
    rcases R.markedInterval_supply hs F L M W hSpan hFmask hLmask hFollow hCut hWalk hOn hInner hAvoid
      with ⟨S, hS'⟩ | ⟨S, hS'⟩
    · obtain ⟨C,hC,h⟩ := S.switches hsite
      refine ⟨C,hC.trans hS',fun z hz ↦ ?_⟩
      obtain ⟨hMiss,p,hp,hi⟩ := h z hz
      exact ⟨hS z hMiss,p,hp,mem_nomineeAtLineCandidates (Or.inl hF) (Or.inr hL) (Or.inl hi)⟩
    · obtain ⟨C,hC,h⟩ := S.switches hsite
      refine ⟨C,hC.trans hS',fun z hz ↦ ?_⟩
      obtain ⟨hMiss,p,hp,hi⟩ := h z hz
      exact ⟨hS z hMiss,p,hp,mem_nomineeAtLineCandidates (Or.inl hF) (Or.inr hL) (Or.inr hi)⟩
  obtain ⟨C,hC,h⟩ := hOut
  obtain ⟨D,hD,hd⟩ := nominated_pullback_switches a n.val ω tile tile x x cut C h
  exact ⟨n,near,hNear,D,(hReturns n near hNear).trans (hC.symm.trans hD.symm).le,
    fun z hz ↦ by simpa using hd z hz⟩

end Lorentz.ArmCollisionSums
