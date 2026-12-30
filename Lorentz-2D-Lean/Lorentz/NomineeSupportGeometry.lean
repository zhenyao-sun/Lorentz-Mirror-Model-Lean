module

public import Lorentz.GridReturnSupply
public import Lorentz.MarkedSupportInterval

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery

/-- The physical endpoints of the rounded returns occupy three disjoint
radial ranges as the route unit is multiplied by four. The radial reference
point is the actual extremum and so is shared by all three rounded grids. -/
theorem lowerTube_endpoint_radial (near : Vertex) (s : ℕ) (hs : 0 < s) (d : Dart) (v : Vertex)
    (hv : v = d.tail ∨ v = d.head)
    (hm : supportTube (s : ℝ) (d.point (1/2) - lowerSupportOrigin near s)) :
    (11/4 : ℝ) * s ≤ pointRadius near.toPoint v.toPoint ∧
      pointRadius near.toPoint v.toPoint ≤ (17/2 : ℝ) * s := by
  let origin := lowerSupportOrigin near s
  let p := d.point (1/2)
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨hx₁,hx₂⟩ := tangentCenter_offset near.1 s hs
  have hy₁ : (s : ℝ) < (near.2 : ℝ) - origin.2 := by
    change (s : ℝ) < (near.2 : ℝ) - (lowerSupportRow near.2 s : ℝ)
    exact_mod_cast (lowerSupportRow_margin near.2 s hs).1
  have hy₂ : (near.2 : ℝ) - origin.2 ≤ (2 : ℝ) * s := by
    change (near.2 : ℝ) - (lowerSupportRow near.2 s : ℝ) ≤ (2 : ℝ) * s
    exact_mod_cast (lowerSupportRow_margin near.2 s hs).2
  have hnearX₁ : -((s : ℝ)) ≤ origin.1 - (near.1 : ℝ) := by
    change -((s : ℝ)) ≤ tangentCenter near.1 s - (near.1 : ℝ)
    linarith
  have hnearX₂ : origin.1 - (near.1 : ℝ) ≤ (s : ℝ) := by
    change tangentCenter near.1 s - (near.1 : ℝ) ≤ (s : ℝ)
    linarith
  have hdist := dart_midpoint_distance d v hv
  change max |(v.1 : ℝ) - p.1| |(v.2 : ℝ) - p.2| ≤ 1/2 at hdist
  obtain ⟨hdx,hdy⟩ := max_le_iff.mp hdist
  have hdx' := abs_le.mp hdx
  have hdy' := abs_le.mp hdy
  change (11/4 : ℝ) * s ≤ max |(v.1 : ℝ) - near.1| |(v.2 : ℝ) - near.2| ∧
    max |(v.1 : ℝ) - near.1| |(v.2 : ℝ) - near.2| ≤ (17/2 : ℝ) * s
  change supportTube (s : ℝ) (p.1-origin.1,p.2-origin.2) at hm
  rcases hm with ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩ | ⟨hx,hy⟩
  · obtain ⟨hxa,hxb⟩ := abs_le.mp hx
    refine ⟨?_,max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩)⟩
    · apply le_trans _ (le_max_left _ _)
      linarith [neg_le_abs ((v.1 : ℝ) - near.1), hdx'.2]
    all_goals linarith [hdx'.1,hdx'.2,hdy'.1,hdy'.2]
  · obtain ⟨hxa,hxb⟩ := abs_le.mp hx
    refine ⟨?_,max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩)⟩
    · apply le_trans _ (le_max_left _ _)
      linarith [le_abs_self ((v.1 : ℝ) - near.1), hdx'.1]
    all_goals linarith [hdx'.1,hdx'.2,hdy'.1,hdy'.2]
  · obtain ⟨hxa,hxb⟩ := abs_le.mp hx
    obtain ⟨hya,hyb⟩ := abs_le.mp hy
    refine ⟨?_,max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩)⟩
    · apply le_trans _ (le_max_right _ _)
      linarith [le_abs_self ((v.2 : ℝ) - near.2),hdy'.1]
    all_goals linarith [hdx'.1,hdx'.2,hdy'.1,hdy'.2]

/-- Radial band for either endpoint of any return bond of a rounded route. -/
def roundedReturnBand (near : Vertex) (s : ℝ) : Set Point :=
  {p | (11/4 : ℝ) * s ≤ pointRadius near.toPoint p ∧
    pointRadius near.toPoint p ≤ (17/2 : ℝ) * s}

private theorem roundedReturnBand_separation (near : Vertex) {u : ℝ} (hu : 0 < u)
    {i j : Fin 3} (hij : i < j) {p q : Point}
    (hp : p ∈ roundedReturnBand near (supportScale u i))
    (hq : q ∈ roundedReturnBand near (supportScale u j)) :
    (5/2 : ℝ) * u ≤ pointRadius p q := by
  have htri := pointRadius_triangle near.toPoint q p
  have hlo := hq.1
  have hhi := hp.2
  fin_cases i <;> fin_cases j <;> simp_all [supportScale] <;> linarith

/-- Two tiles each of diameter at most twice the smallest unit cannot
block all three rounded routes at the extremum. -/
theorem exists_roundedReturnBand_misses_tiles (near : Vertex) (tileA tileB : Set Point)
    {u : ℝ} (hu : 0 < u)
    (hA : ∀ p ∈ tileA, ∀ q ∈ tileA, pointRadius p q ≤ 2*u)
    (hB : ∀ p ∈ tileB, ∀ q ∈ tileB, pointRadius p q ≤ 2*u) :
    ∃ i : Fin 3, Disjoint tileA (roundedReturnBand near (supportScale u i)) ∧
      Disjoint tileB (roundedReturnBand near (supportScale u i)) := by
  have atMost (tile : Set Point) (hd : ∀ p ∈ tile, ∀ q ∈ tile, pointRadius p q ≤ 2*u)
      (i j : Fin 3) (ha : (tile ∩ roundedReturnBand near (supportScale u i)).Nonempty)
      (hb : (tile ∩ roundedReturnBand near (supportScale u j)).Nonempty) : i = j := by
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    rcases lt_trichotomy i j with h | h | h
    · have := roundedReturnBand_separation near hu h hp.2 hq.2
      linarith [hd p hp.1 q hq.1]
    · exact h
    · have := roundedReturnBand_separation near hu h hq.2 hp.2
      linarith [hd q hq.1 p hp.1]
  by_contra! no
  have hit (i : Fin 3) : (tileA ∩ roundedReturnBand near (supportScale u i)).Nonempty ∨
      (tileB ∩ roundedReturnBand near (supportScale u i)).Nonempty := by
    by_cases a : Disjoint tileA (roundedReturnBand near (supportScale u i))
    · exact Or.inr (Set.not_disjoint_iff.mp (no i a))
    · exact Or.inl (Set.not_disjoint_iff.mp a)
  rcases hit 0 with h₀ | h₀ <;> rcases hit 1 with h₁ | h₁ <;> rcases hit 2 with h₂ | h₂
  all_goals
    first
    | exact (by decide : (0 : Fin 3) ≠ 1) (atMost tileA hA 0 1 h₀ h₁)
    | exact (by decide : (0 : Fin 3) ≠ 2) (atMost tileA hA 0 2 h₀ h₂)
    | exact (by decide : (1 : Fin 3) ≠ 2) (atMost tileA hA 1 2 h₁ h₂)
    | exact (by decide : (0 : Fin 3) ≠ 1) (atMost tileB hB 0 1 h₀ h₁)
    | exact (by decide : (0 : Fin 3) ≠ 2) (atMost tileB hB 0 2 h₀ h₂)
    | exact (by decide : (1 : Fin 3) ≠ 2) (atMost tileB hB 1 2 h₁ h₂)

/-- Convert a physical interval with an extremal suffix to exact return
records for either possible trace type in the supporting cut. -/
theorem LowerGridReturns.markedInterval_supply {inside mask : Finset Vertex} {ω : Config}
    {near : Vertex} {s : ℕ} (R : LowerGridReturns inside ω near s) (hs : 0 < s)
    (first last : Dart) (middle walk : List Dart)
    (hSpan : near.2 + 8*(s : ℤ) ≤ last.tail.2)
    (hFirst : first.tail ∈ mask ∧ first.head ∈ mask) (hLast : last.tail ∈ mask)
    (hFollow : TraceSegment.follows ω (first :: middle ++ [last]))
    (hConf : ∀ d ∈ first :: middle ++ [last], d.tail ∈ inside ∧ d.head ∈ inside)
    (hWalk : EdgeWalk near walk last.tail) (hOn : ∀ d ∈ walk, d ∈ first :: middle)
    (hInner : ∀ d ∈ walk, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2)
    (hAvoid : ∀ a : R.returns, ∀ d ∈ a.val.trace ω, d.head ∉ mask) :
    (∃ S : TaggedArcLineSupply inside mask ω first last, S.returns.card = R.returns.card) ∨
    (∃ S : SupportingCircuitSupply inside mask ω first, S.returns.card = R.returns.card) := by
  rcases confined_interval_terminal_or_circuit ω (first :: middle ++ [last]) first rfl hFollow hConf with
    ⟨b,lead,tail,hb⟩ | ⟨hp,hconf,hcirc⟩
  · have hSplit : b.trace ω = lead ++ (first :: middle) ++ last :: tail := by
      rw [← hb]
      simp [List.append_assoc]
    exact Or.inl ⟨R.arcSupply_avoiding hs hSpan hAvoid b lead middle tail hSplit
      hFirst hLast walk hWalk hOn hInner,rfl⟩
  · have hOnCircuit (d : Dart) (hd : d ∈ walk) : d ∈ circuitTrace ω first :=
      hcirc d (List.mem_append_left _ (hOn d hd))
    exact Or.inr ⟨R.circuitSupply_avoiding hs hSpan hAvoid hp hconf hFirst.2
      walk hWalk hOnCircuit hInner,rfl⟩

/-- Any of the three rounded units gives a physical switch for every
supporting return, with a certificate reconstructing the old field.
The selected unit misses both tiles including all return-bond endpoints. -/
theorem markedInterval_two_tile_switches {sites : Finset Vertex} (inside : Fin 3 → Finset Vertex) {ω : Config}
    (tileA tileB : Finset Vertex) (near : Vertex) (u : ℕ) (hu : 0 < u)
    (first last : Dart) (middle walk : List Dart)
    (hSites : ∀ i, inside i ⊆ sites)
    (hA : ∀ x ∈ tileA, ∀ y ∈ tileA, pointRadius x.toPoint y.toPoint ≤ 2*(u : ℝ))
    (hB : ∀ x ∈ tileB, ∀ y ∈ tileB, pointRadius x.toPoint y.toPoint ≤ 2*(u : ℝ))
    (hSpan : near.2 + 8*(16*(u : ℤ)) ≤ last.tail.2)
    (hFirst : first.tail ∈ tileA ∪ tileB ∧ first.head ∈ tileA ∪ tileB)
    (hLast : last.tail ∈ tileA ∪ tileB)
    (hFollow : TraceSegment.follows ω (first :: middle ++ [last]))
    (hConf : ∀ i, ∀ d ∈ first :: middle ++ [last], d.tail ∈ inside i ∧ d.head ∈ inside i)
    (hWalk : EdgeWalk near walk last.tail) (hOn : ∀ d ∈ walk, d ∈ first :: middle)
    (hInner : ∀ d ∈ walk, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2)
    (R : ∀ i : Fin 3, LowerGridReturns (inside i) ω near
      ((![1,4,16] : Fin 3 → ℕ) i * u)) :
    ∃ i : Fin 3, ∃ C : Finset sites, C.card = (R i).returns.card ∧
      ∀ x ∈ C, x.val ∉ tileA ∪ tileB ∧ ∃ p : Pairing, p ≠ ω x.val ∧
        (ω ∈ taggedArcCandidatesAtLine (inside i) (switch ω x.val p) first last ∨
         ω ∈ circuitCandidatesAtLine (inside i) (switch ω x.val p) first) := by
  let A := Vertex.toPoint '' (tileA : Set Vertex)
  let B := Vertex.toPoint '' (tileB : Set Vertex)
  obtain ⟨i,ha,hb⟩ := exists_roundedReturnBand_misses_tiles near A B (u := (u : ℝ))
    (by exact_mod_cast hu)
    (by rintro p ⟨x,hx,rfl⟩ q ⟨y,hy,rfl⟩; exact hA x hx y hy)
    (by rintro p ⟨x,hx,rfl⟩ q ⟨y,hy,rfl⟩; exact hB x hx y hy)
  let s := (![1,4,16] : Fin 3 → ℕ) i * u
  have he : (s : ℝ) = supportScale (u : ℝ) i := by
    fin_cases i <;> simp [s,supportScale]
  have hs : 0 < s := by fin_cases i <;> simp [s,hu]
  have hss : (s : ℤ) ≤ 16*(u : ℤ) := by
    fin_cases i <;> simp [s] <;> omega
  have hAvoid (a : (R i).returns) (d : Dart) (hd : d ∈ a.val.trace ω) :
      d.head ∉ tileA ∪ tileB := by
    intro h
    have hn : d.head.toPoint ∈ roundedReturnBand near (supportScale (u : ℝ) i) := by
      rw [← he]
      exact lowerTube_endpoint_radial near s hs d d.head (Or.inr rfl) ((R i).tube a d hd)
    rcases Finset.mem_union.mp h with h | h
    · exact Set.disjoint_left.mp ha (Set.mem_image_of_mem _ h) hn
    · exact Set.disjoint_left.mp hb (Set.mem_image_of_mem _ h) hn
  rcases (R i).markedInterval_supply hs first last middle walk (by omega) hFirst hLast
      hFollow (hConf i) hWalk hOn hInner hAvoid with ⟨S,hS⟩ | ⟨S,hS⟩
  · obtain ⟨C,hC,h⟩ := S.switches (hSites i)
    refine ⟨i,C,hC.trans hS,fun x hx ↦ ?_⟩
    obtain ⟨hm,p,hp,hi⟩ := h x hx
    exact ⟨hm,p,hp,Or.inl hi⟩
  · obtain ⟨C,hC,h⟩ := S.switches (hSites i)
    refine ⟨i,C,hC.trans hS,fun x hx ↦ ?_⟩
    obtain ⟨hm,p,hp,hi⟩ := h x hx
    exact ⟨hm,p,hp,Or.inr hi⟩

end Lorentz.Geometry
