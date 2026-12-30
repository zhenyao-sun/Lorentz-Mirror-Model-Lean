module

public import Lorentz.LatticeElongation
public import Lorentz.SeedMeans

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery

/-- Orthogonal coordinates in a frame directed from a pair of diameter points. -/
noncomputable def diameterFrame (p q : Point) : SeedData :=
  (((q.1 - p.1) / euclideanDistance p q, (q.2 - p.2) / euclideanDistance p q),
    (0, 0), (0, 0))

theorem euclideanDistance_sq (p q : Point) :
    euclideanDistance p q ^ 2 = (p.1 - q.1)^2 + (p.2 - q.2)^2 := by
  rw [euclideanDistance, Real.sq_sqrt (by positivity)]

theorem euclideanDistance_comm (p q : Point) : euclideanDistance p q = euclideanDistance q p := by
  unfold euclideanDistance
  congr 1
  ring

theorem diameterFrame_unit {p q : Point} (hd : 0 < euclideanDistance p q) :
    (diameterFrame p q).1.1 ^ 2 + (diameterFrame p q).1.2 ^ 2 = 1 := by
  dsimp [diameterFrame]
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
  rw [euclideanDistance_sq]
  ring

theorem seedFrame_sqDist (a : SeedData) (hu : a.1.1 ^ 2 + a.1.2 ^ 2 = 1) (p : Point) :
    seedLong a p ^ 2 + seedShort a p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  calc
    _ = (a.1.1 ^ 2 + a.1.2 ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
      unfold seedLong seedShort
      ring
    _ = _ := by rw [hu, one_mul]

/-- A value in the box has both projections in the compact parameter range. -/
theorem seedFrame_projection_bounds (a : SeedData) (hu : a.1.1 ^ 2 + a.1.2 ^ 2 = 1)
    (p : Point) (hx : |p.1| ≤ 8) (hy : |p.2| ≤ 8) :
    |seedLong a p| ≤ 16 ∧ |seedShort a p| ≤ 16 := by
  have ha : |a.1.1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a.1.2]) zero_le_one
  have hb : |a.1.2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a.1.1]) zero_le_one
  constructor
  · unfold seedLong
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul ha hx (abs_nonneg _) zero_le_one
    have h₂ := mul_le_mul hb hy (abs_nonneg _) zero_le_one
    linarith
  · unfold seedShort
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul]
    have h₁ := mul_le_mul hb hx (abs_nonneg _) zero_le_one
    have h₂ := mul_le_mul ha hy (abs_nonneg _) zero_le_one
    linarith

/-- The normalized orthogonal profile of any point within the diameter of both
chosen endpoints lies in the unit lens. -/
theorem diameterFrame_inUnitLens {p q z : Point} (hd : 0 < euclideanDistance p q)
    (hp : euclideanDistance p z ≤ euclideanDistance p q)
    (hq : euclideanDistance q z ≤ euclideanDistance p q) :
    let a := diameterFrame p q
    let w : Point := ((z.1 - p.1) / euclideanDistance p q, (z.2 - p.2) / euclideanDistance p q)
    InUnitLens (seedLong a w) (seedShort a w) := by
  let a := diameterFrame p q
  let d := euclideanDistance p q
  let w : Point := ((z.1 - p.1) / d, (z.2 - p.2) / d)
  let v : Point := ((z.1 - q.1) / d, (z.2 - q.2) / d)
  have hu : a.1.1 ^ 2 + a.1.2 ^ 2 = 1 := diameterFrame_unit hd
  have hL : seedLong a w - 1 = seedLong a v := by
    calc
      seedLong a w - 1 = seedLong a w - (a.1.1 ^ 2 + a.1.2 ^ 2) := by rw [hu]
      _ = seedLong a v := by
        dsimp [seedLong, a, diameterFrame, w, v, d]
        ring
  have hS : seedShort a w = seedShort a v := by
    dsimp [seedShort, a, diameterFrame, w, v, d]
    ring
  have hP : w.1 ^ 2 + w.2 ^ 2 ≤ 1 := by
    dsimp [w, d]
    rw [div_pow, div_pow, ← add_div, div_le_one (by positivity), euclideanDistance_sq]
    have hs : euclideanDistance p z ^ 2 ≤ euclideanDistance p q ^ 2 := by
      gcongr
      exact Real.sqrt_nonneg _
    simp only [euclideanDistance_sq] at hs
    nlinarith only [hs]
  have hQ : v.1 ^ 2 + v.2 ^ 2 ≤ 1 := by
    dsimp [v, d]
    rw [div_pow, div_pow, ← add_div, div_le_one (by positivity), euclideanDistance_sq]
    have hs : euclideanDistance q z ^ 2 ≤ euclideanDistance p q ^ 2 := by
      gcongr
      exact Real.sqrt_nonneg _
    simp only [euclideanDistance_sq] at hs
    nlinarith only [hs]
  change InUnitLens (seedLong a w) (seedShort a w)
  exact ⟨(seedFrame_sqDist a hu w).trans_le hP, by
    rw [hL, hS, seedFrame_sqDist a hu]
    exact hQ⟩

/-- Build the concrete template witness from two attained long projections and
two transverse extrema. -/
theorem latticeSeedWitness_of_projection (δ : ℝ) (W : Finset Vertex) (origin : Point) (mesh : ℝ)
    (ω : Config) (e : Dart) (l : List Dart) (a : SeedData)
    (hhead : l.head? = some e) (hf : TraceSegment.follows ω l)
    (hu : a.1.1 ^ 2 + a.1.2 ^ 2 = 1) (hwidth : (1 / 2 : ℝ) ≤ seedWidth a)
    (hheight : 0 ≤ seedHeight a) (haspect : (1 + δ) * seedHeight a ≤ seedWidth a)
    (hstart : seedLong a (seedLatticePoint origin mesh e.tail) = a.2.1.1)
    (hend : seedLong a (seedLatticePoint origin mesh ((successor ω)^[l.length] e).tail) = a.2.1.2)
    (hlow : ∃ j ≤ l.length,
      seedShort a (seedLatticePoint origin mesh ((successor ω)^[j] e).tail) = a.2.2.1)
    (hhigh : ∃ j ≤ l.length,
      seedShort a (seedLatticePoint origin mesh ((successor ω)^[j] e).tail) = a.2.2.2)
    (hloc : ∀ i ≤ l.length, let v := ((successor ω)^[i] e).tail
      let p := seedLatticePoint origin mesh v
      v ∈ W ∧ |p.1| ≤ 8 ∧ |p.2| ≤ 8 ∧ a.2.2.1 ≤ seedShort a p ∧ seedShort a p ≤ a.2.2.2) :
    LatticeSeedWitness δ W origin mesh ω l := by
  have hproj (i : ℕ) (hi : i ≤ l.length) :=
    seedFrame_projection_bounds a hu _ (hloc i hi).2.1 (hloc i hi).2.2.1
  have hd₁ : |a.1.1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a.1.2]) zero_le_one
  have hd₂ : |a.1.2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a.1.1]) zero_le_one
  have hlo : |a.2.1.1| ≤ 16 := by
    simpa only [iterate_zero_apply, hstart] using (hproj 0 (Nat.zero_le _)).1
  have hhi : |a.2.1.2| ≤ 16 := by simpa only [hend] using (hproj l.length le_rfl).1
  obtain ⟨i, hi, hlo'⟩ := hlow
  obtain ⟨j, hj, hhi'⟩ := hhigh
  have hslo : |a.2.2.1| ≤ 16 := by simpa only [hlo'] using (hproj i hi).2
  have hshi : |a.2.2.2| ≤ 16 := by simpa only [hhi'] using (hproj j hj).2
  have ha : a ∈ seedDomain δ := by
    refine ⟨⟨?_, ?_⟩, hu, hwidth, hheight, haspect⟩
    · exact ⟨⟨(abs_le.mp hd₁).1, (abs_le.mp hd₂).1⟩,
        ⟨(abs_le.mp hlo).1, (abs_le.mp hhi).1⟩, (abs_le.mp hslo).1, (abs_le.mp hshi).1⟩
    · exact ⟨⟨(abs_le.mp hd₁).2, (abs_le.mp hd₂).2⟩,
        ⟨(abs_le.mp hlo).2, (abs_le.mp hhi).2⟩, (abs_le.mp hslo).2, (abs_le.mp hshi).2⟩
  exact ⟨e, ⟨a, ha⟩, hhead, hf, hloc, hstart, hend⟩


/-- Trim to a chronological interval whose endpoint projections have the
required separation. The actual transverse extrema are attained at vertices. -/
theorem latticeSeedWitness_dartInterval (δ : ℝ) (hδ : 0 ≤ δ) (W : Finset Vertex)
    (origin : Point) (mesh : ℝ) (ω : Config) (e : Dart) (l : List Dart) (a : SeedData)
    (hhead : l.head? = some e) (hf : TraceSegment.follows ω l)
    (hu : a.1.1 ^ 2 + a.1.2 ^ 2 = 1) {i j : ℕ} (hij : i < j) (hj : j ≤ l.length)
    (hloc : ∀ k ≤ l.length, let v := ((successor ω)^[k] e).tail
      let p := seedLatticePoint origin mesh v
      v ∈ W ∧ |p.1| ≤ 8 ∧ |p.2| ≤ 8)
    (lo hi : ℝ)
    (hshort : ∀ k, i ≤ k → k ≤ j →
      lo ≤ seedShort a (seedLatticePoint origin mesh ((successor ω)^[k] e).tail) ∧
      seedShort a (seedLatticePoint origin mesh ((successor ω)^[k] e).tail) ≤ hi)
    (hwidth : (1 / 2 : ℝ) ≤
      seedLong a (seedLatticePoint origin mesh ((successor ω)^[j] e).tail) -
      seedLong a (seedLatticePoint origin mesh ((successor ω)^[i] e).tail))
    (haspect : (1 + δ) * (hi - lo) ≤
      seedLong a (seedLatticePoint origin mesh ((successor ω)^[j] e).tail) -
      seedLong a (seedLatticePoint origin mesh ((successor ω)^[i] e).tail)) :
    LatticeSeedWitness δ W origin mesh ω (dartInterval l i j) := by
  let d := (successor ω)^[i] e
  let L := dartInterval l i j
  have hlen : L.length = j - i := dartInterval_length _ hj
  let point (k : ℕ) := seedLatticePoint origin mesh ((successor ω)^[k] d).tail
  let y (k : ℕ) := seedShort a (point k)
  let E := indexExtrema y L.length
  let b : SeedData := (a.1, (seedLong a (point 0), seedLong a (point L.length)), (y E.low, y E.high))
  have hpoint (k : ℕ) :
      point k = seedLatticePoint origin mesh ((successor ω)^[k + i] e).tail := by
    rw [iterate_add_apply]
  have hent : point 0 = seedLatticePoint origin mesh ((successor ω)^[i] e).tail := by
    rw [hpoint, Nat.zero_add]
  have hend : point L.length = seedLatticePoint origin mesh ((successor ω)^[j] e).tail := by
    rw [hpoint, hlen, Nat.sub_add_cancel hij.le]
  refine latticeSeedWitness_of_projection δ W origin mesh ω d L b
    (dartInterval_head?_eq ω e l hhead hf hij hj) (follows_dartInterval ω hf i j)
    hu ?_ ?_ ?_ ?_ ?_ ⟨E.low, E.low_le, rfl⟩ ⟨E.high, E.high_le, rfl⟩ ?_
  · change (1 / 2 : ℝ) ≤ seedLong a (point L.length) - seedLong a (point 0)
    rwa [hend, hent]
  · exact sub_nonneg.mpr (E.isLow E.high E.high_le)
  · have hlo := (hshort (E.low + i) (by omega) (by have := E.low_le; omega)).1
    have hhi := (hshort (E.high + i) (by omega) (by have := E.high_le; omega)).2
    rw [← hpoint] at hlo hhi
    have hmono : (1 + δ) * (y E.high - y E.low) ≤ (1 + δ) * (hi - lo) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hhi hlo) (by positivity)
    change _ ≤ seedLong a (point L.length) - seedLong a (point 0)
    rw [hend, hent]
    exact hmono.trans haspect
  · rfl
  · rfl
  · intro k hk
    have hloc' := hloc (k + i) (by omega)
    have he : ((successor ω)^[k] d).tail = ((successor ω)^[k + i] e).tail :=
      congrArg Dart.tail (iterate_add_apply (successor ω) k i e).symm
    refine ⟨he ▸ hloc'.1, ?_, ?_, E.isLow k hk, E.isHigh k hk⟩
    · change |(point k).1| ≤ 8
      rw [hpoint]
      exact hloc'.2.1
    · change |(point k).2| ≤ 8
      rw [hpoint]
      exact hloc'.2.2


/-- An interval whose endpoints realize its diameter either contains an
actual lattice seed witness, or has many ordered whole-dart intervals with
endpoint separation larger than a sixteenth of that diameter. -/
theorem seed_or_many_diameter_intervals (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000)
    (m : ℕ) (hcount : 999 / 1000 + 4 * (m : ℝ) * δ ≤ 1)
    (W : Finset Vertex) (origin : Point) (mesh : ℝ) (hmesh : 0 < mesh)
    (ω : Config) (e : Dart) (l : List Dart) (hhead : l.head? = some e)
    (hf : TraceSegment.follows ω l)
    (hloc : ∀ i ≤ l.length, let v := ((successor ω)^[i] e).tail
      let p := seedLatticePoint origin mesh v
      v ∈ W ∧ |p.1| ≤ 8 ∧ |p.2| ≤ 8)
    (hD : let D := euclideanDistance (Vertex.toPoint e.tail) (Vertex.toPoint ((successor ω)^[l.length] e).tail)
      0 < D ∧ (3/4 : ℝ) ≤ mesh * D ∧ 1 / D ≤ δ)
    (hdiam : ∀ i ≤ l.length,
      let p := Vertex.toPoint e.tail
      let q := Vertex.toPoint ((successor ω)^[l.length] e).tail
      let z := Vertex.toPoint ((successor ω)^[i] e).tail
      euclideanDistance p z ≤ euclideanDistance p q ∧
      euclideanDistance q z ≤ euclideanDistance p q) :
    (∃ i j, i < j ∧ j ≤ l.length ∧
      LatticeSeedWitness δ W origin mesh ω (dartInterval l i j)) ∨
    ∃ (hit : Fin (m + 1) → ℕ) (last : Fin m → ℕ), StrictMono hit ∧
      (∀ i, hit i ≤ l.length) ∧
      ∀ i : Fin m, hit i.castSucc < last i ∧ last i ≤ hit i.succ ∧
        euclideanDistance (Vertex.toPoint e.tail)
          (Vertex.toPoint ((successor ω)^[l.length] e).tail) / 16 <
          euclideanDistance (Vertex.toPoint ((successor ω)^[hit i.castSucc] e).tail)
            (Vertex.toPoint ((successor ω)^[last i] e).tail) := by
  let v (i : ℕ) := ((successor ω)^[i] e).tail
  let z (i : ℕ) := Vertex.toPoint (v i)
  let p := z 0
  let q := z l.length
  let d := euclideanDistance p q
  let a := diameterFrame p q
  let P (i : ℕ) := seedLatticePoint p (1 / d) (v i)
  let Q (i : ℕ) := seedLatticePoint origin mesh (v i)
  let x (i : ℕ) := seedLong a (P i)
  let y (i : ℕ) := seedShort a (P i)
  let c := mesh * d
  have hd : 0 < d := hD.1
  have hc : (3/4 : ℝ) ≤ c := hD.2.1
  have hc₀ : 0 ≤ c := (mul_pos hmesh hd).le
  have hu : a.1.1 ^ 2 + a.1.2 ^ 2 = 1 := diameterFrame_unit hd
  have hP' (i : ℕ) : P i = (((z i).1 - p.1) / d, ((z i).2 - p.2) / d) := by
    dsimp [P, seedLatticePoint, z, Vertex.toPoint]
    simp only [div_eq_mul_inv, one_mul, mul_comm]
  have hx₀ : x 0 = 0 := by rw [show x 0 = seedLong a (P 0) from rfl, hP']; simp [seedLong, p]
  have hx₁ : x l.length = 1 := by
    rw [show x l.length = seedLong a (P l.length) from rfl, hP']
    change a.1.1 * a.1.1 + a.1.2 * a.1.2 = 1
    simpa only [pow_two] using hu
  have hlens (i : ℕ) (hi : i ≤ l.length) : InUnitLens (x i) (y i) := by
    change InUnitLens (seedLong a (P i)) (seedShort a (P i))
    rw [hP']
    exact diameterFrame_inUnitLens hd (hdiam i hi).1 (hdiam i hi).2
  have hstep (i : ℕ) : x (i+1) ≤ x i + 1 / d := by
    simp only [x, P, v, iterate_succ_apply', successor_tail]
    exact seedLong_step a hu p (1/d) (by positivity) _
  have hrel (i : ℕ) :
      seedLong a (Q i) = seedLong a (Q 0) + c * x i ∧
      seedShort a (Q i) = seedShort a (Q 0) + c * y i := by
    simp only [x, y, hP']
    dsimp [seedLong, seedShort, Q, z, p, c, seedLatticePoint, Vertex.toPoint]
    constructor <;> field_simp [hd.ne'] <;> ring
  rcases lattice_elongated_or_disjoint_vertical_pieces x y l.length hx₀ hx₁ hlens δ
    (1/d) hδ hδ' (by positivity) hD.2.2 hstep m hcount with hgood | ⟨hit, last, hmono, hn, hp⟩
  · obtain ⟨t, ht, E, hxt, hxmax, hel⟩ := hgood
    have ht₀ : 0 < t := by
      by_contra! h
      have he : t = 0 := by omega
      rw [he, hx₀] at hxt
      linarith
    have hwidth : (1/2 : ℝ) ≤ c * x t := by
      have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ x t by linarith)
      linarith
    rcases hel with hor | ver
    · refine Or.inl ⟨0, t, ht₀, ht, ?_⟩
      refine latticeSeedWitness_dartInterval δ hδ.le W origin mesh ω e l a
        hhead hf hu ht₀ ht hloc
        (seedShort a (Q 0) + c * y E.low) (seedShort a (Q 0) + c * y E.high) ?_ ?_ ?_
      · intro k _ hk
        change _ ≤ seedShort a (Q k) ∧ seedShort a (Q k) ≤ _
        rw [(hrel k).2]
        exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left (E.isLow k hk) hc₀) _,
          add_le_add_right (mul_le_mul_of_nonneg_left (E.isHigh k hk) hc₀) _⟩
      · change _ ≤ seedLong a (Q t) - seedLong a (Q 0)
        rw [(hrel t).1]
        linarith
      · change _ ≤ seedLong a (Q t) - seedLong a (Q 0)
        rw [(hrel t).1]
        nlinarith only [mul_le_mul_of_nonneg_left hor.le hc₀]
    · have hsep : 0 < y E.high - y E.low := by
        exact (mul_pos (by linarith) (by linarith : 0 < x t)).trans ver
      have hwide : (1/2 : ℝ) ≤ c * (y E.high - y E.low) := by
        have h := mul_le_mul_of_nonneg_left ver.le hc₀
        have h' := mul_nonneg hδ.le (mul_nonneg hc₀ (show 0 ≤ x t by linarith))
        nlinarith only [h, h', hwidth]
      have hasp := mul_le_mul_of_nonneg_left ver.le hc₀
      have hX (k : ℕ) (hk : k ≤ t) :
          seedLong a (Q 0) ≤ seedLong a (Q k) ∧ seedLong a (Q k) ≤ seedLong a (Q t) := by
        rw [(hrel k).1, (hrel t).1]
        have hx := (unitLens_x_bounds (hlens k (hk.trans ht))).1
        exact ⟨le_add_of_nonneg_right (mul_nonneg hc₀ hx),
          add_le_add_right (mul_le_mul_of_nonneg_left (hxmax k hk) hc₀) _⟩
      have hne : E.low ≠ E.high := by
        intro he
        rw [he, sub_self] at hsep
        exact lt_irrefl _ hsep
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · let b : SeedData := ((-a.1.2, a.1.1), (0, 0), (0, 0))
        have hb₁ (r : Point) : seedLong b r = seedShort a r := rfl
        have hb₂ (r : Point) : seedShort b r = -seedLong a r := by
          dsimp [b, seedLong, seedShort]; ring
        refine Or.inl ⟨E.low, E.high, hlt, E.high_le.trans ht, ?_⟩
        refine latticeSeedWitness_dartInterval δ hδ.le W origin mesh ω e l b
          hhead hf (by dsimp [b]; nlinarith only [hu]) hlt (E.high_le.trans ht) hloc
          (-seedLong a (Q t)) (-seedLong a (Q 0)) ?_ ?_ ?_
        · intro k _ hk
          change _ ≤ seedShort b (Q k) ∧ seedShort b (Q k) ≤ _
          rw [hb₂]
          exact ⟨neg_le_neg (hX k (hk.trans E.high_le)).2,
            neg_le_neg (hX k (hk.trans E.high_le)).1⟩
        · change _ ≤ seedLong b (Q E.high) - seedLong b (Q E.low)
          rw [hb₁, hb₁, (hrel E.high).2, (hrel E.low).2]
          nlinarith only [hwide]
        · change _ ≤ seedLong b (Q E.high) - seedLong b (Q E.low)
          rw [hb₁, hb₁, (hrel E.high).2, (hrel E.low).2, (hrel t).1]
          nlinarith only [hasp]
      · let b : SeedData := ((a.1.2, -a.1.1), (0, 0), (0, 0))
        have hb₁ (r : Point) : seedLong b r = -seedShort a r := by
          dsimp [b, seedLong, seedShort]; ring
        have hb₂ (r : Point) : seedShort b r = seedLong a r := by
          dsimp [b, seedLong, seedShort]; ring
        refine Or.inl ⟨E.high, E.low, hlt, E.low_le.trans ht, ?_⟩
        refine latticeSeedWitness_dartInterval δ hδ.le W origin mesh ω e l b
          hhead hf (by dsimp [b]; nlinarith only [hu]) hlt (E.low_le.trans ht) hloc
          (seedLong a (Q 0)) (seedLong a (Q t)) ?_ ?_ ?_
        · intro k _ hk
          change _ ≤ seedShort b (Q k) ∧ seedShort b (Q k) ≤ _
          rw [hb₂]
          exact hX k (hk.trans E.low_le)
        · change _ ≤ seedLong b (Q E.low) - seedLong b (Q E.high)
          rw [hb₁, hb₁, (hrel E.high).2, (hrel E.low).2]
          nlinarith only [hwide]
        · change _ ≤ seedLong b (Q E.low) - seedLong b (Q E.high)
          rw [hb₁, hb₁, (hrel E.high).2, (hrel E.low).2, (hrel t).1]
          nlinarith only [hasp]
  · refine Or.inr ⟨hit, last, hmono, hn, fun i ↦ ⟨(hp i).1, (hp i).2.1, ?_⟩⟩
    let j := hit i.castSucc
    let k := last i
    let s : Point := ((z k).1 - (z j).1, (z k).2 - (z j).2)
    have hs : seedShort a s = d * (y k - y j) := by
      simp only [y, hP']
      dsimp [s, seedShort]
      field_simp [hd.ne']
      ring
    have hs₂ : |seedShort a s| ≤ euclideanDistance (z j) (z k) := by
      apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      change seedShort a s ^ 2 ≤ euclideanDistance (z j) (z k) ^ 2
      rw [euclideanDistance_sq]
      have hnorm := seedFrame_sqDist a hu s
      dsimp [s] at hnorm
      nlinarith only [hnorm, sq_nonneg (seedLong a s)]
    rw [hs, abs_mul, abs_of_pos hd] at hs₂
    have hk := mul_lt_mul_of_pos_left (hp i).2.2 hd
    change d / 16 < euclideanDistance (z j) (z k)
    exact (by linarith only [hk] : d / 16 < d * |y k - y j|).trans_le hs₂

end Lorentz.Geometry
