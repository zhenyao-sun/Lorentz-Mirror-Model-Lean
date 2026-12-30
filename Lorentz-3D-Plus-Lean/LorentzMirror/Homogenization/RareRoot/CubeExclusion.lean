import LorentzMirror.Homogenization.RareRoot.NestedCharge
import LorentzMirror.Homogenization.RootCharging

open scoped BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Coordinates in the actual lattice cube of radius r about c. -/
def exclusionCubeSite (c : Site d) (r : ℕ) (x : Fin d → Fin (2*r+1)) : Site d :=
  fun i => c i - r + (x i : ℤ)

noncomputable def exclusionCubeMean (g : Site d → ℂ) (c : Site d) (r : ℕ) : ℂ :=
  (∑ x, g (exclusionCubeSite c r x)) / ((2*r+1 : ℕ) : ℂ)^d

noncomputable def exclusionCubeEnergy (g : Site d → ℂ) (c : Site d) (r : ℕ) : ℝ :=
  gridSquareCharge (fun x => g (exclusionCubeSite c r x))

/-- The chart comparison on actual possibly nonconcentric lattice cubes.
The cell distance hypothesis is precisely inclusion of the smaller cube. -/
theorem exclusionCubeMean_norm_sub_le (hd : 3 ≤ d) (g : Site d → ℂ)
    (c C : Site d) (r R ratio : ℕ) (hr : r ≤ R)
    (hcenter : cellWithin (R-r) c C) (hsize : 2*R+1 ≤ ratio*(2*r+1)) :
    ‖exclusionCubeMean g c r - exclusionCubeMean g C R‖ ≤
      (ratio : ℝ)^d * Real.sqrt ((d : ℝ) * exclusionCubeEnergy g C R / ((2*R+1 : ℕ) : ℝ)) := by
  let shift (i : Fin d) : ℤ := (c i - r) - (C i - R)
  let offset (i : Fin d) : ℕ := (shift i).toNat
  have h0 (i : Fin d) : 0 ≤ shift i := by
    have hi := (abs_le.mp (hcenter i)).1
    rw [Nat.cast_sub hr] at hi
    dsimp [shift]
    omega
  have hoff (i : Fin d) : offset i + (2*r+1) ≤ 2*R+1 := by
    have hi := (abs_le.mp (hcenter i)).2
    rw [Nat.cast_sub hr] at hi
    dsimp [offset, shift]
    omega
  have hchart (x : Fin d → Fin (2*r+1)) :
      exclusionCubeSite C R (gridSubchart offset hoff x) = exclusionCubeSite c r x := by
    funext i
    change C i - R + ((offset i + (x i).val : ℕ) : ℤ) = c i - r + (x i : ℤ)
    push_cast
    change C i - R + (((shift i).toNat : ℤ) + (x i : ℤ)) = _
    rw [Int.toNat_of_nonneg (h0 i)]
    dsimp [shift]
    omega
  have : NeZero (2*R+1) := ⟨by omega⟩
  simpa only [hchart, exclusionCubeMean, exclusionCubeEnergy] using
    grid_subchart_average_le_of_ratio hd (by omega : 0 < 2*r+1) ratio hsize offset hoff
      (fun x => g (exclusionCubeSite C R x))

theorem exclusionCubeMean_zero (g : Site d → ℂ) (q : Site d) :
    exclusionCubeMean g q 0 = g q := by
  classical
  have hsite (x : Fin d → Fin (2*0+1)) : exclusionCubeSite q 0 x = q := by
    funext i
    have hx : (x i).val = 0 := by have := (x i).isLt; omega
    simp [exclusionCubeSite]
  simp [exclusionCubeMean, hsite]

/-- Starting from a singleton amounts to a first comparison of width
one against width three. All succeeding doublings use the factor two. -/
theorem exclusionCubeMean_firstStep (hd : 3 ≤ d) (g : Site d → ℂ) (q : Site d) :
    ‖g q - exclusionCubeMean g q 1‖ ≤
      (3 : ℝ)^d * Real.sqrt ((d : ℝ) * exclusionCubeEnergy g q 1 / 3) := by
  rw [← exclusionCubeMean_zero g q]
  have he := exclusionCubeMean_norm_sub_le hd g q q 0 1 3 (by omega)
    (fun i => by simp) (by omega)
  norm_num at he ⊢
  exact he

theorem exclusionCubeMean_doubleStep (hd : 3 ≤ d) (g : Site d → ℂ) (q : Site d) (r : ℕ) :
    ‖exclusionCubeMean g q r - exclusionCubeMean g q (2*r)‖ ≤
      (2 : ℝ)^d * Real.sqrt ((d : ℝ) * exclusionCubeEnergy g q (2*r) / ((4*r+1 : ℕ) : ℝ)) := by
  have he := exclusionCubeMean_norm_sub_le hd g q q r (2*r) 2 (by omega)
    (fun i => by simp) (by omega)
  rw [show 2*(2*r)+1 = 4*r+1 by omega] at he
  exact he

/-- The same-center doubling bound summed on actual cubes. The uniform
energy cap can be the energy in a containing cube. -/
theorem exclusionCubeMean_dyadic_norm_sub_le (hd : 3 ≤ d)
    (g : Site d → ℂ) (q : Site d) (r n : ℕ) (hr : 0 < r) (E : ℝ) (hE : 0 ≤ E)
    (henergy : ∀ j < n, exclusionCubeEnergy g q (r*2^(j+1)) ≤ E) :
    ‖exclusionCubeMean g q (r*2^n) - exclusionCubeMean g q r‖ ≤
      (2 : ℝ)^d * Real.sqrt ((d : ℝ)*E/(r : ℝ)) / (1 - 3/4) := by
  let mean (j : ℕ) := exclusionCubeMean g q (r*2^j)
  have hstep (j : ℕ) (hj : j < n) :
      ‖mean (j+1) - mean j‖ ≤ (2:ℝ)^d * Real.sqrt ((d:ℝ)*E/(r:ℝ)) * (3/4)^j := by
    have he := exclusionCubeMean_doubleStep hd g q (r*2^j)
    rw [show 2*(r*2^j) = r*2^(j+1) by rw [pow_succ]; ac_rfl] at he
    rw [norm_sub_rev] at he
    refine he.trans ?_
    push_cast
    have hden : (r : ℝ) * 2^j ≤ 4 * ((r : ℝ) * 2^j) + 1 := by
      linarith [show (0 : ℝ) ≤ (r : ℝ) * 2^j by positivity]
    have hrp : 0 < (r:ℝ) := by exact_mod_cast hr
    have hroot :
        Real.sqrt ((d:ℝ) * exclusionCubeEnergy g q (r*2^(j+1)) /
          (4 * ((r:ℝ) * 2^j)+1)) ≤ Real.sqrt ((d:ℝ)*E/((r:ℝ)*2^j)) := by
      apply Real.sqrt_le_sqrt
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (henergy j hj) (by positivity))
        (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    calc
      _ ≤ (2:ℝ)^d * Real.sqrt ((d:ℝ)*E/((r:ℝ)*2^j)) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = (2:ℝ)^d * (Real.sqrt ((d:ℝ)*E/(r:ℝ)) * (Real.sqrt ((1:ℝ)/2))^j) := by
        have hrw : (d:ℝ)*E/((r:ℝ)*2^j) = ((d:ℝ)*E/(r:ℝ)) * (1/2)^j := by
          rw [div_pow, one_pow]
          ring
        have hpow (k : ℕ) : Real.sqrt (((1:ℝ)/2)^k) = (Real.sqrt ((1:ℝ)/2))^k := by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
        rw [hrw, Real.sqrt_mul (by positivity), hpow]
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        apply (Real.sqrt_le_left (by norm_num)).2
        norm_num
  have h := nestedMean_norm_le mean n _ (3/4) (by positivity) (by norm_num) (by norm_num) hstep
  simpa [mean] using h


/-- Actual cube edges carry their positive axis and their lattice tail. -/
def exclusionCubeEdgeName (q : Site d) (r : ℕ) :
    LorentzMirror.Moments.SpectralEdge d (2*r+1) ↪ Site d × Fin d where
  toFun e := (exclusionCubeSite q r e.2.val, e.1)
  inj' e f h := by
    have hh := congrArg Prod.snd h
    cases e with
    | mk i x =>
      cases f with
      | mk j y =>
        change i = j at hh
        subst j
        apply congrArg (Sigma.mk i)
        apply Subtype.ext
        funext k
        apply Fin.ext
        have hsite := congrFun (congrArg Prod.fst h) k
        change q k - (r:ℤ) + ((x.val k).val:ℤ) = q k - (r:ℤ) + ((y.val k).val:ℤ) at hsite
        omega

/-- Exact finite list of positive grid edges internal to the cube. -/
def exclusionCubeEdges (q : Site d) (r : ℕ) : Finset (Site d × Fin d) :=
  Finset.univ.map (exclusionCubeEdgeName q r)

theorem exclusionCubeEdgeName_head (q : Site d) (r : ℕ)
    (e : LorentzMirror.Moments.SpectralEdge d (2*r+1)) :
    exclusionCubeSite q r e.head =
      (exclusionCubeEdgeName q r e).1 + Port.displacement (e.1,true) := by
  funext i
  change exclusionCubeSite q r e.head i =
    exclusionCubeSite q r e.2.val i + Port.displacement (e.1,true) i
  by_cases hi : i = e.1
  · subst i
    simp [exclusionCubeSite, LorentzMirror.Moments.SpectralEdge.head, Port.displacement]
    ring
  · simp [exclusionCubeSite, LorentzMirror.Moments.SpectralEdge.head, Port.displacement, hi]

theorem exclusionCubeEnergy_eq_sum (g : Site d → ℂ) (q : Site d) (r : ℕ) :
    exclusionCubeEnergy g q r = ∑ e ∈ exclusionCubeEdges q r,
      ‖g (e.1 + Port.displacement (e.2,true)) - g e.1‖^2 := by
  rw [exclusionCubeEdges, Finset.sum_map]
  unfold exclusionCubeEnergy gridSquareCharge
  apply Finset.sum_congr rfl
  intro e _
  change ‖g (exclusionCubeSite q r e.head) - g (exclusionCubeSite q r e.2.val)‖^2 = _
  rw [exclusionCubeEdgeName_head]
  rfl

theorem exclusionCubeSite_within (q : Site d) (r : ℕ) (x : Fin d → Fin (2*r+1)) :
    cellWithin r (exclusionCubeSite q r x) q := by
  intro i
  rw [abs_le]
  have h : (x i).val < 2*r+1 := (x i).isLt
  dsimp [exclusionCubeSite]
  omega

/-- Two cube charge windows are edge-disjoint when their centers
are separated in the coarse sup metric. -/
theorem exclusionCubeEdges_disjoint (q q' : Site d) (r : ℕ)
    (hfar : ¬ cellWithin (2*r) q q') :
    Disjoint (exclusionCubeEdges q r) (exclusionCubeEdges q' r) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨x, _, hx⟩ := Finset.mem_map.mp he
  obtain ⟨y, _, hy⟩ := Finset.mem_map.mp he'
  have h₁ : cellWithin r e.1 q :=
    (congrArg Prod.fst hx) ▸ exclusionCubeSite_within q r x.2.val
  have h₂ : cellWithin r e.1 q' :=
    (congrArg Prod.fst hy) ▸ exclusionCubeSite_within q' r y.2.val
  exact hfar (by simpa [two_mul] using cellWithin_triangle (cellWithin_comm.mp h₁) h₂)

/-- Coarse sup radius of a cell, with value zero in dimension zero. -/
def exclusionCellRadius (q : Site d) : ℕ :=
  Finset.univ.sup (fun i => (q i).natAbs)

theorem exclusionCellRadius_le_add {q q' : Site d} {r : ℕ}
    (h : cellWithin r q q') : exclusionCellRadius q ≤ exclusionCellRadius q' + r := by
  apply Finset.sup_le
  intro i _
  have hδ : (q i - q' i).natAbs ≤ r := by
    exact_mod_cast (show (((q i - q' i).natAbs : ℕ) : ℤ) ≤ (r : ℤ) by
      simpa using h i)
  have hq' : (q' i).natAbs ≤ exclusionCellRadius q' :=
    Finset.le_sup (f := fun i => (q' i).natAbs) (Finset.mem_univ i)
  calc
    (q i).natAbs = (q' i + (q i-q' i)).natAbs := by
      rw [show q' i + (q i-q' i) = q i by omega]
    _ ≤ (q' i).natAbs + (q i-q' i).natAbs := Int.natAbs_add_le ..
    _ ≤ _ := Nat.add_le_add hq' hδ

/-- Annular separation is sufficient for disjoint actual grid energy. -/
theorem exclusionCubeEdges_disjoint_of_radial_separation (q q' : Site d) (r : ℕ)
    (h : exclusionCellRadius q + 2*r < exclusionCellRadius q') :
    Disjoint (exclusionCubeEdges q r) (exclusionCubeEdges q' r) :=
  exclusionCubeEdges_disjoint q q' r fun hnear =>
    (not_lt_of_ge (exclusionCellRadius_le_add (cellWithin_comm.mp hnear))) h

/-- An internal positive edge in a smaller cube remains the same
labelled grid edge in a containing cube. -/
theorem exclusionCubeEdges_subset {q Q : Site d} {r R : ℕ} (hr : r ≤ R)
    (hc : cellWithin (R-r) q Q) : exclusionCubeEdges q r ⊆ exclusionCubeEdges Q R := by
  let off (i : Fin d) : ℕ := ((q i - r) - (Q i - R)).toNat
  have ho (i : Fin d) : 0 ≤ (q i - r) - (Q i - R) := by
    have hh := (abs_le.mp (hc i)).1
    rw [Nat.cast_sub hr] at hh
    omega
  have hoff (i : Fin d) : off i + (2*r+1) ≤ 2*R+1 := by
    have hh := (abs_le.mp (hc i)).2
    rw [Nat.cast_sub hr] at hh
    dsimp [off]
    omega
  intro t ht
  obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp ht
  let x := gridSubchart off hoff e.2.val
  have hpos : (x e.1).val + 1 < 2*R+1 := by
    have he := e.2.property
    have hO := hoff e.1
    change off e.1 + (e.2.val e.1).val + 1 < _
    omega
  refine Finset.mem_map.mpr ⟨⟨e.1, x, hpos⟩, Finset.mem_univ _, ?_⟩
  change (exclusionCubeSite Q R x, e.1) = (exclusionCubeSite q r e.2.val, e.1)
  refine Prod.ext ?_ rfl
  funext i
  change Q i - R + ((off i + (e.2.val i).val : ℕ) : ℤ) =
    q i - r + (e.2.val i : ℤ)
  rw [Nat.cast_add]
  dsimp [off]
  rw [Int.toNat_of_nonneg (ho i)]
  omega

theorem exclusionCubeEnergy_mono (g : Site d → ℂ) {q Q : Site d} {r R : ℕ} (hr : r ≤ R)
    (hc : cellWithin (R-r) q Q) : exclusionCubeEnergy g q r ≤ exclusionCubeEnergy g Q R := by
  rw [exclusionCubeEnergy_eq_sum, exclusionCubeEnergy_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (exclusionCubeEdges_subset hr hc) (fun _ _ _ => sq_nonneg _)

/-- Uniform local means in (D_R) compared with the central mean in
(D_{2R}), along the dyadic radii used for packing. The packing width
is a power of two, so exact doublings suffice. -/
theorem exclusionCubeMean_local_norm_le (hd : 3 ≤ d) (g : Site d → ℂ) (q : Site d)
    (k : ℕ) (hq : cellWithin (2^(3*k)) q (0 : Site d)) :
    let R : ℕ := 2^(3*k)
    let ℓ : ℕ := 2^k
    let E := exclusionCubeEnergy g 0 (2*R)
    ‖exclusionCubeMean g q ℓ‖ ≤ ‖exclusionCubeMean g 0 (2*R)‖ +
      5 * (2 : ℝ)^d * Real.sqrt ((d : ℝ)*E/(ℓ : ℝ)) := by
  intro R ℓ E
  have hR : ℓ * 2^(2*k) = R := by
    dsimp [R, ℓ]
    rw [← pow_add, show k+2*k = 3*k by omega]
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hℓR : ℓ ≤ R := by
    rw [← hR]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcap (j : ℕ) (hj : j < 2*k) :
      exclusionCubeEnergy g q (ℓ*2^(j+1)) ≤ E := by
    have hle : ℓ*2^(j+1) ≤ R := by
      rw [← hR]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    apply exclusionCubeEnergy_mono g (show ℓ*2^(j+1) ≤ 2*R by omega)
    intro i
    exact (hq i).trans (by exact_mod_cast (show R ≤ 2*R - ℓ*2^(j+1) by omega))
  have h₁ := exclusionCubeMean_dyadic_norm_sub_le hd g q ℓ (2*k) hℓ E hE hcap
  rw [hR, norm_sub_rev] at h₁
  have h₂ := exclusionCubeMean_norm_sub_le hd g q 0 R (2*R) 2 (by omega)
    (by simpa only [show 2*R-R = R by omega] using hq) (by omega)
  have hden : (ℓ:ℝ) ≤ ((2*(2*R)+1 : ℕ) : ℝ) := by exact_mod_cast (show ℓ ≤ 2*(2*R)+1 by omega)
  have h₃ : ‖exclusionCubeMean g q R - exclusionCubeMean g 0 (2*R)‖ ≤
      (2:ℝ)^d * Real.sqrt ((d:ℝ)*E/(ℓ:ℝ)) :=
    h₂.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hℓ) hden))
      (by positivity))
  let near := exclusionCubeMean g q ℓ
  let mid := exclusionCubeMean g q R
  let far := exclusionCubeMean g 0 (2*R)
  have ht : ‖near‖ ≤ ‖near-mid‖ + ‖mid-far‖ + ‖far‖ := by
    have he : near = ((near-mid)+(mid-far))+far := by ring
    conv_lhs => rw [he]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  change ‖near‖ ≤ ‖far‖ + _
  change ‖near-mid‖ ≤ _ at h₁
  change ‖mid-far‖ ≤ _ at h₃
  have heq (x : ℝ) : x / (1 - 3/4) = 4*x := by ring
  rw [heq] at h₁
  linarith

/-- The entire singleton-to-cube mean comparison is bounded by the
energy in the final cube, uniformly in its dyadic radius. -/
theorem exclusionCubeMean_center_norm_sub_le (hd : 3 ≤ d)
    (g : Site d → ℂ) (q : Site d) (k : ℕ) :
    ‖g q - exclusionCubeMean g q (2^k)‖ ≤
      ((3:ℝ)^d + 4*(2:ℝ)^d) * Real.sqrt ((d:ℝ) * exclusionCubeEnergy g q (2^k)) := by
  let E := exclusionCubeEnergy g q (2^k)
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcap : ∀ s ≤ 2^k, exclusionCubeEnergy g q s ≤ E := fun s hs =>
    exclusionCubeEnergy_mono g hs (fun i => by simp)
  have h₁ := exclusionCubeMean_firstStep hd g q
  have hb₁ : ‖g q - exclusionCubeMean g q 1‖ ≤ (3:ℝ)^d * Real.sqrt ((d:ℝ)*E) := by
    refine h₁.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    have he := hcap 1 (Nat.succ_le_of_lt (by positivity))
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
    have h := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ d by positivity)
    linarith [show 0 ≤ (d:ℝ)*E by positivity]
  have h₂ := exclusionCubeMean_dyadic_norm_sub_le hd g q 1 k (by decide) E hE
    (fun j hj => hcap _ (by simpa using
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show j+1 ≤ k by omega))))
  simp only [one_mul, Nat.cast_one, div_one, norm_sub_rev] at h₂
  have heq (x : ℝ) : x / (1 - 3/4) = 4*x := by ring
  rw [heq] at h₂
  have he : g q - exclusionCubeMean g q (2^k) =
      (g q - exclusionCubeMean g q 1) +
      (exclusionCubeMean g q 1 - exclusionCubeMean g q (2^k)) := by ring
  rw [he, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hb₁ (by simpa only [mul_assoc] using h₂))

/-- The actual local cube grid charge and one core slot gap suffice
for the positive lower bound used in the disjoint annular packing. -/
theorem exclusionCubeEnergy_lower_of_high_core (hd : 3 ≤ d)
    (g : Site d → ℂ) (q : Site d) (k : ℕ) (core : ℂ) (a : ℝ)
    (ha : 0 < a) (hcore : a < ‖core‖)
    (hmean : ‖exclusionCubeMean g q (2^k)‖ ≤ a/2) :
    let C := ((3:ℝ)^d + 4*(2:ℝ)^d) * Real.sqrt d
    a^2 / (4 * (C+1)^2) ≤ exclusionCubeEnergy g q (2^k) + ‖core - g q‖^2 := by
  intro C
  have hg : 0 ≤ exclusionCubeEnergy g q (2^k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let E := exclusionCubeEnergy g q (2^k) + ‖core - g q‖^2
  have hge : exclusionCubeEnergy g q (2^k) ≤ E := le_add_of_nonneg_right (sq_nonneg _)
  have hb := exclusionCubeMean_center_norm_sub_le hd g q k
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ d), ← mul_assoc] at hb
  exact charge_lower_of_high_core core (g q) (exclusionCubeMean g q (2^k)) a C E ha
    (by dsimp [C]; positivity) (hg.trans hge) hcore hmean
    (hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hge) (by positivity)))
    (le_add_of_nonneg_left hg)

end LorentzMirror.Homogenization
