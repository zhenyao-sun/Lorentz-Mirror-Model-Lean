import LorentzMirror.Homogenization.GridRootCoupling
import LorentzMirror.Homogenization.RetainedRootStability
import LorentzMirror.Escape.Retention.PhysicalTileHierarchy

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

variable {b d : ℕ}

def tileOrigin (digits : Fin d → ℕ → Fin b) (m n : ℕ) : Site d :=
  fun j => ((digitAmbientRoot digits n j).val : ℤ) / ((b : ℤ) ^ m)

private def digitAt (digits : Fin d → ℕ → Fin b) (m : ℕ) : Site d :=
  fun j => (digits j m).val

/-- Parent on the common rooted grid. Its displacement is the next
phase digit, which is shared by every box containing the two levels. -/
def alignedTileParent (digits : Fin d → ℕ → Fin b) (m : ℕ) (x : Site d) : Site d :=
  tileParent b (x + digitAt digits m)

noncomputable def alignedTileChildren (digits : Fin d → ℕ → Fin b) (m : ℕ) (x : Site d) :
    Finset (Site d) :=
  (physicalChildren b x).image fun y => y - digitAt digits m

theorem mem_alignedTileChildren (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    (m : ℕ) (x y : Site d) :
    y ∈ alignedTileChildren digits m x ↔ alignedTileParent digits m y = x := by
  rw [alignedTileChildren, Finset.mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa [alignedTileParent] using (mem_physicalChildren hb x z).mp hz
  · intro he
    exact ⟨y + digitAt digits m, (mem_physicalChildren hb x _).mpr he, add_sub_cancel_right _ _⟩

private theorem tileOrigin_succ (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    {m n : ℕ} (h : m < n) :
    tileOrigin digits m n = digitAt digits m + b • tileOrigin digits (m+1) n := by
  funext j
  let X : ℤ := (digitAmbientRoot digits n j).val
  let r : ℤ := (digitAmbientRoot digits m j).val
  let η : ℤ := (digits j m).val
  let D : ℤ := (b : ℤ)^m
  let S : ℤ := (b : ℤ)^(m+1)
  have hD : 0 < D := pow_pos (by exact_mod_cast hb) _
  have hm : X % S = ((digitAmbientRoot digits (m+1) j).val : ℤ) := by
    dsimp [X,S]
    exact_mod_cast digitAmbientRoot_mod digits (Nat.succ_le_of_lt h) j
  have hr : (0 : ℤ) ≤ r ∧ r < D :=
    ⟨by dsimp [r]; positivity,by dsimp [r,D]; exact_mod_cast (digitAmbientRoot digits m j).isLt⟩
  have hS : S = D * (b : ℤ) := pow_succ _ _
  have hx : X = r + (η + (b : ℤ) * (X / S)) * D := by
    calc
      X = X % S + S * (X / S) := (Int.emod_add_mul_ediv X S).symm
      _ = _ := by rw [hm,digitAmbientRoot_succ,hS]; push_cast; dsimp [r,η,D]; ring
  change X / D = η + (b : ℤ) * (X / S)
  conv_lhs => rw [hx]
  rw [Int.add_mul_ediv_right _ _ hD.ne', Int.ediv_eq_zero_of_lt hr.1 hr.2, zero_add]

/-- The actual finite parent is the common parent translated by its
level's finite root index. -/
theorem tileParent_aligned (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    {m n : ℕ} (h : m < n) (x : Site d) :
    tileParent b (x + tileOrigin digits m n) =
      alignedTileParent digits m x + tileOrigin digits (m+1) n := by
  have hbz : (0 : ℤ) < b := by exact_mod_cast hb
  rw [tileOrigin_succ hb digits h]
  funext j
  change ((x j + ((digits j m).val + (b : ℤ) * tileOrigin digits (m+1) n j)) / b) =
    (x j + (digits j m).val) / b + tileOrigin digits (m+1) n j
  rw [← add_assoc, mul_comm (b : ℤ), Int.add_mul_ediv_right _ _ hbz.ne']

/-- Read the ancestors of a base cell in the common rooted grid. -/
def alignedAncestor (digits : Fin d → ℕ → Fin b) (q : Site d) : ℕ → Site d
  | 0 => q
  | m+1 => alignedTileParent digits m (alignedAncestor digits q m)

def physicalAncestor (b : ℕ) (q : Site d) (m : ℕ) : Site d :=
  (tileParent b)^[m] q

private theorem physicalAncestor_parent (b : ℕ) (q : Site d) (m : ℕ) :
    physicalAncestor b (tileParent b q) m = physicalAncestor b q (m+1) :=
  (Function.iterate_succ_apply (tileParent b) m q).symm

theorem physicalAncestor_succ (b : ℕ) (q : Site d) (m : ℕ) :
    physicalAncestor b q (m+1) = tileParent b (physicalAncestor b q m) :=
  Function.iterate_succ_apply' (tileParent b) m q

theorem physicalTileFrontier_mem_ancestors (hb : 0 < b) (base : Site d → Prop)
    (roots : Finset (Site d)) (h k : ℕ) (hk : k ≤ h) (q : Site d) :
    q ∈ physicalTileFrontier b h base (roots.filter (physicalTileGood b base h)) k ↔
      physicalAncestor b q k ∈ roots ∧
        ∀ j ≤ k, physicalTileGood b base (h-k+j) (physicalAncestor b q j) := by
  induction k generalizing q with
  | zero =>
    simp [physicalTileFrontier, physicalAncestor]
  | succ k ih =>
    rw [physicalTileFrontier, mem_retainedTileChildren hb, ih (by omega), physicalAncestor_parent]
    change (_ ∧ (_ → _)) ↔ _
    have hk' : k < h := by omega
    simp only [hk', true_implies]
    constructor
    · rintro ⟨⟨hr,ha⟩,hq⟩
      refine ⟨hr,?_⟩
      rintro (_ | j) hj
      · simpa [physicalAncestor] using hq
      · have he : h-k+j = h-(k+1)+(j+1) := by omega
        simpa only [he, physicalAncestor_parent] using ha j (by omega)
    · rintro ⟨hr,ha⟩
      refine ⟨⟨hr,fun j hj => ?_⟩,?_⟩
      · have he : h-k+j = h-(k+1)+(j+1) := by omega
        simpa only [he, physicalAncestor_parent] using ha (j+1) (by omega)
      · simpa [physicalAncestor] using ha 0 (Nat.zero_le _)

theorem physicalAncestor_eq_div (b : ℕ) (q : Site d) (m : ℕ) (j : Fin d) :
    physicalAncestor b q m j = q j / (b : ℤ)^m := by
  induction m with
  | zero => simp [physicalAncestor]
  | succ m ih =>
    rw [physicalAncestor_succ]
    change physicalAncestor b q m j / b = q j / (b : ℤ)^(m+1)
    rw [ih, pow_succ, Int.ediv_ediv_of_nonneg (by positivity)]

theorem physicalAncestor_aligned (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    (q : Site d) {m n : ℕ} (h : m ≤ n) :
    physicalAncestor b (q + tileOrigin digits 0 n) m =
      alignedAncestor digits q m + tileOrigin digits m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [physicalAncestor_succ, ih (by omega), tileParent_aligned hb digits (by omega)]
    rfl

private def addTileOrigin (digits : Fin d → ℕ → Fin b) (m n : ℕ) : Site d ↪ Site d :=
  ⟨fun q => q + tileOrigin digits m n, fun _ _ h => add_right_cancel h⟩

private theorem alignedChildren_map (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    {m n : ℕ} (hm : m < n) (q : Site d) :
    (alignedTileChildren digits m q).map (addTileOrigin digits m n) =
      physicalChildren b (q + tileOrigin digits (m+1) n) := by
  ext x
  let y := x - tileOrigin digits m n
  have hy : y + tileOrigin digits m n = x := sub_add_cancel _ _
  rw [← hy]
  have hmem : y + tileOrigin digits m n ∈
      (alignedTileChildren digits m q).map (addTileOrigin digits m n) ↔
      y ∈ alignedTileChildren digits m q :=
    Finset.mem_map' (addTileOrigin digits m n)
  rw [hmem, mem_alignedTileChildren hb, mem_physicalChildren hb, tileParent_aligned hb digits hm,
    add_left_inj]

/-- Every finite ancestor's goodness test equals the common aligned
test on the same physical base-cell report. -/
theorem physicalTileGood_aligned (hb : 0 < b) (digits : Fin d → ℕ → Fin b) (base : Site d → Prop)
    {m n : ℕ} (hm : m ≤ n) (q : Site d) :
    physicalTileGood b base m (q + tileOrigin digits m n) ↔
      goodAt (L := fun _ => Site d) (fun j => alignedTileChildren digits j)
        (fun y => base (y + tileOrigin digits 0 n)) m q := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    have hChild := alignedChildren_map hb digits (m := m) (n := n) (by omega) q
    have hMap :
        ((alignedTileChildren digits m q).filter (fun x => ¬ goodAt (L := fun _ => Site d)
          (fun j => alignedTileChildren digits j) (fun y => base (y + tileOrigin digits 0 n)) m x)).map
          (addTileOrigin digits m n) =
        (physicalChildren b (q + tileOrigin digits (m+1) n)).filter
          (fun x => ¬physicalTileGood b base m x) := by
      rw [← hChild, Finset.filter_map]
      congr 1
      ext y
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => not_congr (ih (by omega) y).symm
    change ((physicalChildren b (q + tileOrigin digits (m+1) n)).filter
      (fun x => ¬physicalTileGood b base m x)).card ≤ 1 ↔
      ((alignedTileChildren digits m q).filter (fun x => ¬ goodAt (L := fun _ => Site d)
        (alignedTileChildren digits) (fun y => base (y + tileOrigin digits 0 n)) m x)).card ≤ 1
    rw [← hMap, Finset.card_map]

end LorentzMirror.Homogenization
