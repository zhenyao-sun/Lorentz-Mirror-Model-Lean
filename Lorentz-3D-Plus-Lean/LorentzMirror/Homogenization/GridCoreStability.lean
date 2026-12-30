import LorentzMirror.Homogenization.AlignedTileRetention
import LorentzMirror.Homogenization.MarkedCellStability

open Filter MeasureTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero B]

def gridCellCorner (B : ℕ) (q : Site d) : Site d := fun j => (B : ℤ) * q j

def gridCellIndex (B : ℕ) (x : Site d) : Site d := fun j => x j / (B : ℤ)

private theorem gridCellIndex_of_mem (q x : Site d)
    (hx : x ∈ CutVolume.cellSites (gridCellCorner B q) B) : gridCellIndex B x = q := by
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
  funext j
  have hB : (0 : ℤ) < B := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have hr : ((r j).val : ℤ) < B := by exact_mod_cast (r j).isLt
  change ((B : ℤ) * q j + (r j).val) / B = q j
  rw [add_comm, mul_comm (B : ℤ), Int.add_mul_ediv_right _ _ hB.ne',
    Int.ediv_eq_zero_of_lt (by positivity) hr, zero_add]


def cellCoords {N : ℕ} (c : AmbientCell d N) : Site d := fun j => (c j).val

def rootedCorner (digits : Fin d → ℕ → Fin b) (n : ℕ) (z : Site d) : Site d :=
  gridCellCorner B (z - tileOrigin digits 0 n)

private theorem cellCoords_embed (digits : Fin d → ℕ → Fin b) (n : ℕ) (x : Site d)
    (hx : x ∈ digitRootBox B digits n) :
    ∃ c : AmbientCell d (b^n), cellCoords c = gridCellIndex B x + tileOrigin digits 0 n := by
  have hB : (0 : ℤ) < B := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have h j := (mem_digitRootBox B digits n x).mp hx j
  have hIdx (j : Fin d) :
      0 ≤ (gridCellIndex B x + tileOrigin digits 0 n) j ∧
        (gridCellIndex B x + tileOrigin digits 0 n) j < ((b^n : ℕ) : ℤ) := by
    have hlo : -((digitAmbientRoot digits n j).val : ℤ) ≤ x j / B := by
      rw [Int.le_ediv_iff_mul_le hB]
      convert (h j).1 using 1 <;> ring
    have hhi : x j / (B : ℤ) <
        ((b^n : ℕ) : ℤ) - (digitAmbientRoot digits n j).val := by
      rw [Int.ediv_lt_iff_lt_mul hB, mul_comm]
      exact (h j).2
    simpa [gridCellIndex, tileOrigin, Pi.add_apply, neg_le_iff_add_nonneg, lt_sub_iff_add_lt] using And.intro hlo hhi
  refine ⟨fun j => ⟨((gridCellIndex B x + tileOrigin digits 0 n) j).toNat,?_⟩,?_⟩
  · have hj := hIdx j
    have he := Int.toNat_of_nonneg hj.1
    exact_mod_cast he ▸ hj.2
  · funext j
    exact Int.toNat_of_nonneg (hIdx j).1

theorem rootedCorner_in_box (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (c : AmbientCell d (b^n)) :
    CutVolume.cellSites (rootedCorner (B := B) digits n (cellCoords c)) B ⊆
      digitRootBox B digits n := by
  intro x hx
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
  rw [mem_digitRootBox]
  intro j
  have hB : (0 : ℤ) < B := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have h₁ : (0 : ℤ) ≤ (c j).val := by positivity
  have h₂ : ((c j).val : ℤ) + 1 ≤ ((b^n : ℕ) : ℤ) := by
    exact_mod_cast Nat.succ_le_of_lt (c j).isLt
  have hr : ((r j).val : ℤ) < B := by exact_mod_cast (r j).isLt
  simp only [rootedCorner, gridCellCorner, cellCoords, Pi.sub_apply, tileOrigin, pow_zero, Int.ediv_one]
  constructor <;> nlinarith only [h₁,h₂,hr,show 0 ≤ ((r j).val : ℤ) by positivity,
    mul_nonneg hB.le h₁, mul_le_mul_of_nonneg_left h₂ hB.le]

theorem physicalAncestor_top (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (c : AmbientCell d (b^n)) : physicalAncestor b (cellCoords c) n = 0 := by
  funext j
  rw [physicalAncestor_eq_div]
  exact Int.ediv_eq_zero_of_lt (by dsimp [cellCoords]; positivity)
    (by dsimp [cellCoords]; exact_mod_cast (c j).isLt)

/-- Actual retained finite grid corners, computed from the checked
physical frontier and excluding no ambient base label by fiat. -/
noncomputable def rootedRetainedGridCorners (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (base : Site d → Prop) : Finset (Site d) :=
  (Finset.univ.filter fun c : AmbientCell d (b^n) => cellCoords c ∈
    physicalTileFrontier b n base ((({0} : Finset (Site d))).filter (physicalTileGood b base n)) n).image
      (fun c => rootedCorner (B := B) digits n (cellCoords c))

theorem rootedRetainedGridCorners_subset (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (base : Site d → Prop) :
    ∀ c ∈ rootedRetainedGridCorners (B := B) digits n base,
      CutVolume.cellSites c B ⊆ digitRootBox B digits n := by
  intro c hc
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hc
  exact rootedCorner_in_box digits n q

theorem rootedRetainedGridCorners_unique (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (base : Site d → Prop) (x : Site d) :
    ∀ c ∈ rootedRetainedGridCorners (B := B) digits n base,
      x ∈ CutVolume.cellSites c B → c = gridCellCorner B (gridCellIndex B x) := by
  intro c hc hx
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hc
  exact congrArg (gridCellCorner B) (gridCellIndex_of_mem _ _ hx).symm

/-- Exact equivalence between the actual finite retained frontier and
the aligned ancestor tests for the cell of a contained site. -/
theorem rootedRetainedGridCorners_iff (hb : 0 < b) (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (base : Site d → Prop) (x : Site d) (hx : x ∈ digitRootBox B digits n) :
    gridCellCorner B (gridCellIndex B x) ∈ rootedRetainedGridCorners (B := B) digits n base ↔
      ∀ j ≤ n, goodAt (L := fun _ => Site d) (fun j => alignedTileChildren digits j)
        (fun y => base (y + tileOrigin digits 0 n)) j
        (alignedAncestor digits (gridCellIndex B x) j) := by
  obtain ⟨c,hc⟩ := cellCoords_embed digits n x hx
  have hEq : rootedCorner (B := B) digits n (cellCoords c) = gridCellCorner B (gridCellIndex B x) := by
    rw [rootedCorner,hc,add_sub_cancel_right]
  have hInj : Function.Injective (fun q : AmbientCell d (b^n) =>
      rootedCorner (B := B) digits n (cellCoords q)) := by
    intro q r hh
    funext j
    apply Fin.ext
    have hB : (B : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne B
    have hh' := congrFun hh j
    change (B : ℤ) * ((q j).val - tileOrigin digits 0 n j) =
      (B : ℤ) * ((r j).val - tileOrigin digits 0 n j) at hh'
    have he := sub_left_inj.mp (mul_left_cancel₀ hB hh')
    exact_mod_cast he
  have hmem (F : Finset (AmbientCell d (b^n))) :
      rootedCorner (B := B) digits n (cellCoords c) ∈
        F.image (fun q => rootedCorner (B := B) digits n (cellCoords q)) ↔ c ∈ F := by
    constructor
    · intro hh
      obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hh
      exact hInj he ▸ hq
    · intro hh
      exact Finset.mem_image.mpr ⟨c,hh,rfl⟩
  rw [← hEq,rootedRetainedGridCorners,hmem,Finset.mem_filter,
    physicalTileFrontier_mem_ancestors hb _ _ _ _ le_rfl,physicalAncestor_top digits n c]
  simp only [Finset.mem_univ,Finset.mem_singleton, true_and, Nat.sub_self,zero_add]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  rw [hc,physicalAncestor_aligned hb digits _ hj,physicalTileGood_aligned hb digits base hj]

section PhysicalCore

variable (lineCap trailCap incompleteCap expansion : ℝ) (mark : Site d → Bool)
  (ω : Environment d) (digits : Fin d → ℕ → Fin b)

def finiteMarkedGridBase (cut : PhysicalBond d → Bool) (n : ℕ) (q : Site d) : Prop :=
  MarkedCellGood B lineCap trailCap incompleteCap expansion mark (digitRootBox B digits n)
    (rootedCorner (B := B) digits n q)
    (Active ω (keptBonds (digitRootBox B digits n) (cutSet cut)))

def infiniteMarkedGridBase (cut : PhysicalBond d → Bool) (q : Site d) : Prop :=
  MarkedCellGood B lineCap trailCap incompleteCap expansion mark
    (markedCellTriple B (gridCellCorner B q)) (gridCellCorner B q)
    (Active ω (infiniteKept cut))

noncomputable def finiteMarkedGridCore (cut : PhysicalBond d → Bool) (n : ℕ) : Finset (Site d) :=
  let V : CutVolume d := ⟨digitRootBox B digits n,cut⟩
  let base := finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n
  V.retainedCore ω mark (rootedRetainedGridCorners (B := B) digits n base)
    (rootedRetainedGridCorners_subset digits n base)

def infiniteMarkedGridCore (cut : PhysicalBond d → Bool) : Set (Site d) :=
  {x | mark x = true ∧
    (∀ j, goodAt (L := fun _ => Site d) (alignedTileChildren digits)
      (infiniteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω cut) j
      (alignedAncestor digits (gridCellIndex B x) j)) ∧
    completeLineAtSite (B := B) (gridCellCorner B (gridCellIndex B x)) x
      (Active ω (infiniteKept cut))}

private theorem finiteMarkedGridBase_infinite_mono (cut : PhysicalBond d → Bool) (n : ℕ) (q : Site d) :
    infiniteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω cut q →
      finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n
        (q + tileOrigin digits 0 n) := by
  unfold infiniteMarkedGridBase finiteMarkedGridBase rootedCorner
  rw [add_sub_cancel_right]
  apply markedCellGood_mono lineCap trailCap incompleteCap expansion mark _
  · rw [Finset.inter_self]
    exact Finset.inter_subset_right
  · exact fun _ => active_of_fewer_kept (boxKept_subset_infinite cut (digitRootBox B digits n))

/-- Simultaneous stabilization of the actual marked retained core on
every physical site, at a fixed positive cut rate. The only geometric
input on a digit sample is its almost-sure box exhaustion, supplied by
`digitRootBox_exhausts_ae`. -/
theorem markedGridCore_eventually_ae (hb : 0 < b) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ x, ∀ᶠ n in atTop,
      x ∈ finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n ↔
      x ∈ infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut := by
  let baseₙ cut n (q : Site d) :=
    finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n
      (q + tileOrigin digits 0 n)
  let base cut :=
    infiniteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω cut
  have hLocal : ∀ᵐ cut ∂latticeCutLaw d rate, ∀ q, ∀ᶠ n in atTop, baseₙ cut n q ↔ base cut q := by
    rw [ae_all_iff]
    intro q
    filter_upwards [markedCellGood_eventually_ae (B := B) lineCap trailCap incompleteCap expansion mark
      (gridCellCorner B q) ω rate hpos (digitRootBox B digits) hex] with cut hh
    simpa [baseₙ,base,finiteMarkedGridBase,infiniteMarkedGridBase,rootedCorner] using hh
  rw [ae_all_iff]
  intro x
  let corner := gridCellCorner B (gridCellIndex B x)
  let anc (j : ℕ) := alignedAncestor digits (gridCellIndex B x) j
  let children := alignedTileChildren digits
  filter_upwards [hLocal,completeLineAtSite_eventually_ae ω rate hpos (digitRootBox B digits) hex corner x]
    with cut hc hline
  have hTests : ∀ᶠ n in atTop,
      (∀ j ≤ n, goodAt (L := fun _ => Site d) children (baseₙ cut n) j (anc j)) ↔
      ∀ j, goodAt (L := fun _ => Site d) children (base cut) j (anc j) := by
    by_cases ht : ∀ j, goodAt (L := fun _ => Site d) children (base cut) j (anc j)
    · exact Eventually.of_forall fun n => ⟨fun _ => ht,fun _ j _ =>
        goodAt_mono (L := fun _ => Site d) children
          (finiteMarkedGridBase_infinite_mono lineCap trailCap incompleteCap expansion mark ω digits cut n)
          j (anc j) (ht j)⟩
    · push Not at ht
      obtain ⟨j,hj⟩ := ht
      have hs := goodAt_eventually_congr (L := fun _ => Site d) children (baseₙ cut) (base cut) hc j (anc j)
      filter_upwards [eventually_ge_atTop j,hs] with n hn hs
      exact ⟨fun hi => (hj (hs.mp (hi j hn))).elim,fun hi => (hj (hi j)).elim⟩
  filter_upwards [hex x,hTests,hline] with n hn ht hl
  let V : CutVolume d := ⟨digitRootBox B digits n,cut⟩
  let baseFinite := finiteMarkedGridBase (B := B)
    lineCap trailCap incompleteCap expansion mark ω digits cut n
  let corners := rootedRetainedGridCorners (B := B) digits n baseFinite
  change x ∈ V.retainedCore ω mark corners _ ↔ _
  rw [mem_retainedCore_of_uniqueCell V ω mark corners _ corner x
    (rootedRetainedGridCorners_unique digits n baseFinite x),
    rootedRetainedGridCorners_iff hb digits n baseFinite x hn]
  change (mark x = true ∧ (∀ j ≤ n, goodAt (L := fun _ => Site d) children (baseₙ cut n) j (anc j)) ∧ _) ↔ _
  rw [ht]
  change (_ ∧ _ ∧ completeLineAtSite (B := B) corner x
    (Active ω (keptBonds (digitRootBox B digits n) (cutSet cut)))) ↔ _
  rw [hl]
  rfl

end PhysicalCore

end LorentzMirror.Homogenization
