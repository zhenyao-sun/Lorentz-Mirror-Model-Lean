import LorentzMirror.Homogenization.CellRootNormalization
import LorentzMirror.Homogenization.FiniteBoxShift
import LorentzMirror.Moments.HeatGradient
import LorentzMirror.Moments.JumpSlabs

open scoped Classical BigOperators Matrix

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d B n : ℕ}

/-- Assign a physical site to its actual ambient base cell in the
original finite box. Terminals are assigned using their real site. -/
def ambientSiteCell (hB : 0 < B) (y : ↥(cube d (B * n))) : AmbientCell d n :=
  fun i => ⟨((y.val i + (B*n/2 : ℕ)).toNat / B), by
    have hy := (mem_cube_iff _ _).mp y.property i
    apply (Nat.div_lt_iff_lt_mul hB).mpr
    rw [Nat.mul_comm n B]
    omega⟩

theorem ambientSiteCell_eq_iff (hB : 0 < B) (y : ↥(cube d (B * n))) (c : AmbientCell d n) :
    ambientSiteCell hB y = c ↔ y.val ∈ CutVolume.cellSites (ambientCellCorner B c) B := by
  have hy (i : Fin d) := (mem_cube_iff _ _).mp y.property i
  constructor
  · intro he
    let r (i : Fin d) := (y.val i + (B*n/2 : ℕ)).toNat
    let offset (i : Fin d) : Fin B := ⟨r i % B,Nat.mod_lt _ hB⟩
    refine Finset.mem_image.mpr ⟨offset,Finset.mem_univ _,?_⟩
    funext i
    have hc := congrArg (fun q : AmbientCell d n => (q i).val) he
    change r i / B = (c i).val at hc
    have hr := Nat.mod_add_div (r i) B
    rw [hc] at hr
    have hcast : ((r i % B : ℕ) : ℤ) + (B : ℤ) * (c i).val = (r i : ℤ) := by exact_mod_cast hr
    have hi := hy i
    simp only [r,Int.toNat_of_nonneg (show 0 ≤ y.val i + (B*n/2 : ℕ) by omega)] at hcast
    change (B : ℤ) * (c i).val - (B*n/2 : ℕ) + ((r i % B : ℕ) : ℤ) = y.val i
    linarith
  · intro hm
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hm
    funext i
    apply Fin.ext
    have hc := congrFun hr i
    change (B : ℤ) * (c i).val - (B*n/2 : ℕ) + (r i).val = y.val i at hc
    have hs : (y.val i + (B*n/2 : ℕ)).toNat = (r i).val + B * (c i).val := by
      omega
    change (y.val i + (B*n/2 : ℕ)).toNat / B = (c i).val
    rw [hs,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt (r i).isLt,zero_add]

private theorem dartSite_mem (V : CutVolume d) (a : V.Dart) : V.dartSite a ∈ V.sites := by
  cases a with
  | inl a => exact a.1.property
  | inr a => exact a.val.1.property

/-- Summing the heat-current cost per ambient cell accounts for every
actual arrow exactly once at the site of its real tail label. -/
theorem sum_ambientCell_heatCost (hB : 0 < B)
    (cut : PhysicalBond d → Bool) (ω : Environment d) (K : Finset (Site d))
    (O : (CutVolume.mk (cube d (B*n)) cut).Orientation ω K) (t : ℝ) (i : Fin d) :
    let V := CutVolume.mk (cube d (B*n)) cut
    let G := V.directed ω K O
    let cost e := (G.gradient (DirectedNetwork.zeroExtend
      (G.groundedHeat t *ᵥ G.incidence (V.displacement ω K O i))) e)^2
    (∑ c : AmbientCell d n, ∑ e, if V.dartSite e.val.val ∈ CutVolume.cellSites
      (ambientCellCorner B c) B then cost e else 0) = ∑ e, cost e := by
  intro V G cost
  let owner (e : V.Arrow ω K O) : AmbientCell d n :=
    ambientSiteCell hB ⟨V.dartSite e.val.val,dartSite_mem V e.val.val⟩
  have he (c : AmbientCell d n) (e : V.Arrow ω K O) :
      V.dartSite e.val.val ∈ CutVolume.cellSites (ambientCellCorner B c) B ↔ owner e = c :=
    (ambientSiteCell_eq_iff hB ⟨V.dartSite e.val.val,dartSite_mem V e.val.val⟩ c).symm
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [eq_comm]


/-- The uniform ambient-cell average of the per-site heat cost uses
the original full volume denominator, including discarded cells. -/
theorem average_ambientCell_heatCost (hB : 0 < B)
    (cut : PhysicalBond d → Bool) (ω : Environment d) (K : Finset (Site d))
    (O : (CutVolume.mk (cube d (B*n)) cut).Orientation ω K) (t : ℝ) (i : Fin d) :
    let V := CutVolume.mk (cube d (B*n)) cut
    let G := V.directed ω K O
    let cost e := (G.gradient (DirectedNetwork.zeroExtend
      (G.groundedHeat t *ᵥ G.incidence (V.displacement ω K O i))) e)^2
    ((∑ c : AmbientCell d n, ∑ e, if V.dartSite e.val.val ∈ CutVolume.cellSites
      (ambientCellCorner B c) B then cost e else 0) / (B : ℝ)^d) /
      Fintype.card (AmbientCell d n) = (∑ e, cost e) / V.sites.card := by
  intro V G cost
  rw [sum_ambientCell_heatCost hB cut ω K O t i, div_div]
  have hc : Fintype.card (AmbientCell d n) = n^d := by simp [AmbientCell]
  change _ = _ / ((cube d (B*n)).card : ℝ)
  rw [hc,card_cube,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,mul_pow]

end LorentzMirror.Homogenization
