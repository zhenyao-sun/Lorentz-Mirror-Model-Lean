module

public import Lorentz.ClosedTrailPhysical
public import Lorentz.Rooted

@[expose] public section

namespace Lorentz.Geometry

open Function

theorem orbit_shift_geometry (ω : Config) (e : Dart) (i j : ℤ) :
    orbit ω (orbit ω e i) j = orbit ω e (j+i) := by
  simp only [orbit, zpow_add, Equiv.Perm.mul_apply]

theorem orbit_head_geometry (ω : Config) (e : Dart) (i : ℤ) :
    (orbit ω e i).head = (orbit ω e (i+1)).tail := by
  rw [add_comm i 1, ← orbit_shift_geometry]
  simp [orbit, successor_tail]

/-- Actual consecutive integer-time darts, in increasing orientation. -/
def orbitIntervalDarts (ω : Config) (e : Dart) (lo : ℤ) (n : ℕ) : List Dart :=
  List.ofFn fun k : Fin n => orbit ω e (lo + (k.val : ℤ))

theorem orbitIntervalDarts_walk (ω : Config) (e : Dart) (lo : ℤ) (n : ℕ) :
    EdgeWalk (orbit ω e lo).tail (orbitIntervalDarts ω e lo n) (orbit ω e (lo+n)).tail := by
  have he : orbitIntervalDarts ω e lo n = physicalDartPrefix ω (orbit ω e lo) n := by
    unfold orbitIntervalDarts physicalDartPrefix
    congr 1
    funext i
    rw [add_comm lo, ← orbit_shift_geometry]
    simp only [orbit, zpow_natCast, Equiv.Perm.coe_pow]
  rw [he]
  have hw := physicalDartPrefix_walk ω (orbit ω e lo) n
  rw [add_comm lo, ← orbit_shift_geometry]
  exact hw

theorem mem_orbitIntervalDarts_iff {ω : Config} {e d : Dart} {lo : ℤ} {n : ℕ} :
    d ∈ orbitIntervalDarts ω e lo n ↔
      ∃ i : ℤ, lo ≤ i ∧ i < lo + n ∧ orbit ω e i = d := by
  rw [orbitIntervalDarts, List.mem_ofFn]
  constructor
  · rintro ⟨k,hk⟩
    have hk' := k.isLt
    exact ⟨lo+k, by omega, by omega, hk⟩
  · rintro ⟨i,hlo,hhi,he⟩
    have hcast : ((i-lo).toNat : ℤ) = i-lo := Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
    exact ⟨⟨(i-lo).toNat, by omega⟩, by
      change orbit ω e (lo + ((i-lo).toNat : ℤ)) = d
      rw [hcast, show lo + (i-lo) = i by omega, he]⟩

/-- The deterministic half-retention data. The head-tail equality
is the checked consequence of 07's backward `PastStep`.
Occurrence zero is the cut dart in its original orientation. -/
structure PastRetention (ω : Config) (e : Dart) where
  time : ℕ → ℤ
  zero : time 0 = 0
  decreasing : ∀ j, time (j+1) < time j
  joined : ∀ j, (orbit ω e (time (j+1))).head = (orbit ω e (time j)).tail

namespace PastRetention

variable {ω : Config} {e : Dart} (P : PastRetention ω e)

theorem time_le (j : ℕ) : P.time j ≤ -(j : ℤ) := by
  induction j with
  | zero => simp [P.zero]
  | succ j ih =>
    have hd := P.decreasing j
    omega

theorem time_strictAnti : StrictAnti P.time := strictAnti_nat_of_succ_lt P.decreasing

def kept (i : ℤ) : Prop := ∃ j, P.time j = i

def inGap (j : ℕ) (i : ℤ) : Prop := P.time (j+1) < i ∧ i < P.time j

theorem inGap_iff_interval (j : ℕ) (i : ℤ) :
    P.inGap j i ↔ P.time (j+1) + 1 ≤ i ∧
      i < P.time (j+1) + 1 + ((P.time j - (P.time (j+1)+1)).toNat : ℤ) := by
  have h := Int.toNat_of_nonneg (show 0 ≤ P.time j - (P.time (j+1)+1) by
    have hd := P.decreasing j
    omega)
  unfold inGap
  omega

theorem not_kept_of_inGap {j : ℕ} {i : ℤ} (h : P.inGap j i) : ¬ P.kept i := by
  rintro ⟨k,hk⟩
  rcases le_or_gt k j with hkj | hkj
  · have hh := P.time_strictAnti.antitone hkj
    exact (not_le_of_gt h.2) (hk ▸ hh)
  · have hh := P.time_strictAnti.antitone (show j+1 ≤ k by omega)
    exact (not_le_of_gt h.1) (hk ▸ hh)

theorem inGap_unique {j k : ℕ} {i : ℤ} (hj : P.inGap j i) (hk : P.inGap k i) : j = k := by
  unfold inGap at hj hk
  rcases lt_trichotomy j k with hl | hh | hg
  · have h := P.time_strictAnti.antitone (show j+1 ≤ k by omega)
    omega
  · exact hh
  · have h := P.time_strictAnti.antitone (show k+1 ≤ j by omega)
    omega

/-- Every time on the physical half-ray is retained or belongs to
exactly one of the open intervals between consecutive retained darts. -/
theorem time_partition {i : ℤ} (hi : i ≤ 0) :
    P.kept i ∨ ∃! j, P.inGap j i := by
  classical
  by_cases hk : P.kept i
  · exact Or.inl hk
  · right
    have hex : ∃ n, P.time n < i := by
      refine ⟨(-i+1).toNat, ?_⟩
      have hle := P.time_le (-i+1).toNat
      omega
    let k := Nat.find hex
    have hki : P.time k < i := Nat.find_spec hex
    have hkpos : 0 < k := by
      by_contra! h
      have he : k = 0 := by omega
      rw [he,P.zero] at hki
      omega
    have hlo : i ≤ P.time (k-1) := le_of_not_gt (Nat.find_min hex (show k-1 < k by omega))
    have hlt : i < P.time (k-1) := lt_of_le_of_ne hlo (fun he => hk ⟨_,he.symm⟩)
    have hj : P.inGap (k-1) i := by
      refine ⟨?_,hlt⟩
      rwa [show k-1+1 = k by omega]
    exact ⟨_,hj,fun _ hj' => P.inGap_unique hj' hj⟩

/-- The actual cyclic list of a discarded interval. Consecutive
retentions with no skip give the empty list. -/
def gapDarts (j : ℕ) : List Dart :=
  orbitIntervalDarts ω e (P.time (j+1)+1) (P.time j - (P.time (j+1)+1)).toNat

theorem gapDarts_mem {j : ℕ} {d : Dart} : d ∈ P.gapDarts j ↔
    ∃ i, P.inGap j i ∧ orbit ω e i = d := by
  unfold gapDarts
  rw [mem_orbitIntervalDarts_iff]
  simp_rw [P.inGap_iff_interval, and_assoc]

theorem gapDarts_closed (j : ℕ) :
    EdgeWalk (orbit ω e (P.time j)).tail (P.gapDarts j) (orbit ω e (P.time j)).tail := by
  have hd := P.decreasing j
  have h := orbitIntervalDarts_walk ω e (P.time (j+1)+1) (P.time j - (P.time (j+1)+1)).toNat
  rw [Int.toNat_of_nonneg (by omega), show P.time (j+1)+1+(P.time j-(P.time (j+1)+1)) =
    P.time j by omega, ← orbit_head_geometry, P.joined] at h
  exact h

/-- The omitted closed trail, canonically indexed by the retained
step. The original orbit's checked bond injectivity is the only
nonperiodicity certificate used here. -/
def gapTrail (hbond : Injective (fun i : ℤ => (orbit ω e i).bond)) (j : ℕ) : ClosedBondTrail where
  base := (orbit ω e (P.time j)).tail
  darts := P.gapDarts j
  closed := P.gapDarts_closed j
  bondSimple := by
    unfold gapDarts orbitIntervalDarts
    rw [List.map_ofFn, List.nodup_ofFn]
    intro a b hab
    apply Fin.ext
    have hi := hbond hab
    omega

theorem mem_gapTrail_bonds {hbond : Injective (fun i : ℤ => (orbit ω e i).bond)} {j : ℕ} {d : Dart} :
    d.bond ∈ (P.gapTrail hbond j).bonds ↔
      ∃ i, P.inGap j i ∧ (orbit ω e i).bond = d.bond := by
  change d.bond ∈ (List.map Dart.bond (P.gapDarts j)).toFinset ↔ _
  simp only [List.mem_toFinset, List.mem_map, P.gapDarts_mem]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,he⟩
    exact ⟨i,hi,he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨_,⟨i,hi,rfl⟩,he⟩

theorem bond_partition (hbond : Injective (fun i : ℤ => (orbit ω e i).bond)) {i : ℤ} (hi : i ≤ 0) :
    P.kept i ∨ ∃! j, (orbit ω e i).bond ∈ (P.gapTrail hbond j).bonds := by
  have hmem (j : ℕ) : (orbit ω e i).bond ∈ (P.gapTrail hbond j).bonds ↔ P.inGap j i := by
    rw [P.mem_gapTrail_bonds]
    constructor
    · rintro ⟨k,hk,he⟩
      rwa [hbond he] at hk
    · exact fun hi => ⟨i,hi,rfl⟩
  simpa only [hmem] using P.time_partition hi

theorem kept_bond_not_in_gap (hbond : Injective (fun i : ℤ => (orbit ω e i).bond)) (j k : ℕ) :
    (orbit ω e (P.time j)).bond ∉ (P.gapTrail hbond k).bonds := by
  rw [P.mem_gapTrail_bonds]
  rintro ⟨i,hi,h⟩
  rw [hbond h] at hi
  exact P.not_kept_of_inGap hi ⟨j,rfl⟩

end PastRetention
end Lorentz.Geometry
