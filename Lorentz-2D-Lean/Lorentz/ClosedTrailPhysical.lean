module

public import Lorentz.ClosedTrailFamily

@[expose] public section

namespace Lorentz.Geometry

open Function Filter

def physicalDartPrefix (ω : Config) (e : Dart) (n : ℕ) : List Dart :=
  List.ofFn fun k : Fin n => (successor ω)^[k.val] e

theorem physicalDartPrefix_walk (ω : Config) (e : Dart) (n : ℕ) :
    EdgeWalk e.tail (physicalDartPrefix ω e n) ((successor ω)^[n] e).tail := by
  induction n generalizing e with
  | zero => simpa [physicalDartPrefix] using EdgeWalk.nil e.tail
  | succ n ih =>
    rw [physicalDartPrefix, List.ofFn_succ]
    simp only [Fin.val_zero, iterate_zero, id_eq, Fin.val_succ, iterate_succ_apply]
    apply EdgeWalk.cons
    rw [← successor_tail]
    exact ih (successor ω e)

theorem physicalDartPrefix_bondSimple (ω : Config) (e : Dart) (n : ℕ)
    (hfirst : ∀ k, 0 < k → k < n → (successor ω)^[k] e ≠ e) :
    ((physicalDartPrefix ω e n).map Dart.bond).Nodup := by
  rw [physicalDartPrefix, List.map_ofFn, List.nodup_ofFn]
  intro i j hb
  apply Fin.ext
  by_contra hne
  wlog hij : i.val < j.val generalizing i j
  · exact this (i := j) (j := i) hb.symm (Ne.symm hne) (by omega)
  have hab : j.val - i.val + i.val = j.val := Nat.sub_add_cancel hij.le
  have hiter : (successor ω)^[j.val - i.val] ((successor ω)^[i.val] e) =
      (successor ω)^[j.val] e := by rw [← iterate_add_apply, hab]
  rcases (Dart.bond_eq_iff _ _).mp hb.symm with heq | hrev
  · apply hfirst (j.val - i.val) (by omega) (by omega)
    apply (iterate_add_eq_iterate (successor ω).injective).mp
    rwa [hab]
  · exact iterate_ne_reverse ω _ _ (hiter.trans hrev)

/-- The actual first positive return of the physical successor,
with all bonds in their original order. -/
noncomputable def ClosedBondTrail.ofPeriodic (ω : Config) (e : Dart) (h : Periodic ω e) :
    ClosedBondTrail where
  base := e.tail
  darts := physicalDartPrefix ω e (Nat.find h)
  closed := by
    have hw := physicalDartPrefix_walk ω e (Nat.find h)
    rw [(Nat.find_spec h).2] at hw
    exact hw
  bondSimple := physicalDartPrefix_bondSimple ω e _ fun k hk hk' hret =>
    Nat.find_min h hk' ⟨hk,hret⟩

theorem ClosedBondTrail.mem_ofPeriodic_iff (ω : Config) (e d : Dart) (h : Periodic ω e) :
    d ∈ (ClosedBondTrail.ofPeriodic ω e h).darts ↔
      ∃ n : ℕ, (successor ω)^[n] e = d := by
  change d ∈ List.ofFn (fun k : Fin (Nat.find h) => (successor ω)^[k.val] e) ↔ _
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k.val,hk⟩
  · rintro ⟨n,hn⟩
    have hp : IsPeriodicPt (successor ω) (Nat.find h) e := (Nat.find_spec h).2
    exact ⟨⟨n % Nat.find h, Nat.mod_lt _ (Nat.find_spec h).1⟩, (hp.iterate_mod_apply n).trans hn⟩

/-- Apply the cut-face intersection identity to the actual original
physical orbit. The backward walk consists of its retained occurrences
with their direction reversed. -/
theorem ClosedBondTrail.cut_index_of_past_occurrences (C : ClosedBondTrail)
    {ω : Config} {cut : Dart} {idx : ℕ → ℤ} (hzero : idx 0 = 0)
    (hvisits : ∀ sites : Finset Vertex, {j : ℤ | (orbit ω cut j).tail ∈ sites}.Finite)
    (hinj : Function.Injective (fun j => (orbit ω cut j).bond))
    (hdec : ∀ n, idx (n+1) < idx n)
    (hjoin : ∀ n, (orbit ω cut (idx (n+1))).head = (orbit ω cut (idx n)).tail)
    (hdis : ∀ n, (orbit ω cut (idx n)).bond ∉ C.bonds) :
    let p := fun n => (orbit ω cut (idx n)).reverse
    ∀ᶠ N in Filter.atTop, (∑ j ∈ Finset.range N, C.passageCross (p j) (p (j+1))) =
      C.index (leftDualFace cut) := by
  have hz : orbit ω cut (idx 0) = cut := by rw [hzero]; simp [orbit]
  have hhead (j : ℤ) : (orbit ω cut j).head = (orbit ω cut (j+1)).tail := by
    rw [← successor_tail ω]
    congr 1
    rw [orbit, orbit, add_comm j 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  exact C.cut_index_of_reverse_retention cut (orbit ω cut) idx hz hvisits hhead hdec hinj hjoin hdis

private theorem midpoint_coordinate_bounds {a b x y : ℤ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (he : (1 - (1/2 : ℝ)) * a + (1/2 : ℝ) * b =
      (1 - s) * x + s * y) :
    2 * min x y ≤ a + b ∧ a + b ≤ 2 * max x y := by
  have h1 (m : ℤ) (hx : m ≤ x) (hy : m ≤ y) : 2 * m ≤ a + b := by
    have hxr : (m : ℝ) ≤ x := by exact_mod_cast hx
    have hyr : (m : ℝ) ≤ y := by exact_mod_cast hy
    have h : 2 * (m : ℝ) ≤ (a : ℝ) + b := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hxr),
        mul_nonneg hs.1 (sub_nonneg.mpr hyr)]
    exact_mod_cast h
  have h2 (m : ℤ) (hx : x ≤ m) (hy : y ≤ m) : a + b ≤ 2 * m := by
    have hxr : (x : ℝ) ≤ m := by exact_mod_cast hx
    have hyr : (y : ℝ) ≤ m := by exact_mod_cast hy
    have h : (a : ℝ) + b ≤ 2 * (m : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hxr),
        mul_nonneg hs.1 (sub_nonneg.mpr hyr)]
    exact_mod_cast h
  exact ⟨h1 _ (min_le_left _ _) (min_le_right _ _), h2 _ (le_max_left _ _) (le_max_right _ _)⟩

/-- A physical bond midpoint lies on exactly one unoriented unit bond. -/
theorem bond_eq_of_midpoint_mem {cut e : Dart} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (he : cut.point (1/2) = e.point s) : e.bond = cut.bond := by
  have hX := midpoint_coordinate_bounds hs (congrArg Prod.fst he)
  have hY := midpoint_coordinate_bounds hs (congrArg Prod.snd he)
  rcases cut with ⟨⟨x,y⟩, p⟩
  rcases e with ⟨⟨u,v⟩, q⟩
  cases p <;> cases q <;>
    simp [Dart.bond_eq_iff, Dart.reverse, Dart.head, Direction.step, Direction.opposite] at hX hY ⊢ <;>
    omega

/-- The complete cut connector avoids a closed contour whenever the
marked cut bond is absent. This includes the endpoint at the midpoint. -/
theorem ClosedBondTrail.cutConnector_avoids (C : ClosedBondTrail) {cut e : Dart}
    (hcut : cut.bond ∉ C.bonds) (he : e.bond ∈ C.bonds) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    cutFaceConnector cut t ≠ e.point s := by
  rcases lt_or_eq_of_le ht.2 with hb | rfl
  · exact cutFaceConnector_no_bond_point cut e ht.1 hb s
  · intro h
    have hm : cut.point (1/2) = e.point s := by simpa [cutFaceConnector] using h
    exact hcut ((bond_eq_of_midpoint_mem hs hm) ▸ he)

end Lorentz.Geometry
