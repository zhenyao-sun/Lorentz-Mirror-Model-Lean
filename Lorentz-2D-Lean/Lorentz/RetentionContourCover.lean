module

public import Lorentz.RetentionSignCovariance

@[expose] public section

namespace Lorentz.Geometry

open Function

private theorem orbit_nat_geometry (ω : Config) (e : Dart) (n : ℕ) :
    orbit ω e (n : ℤ) = (successor ω)^[n] e := by
  simp only [orbit, zpow_natCast, Equiv.Perm.coe_pow]

theorem periodic_signed_reaches_forward {ω : Config} {e : Dart}
    (he : Periodic ω e) (i : ℤ) : ∃ n : ℕ, (successor ω)^[n] e = orbit ω e i := by
  obtain ⟨k,hk,hret⟩ := he
  let n := (i % (k : ℤ)).toNat
  have hn : (n : ℤ) = i % k := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hfix : ((successor ω) ^ (k : ℤ)) e = e := by
    simpa [zpow_natCast, Equiv.Perm.coe_pow] using hret
  have heq : i = (n : ℤ) + (k : ℤ)*(i / k) := by rw [hn, mul_comm (k : ℤ), Int.emod_add_ediv_mul i k]
  refine ⟨n, ?_⟩
  rw [← orbit_nat_geometry, heq, orbit, orbit, zpow_add, Equiv.Perm.mul_apply, zpow_mul,
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix]

theorem physicalContour_bonds_iff {ω : Config} {e d : Dart} (he : Periodic ω e) :
    d.bond ∈ (ClosedBondTrail.ofPeriodic ω e he).bonds ↔ SameTrajectory ω e d := by
  change d.bond ∈ (List.map Dart.bond (ClosedBondTrail.ofPeriodic ω e he).darts).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_map, sameTrajectory_iff_orbit]
  constructor
  · rintro ⟨a,ha,hbond⟩
    obtain ⟨n,hn⟩ := (ClosedBondTrail.mem_ofPeriodic_iff ω e a he).mp ha
    exact ⟨n, by rw [orbit_nat_geometry, hn]; exact (Dart.bond_eq_iff _ _).mp hbond⟩
  · rintro ⟨i,hi⟩
    obtain ⟨n,hn⟩ := periodic_signed_reaches_forward he i
    refine ⟨(successor ω)^[n] e, (ClosedBondTrail.mem_ofPeriodic_iff ω e _ he).mpr ⟨n,rfl⟩, ?_⟩
    rw [hn, Dart.bond_eq_iff]
    exact hi

private theorem periodic_of_same_trajectory {ω : Config} {e d : Dart}
    (he : Periodic ω e) (h : SameTrajectory ω e d) : Periodic ω d := by
  obtain ⟨i,hi⟩ := (sameTrajectory_iff_orbit _ _ _).mp h
  obtain ⟨k,hk,hret⟩ := he
  have hw : (successor ω)^[k] (orbit ω e i) = orbit ω e i := by
    rw [← orbit_nat_geometry, orbit_shift_geometry, add_comm, ← orbit_shift_geometry,
      orbit_nat_geometry, hret]
  rcases hi with h | h
  · exact ⟨k,hk,h ▸ hw⟩
  · exact (periodic_reverse ω d).mp ⟨k,hk,h ▸ hw⟩

/-- A physical finite circuit has just one representative in this
index type: its unoriented bond support. -/
def PhysicalContour (ω : Config) :=
  {S : Finset (Finset Dart) // ∃ (e : Dart) (he : Periodic ω e),
    (ClosedBondTrail.ofPeriodic ω e he).bonds = S}

noncomputable def PhysicalContour.trail {ω : Config} (s : PhysicalContour ω) : ClosedBondTrail :=
  ClosedBondTrail.ofPeriodic ω (Classical.choose s.property) (Classical.choose (Classical.choose_spec s.property))

theorem PhysicalContour.trail_bonds {ω : Config} (s : PhysicalContour ω) :
    s.trail.bonds = s.val := Classical.choose_spec (Classical.choose_spec s.property)

/-- The owner of a periodic bond is independent of its root and
orientation, because physical contour indices are bond supports. -/
theorem physicalContour_owner {ω : Config} {d : Dart} (hd : Periodic ω d) :
    ∃! s : PhysicalContour ω, d.bond ∈ s.trail.bonds := by
  let s : PhysicalContour ω := ⟨(ClosedBondTrail.ofPeriodic ω d hd).bonds, d,hd,rfl⟩
  refine ⟨s, by
    change d.bond ∈ s.trail.bonds
    rw [s.trail_bonds]
    exact (physicalContour_bonds_iff hd).mpr (SameTrajectory.refl _ _), ?_⟩
  intro t ht
  apply Subtype.ext
  obtain ⟨e,he,heq⟩ := t.property
  rw [t.trail_bonds, ← heq, physicalContour_bonds_iff] at ht
  change t.val = (ClosedBondTrail.ofPeriodic ω d hd).bonds
  rw [← heq]
  ext b
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact (physicalContour_bonds_iff hd).mpr (ht.symm.trans ((physicalContour_bonds_iff he).mp h))
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact (physicalContour_bonds_iff he).mpr (ht.trans ((physicalContour_bonds_iff hd).mp h))

theorem no_physicalContour_owner {ω : Config} {d : Dart} (hd : ¬ Periodic ω d)
    (s : PhysicalContour ω) : d.bond ∉ s.trail.bonds := by
  rw [s.trail_bonds]
  obtain ⟨e,he,h⟩ := s.property
  rw [← h, physicalContour_bonds_iff]
  exact fun hh => hd (periodic_of_same_trajectory he hh)

noncomputable def CutRetentions.contours {ω : Config} {cut : Dart} (R : CutRetentions ω cut)
    (hb : Injective fun i : ℤ => (orbit ω cut i).bond) :
    PhysicalContour ω ⊕ (Bool × ℕ) → ClosedBondTrail
  | .inl c => c.trail
  | .inr c => R.omittedTrail hb c

open scoped Classical in
/-- Under uniqueness of the physical double ray, every unretained
bond has precisely one contour owner, and retained bonds have none.
This includes the transverse spare bond at a moving cut. -/
theorem CutRetentions.actual_bond_partition {ω : Config} {cut : Dart}
    (R : CutRetentions ω cut) (hb : Injective fun i : ℤ => (orbit ω cut i).bond)
    (hcut : ¬ Periodic ω cut)
    (hunique : ∀ d, ¬ Periodic ω d → SameTrajectory ω cut d) (d : Dart) :
    if ∃ i, R.retainedTime i ∧ (orbit ω cut i).bond = d.bond
    then ∀ c, d.bond ∉ (R.contours hb c).bonds
    else ∃! c, d.bond ∈ (R.contours hb c).bonds := by
  classical
  have hperiod (i : ℤ) : ¬ Periodic ω (orbit ω cut i) :=
    fun h => hcut (periodic_of_same_trajectory h (SameTrajectory.time ω cut i).symm)
  have hdPeriodic (i : ℤ) (hi : (orbit ω cut i).bond = d.bond) : ¬ Periodic ω d := by
    rcases (Dart.bond_eq_iff _ _).mp hi with he | he
    · exact fun hp => hperiod i (he.symm ▸ hp)
    · exact fun hp => hperiod i (he.symm ▸ (periodic_reverse ω d).mpr hp)
  split
  · rename_i hk
    rintro (c | c)
    · obtain ⟨i,_,hi⟩ := hk
      exact no_physicalContour_owner (hdPeriodic i hi) c
    · obtain ⟨i,hi,he⟩ := hk
      rw [← he]
      exact fun hm => R.omitted_not_retained hb hm hi
  · rename_i hnot
    by_cases hp : Periodic ω d
    · obtain ⟨c,hc,hu⟩ := physicalContour_owner hp
      refine ⟨.inl c,hc,?_⟩
      rintro (t | t) ht
      · exact congrArg Sum.inl (hu t ht)
      · rw [CutRetentions.contours] at ht
        rcases t with ⟨flag,j⟩
        cases flag
        · obtain ⟨i,hi,he⟩ := (R.past.mem_gapTrail_bonds (hbond := hb)).mp ht
          exact (hdPeriodic i he hp).elim
        · obtain ⟨i,hi,he⟩ := (R.future.mem_gapTrail_bonds (hbond := CutRetentions.reverse_orbit_bond_injective hb)).mp ht
          have hrev := orbit_reverse_geometry ω cut (-i)
          simp only [neg_neg] at hrev
          rw [← hrev, Dart.bond_reverse] at he
          exact (hdPeriodic (-i) he hp).elim
    · obtain ⟨i,hi⟩ := (sameTrajectory_iff_orbit _ _ _).mp (hunique d hp)
      have he := (Dart.bond_eq_iff _ _).mpr hi
      have hnr : ¬ R.retainedTime i := fun hh => hnot ⟨i,hh,he⟩
      rcases R.ray_bond_partition hb i with h | ⟨c,hc,hu⟩
      · exact (hnr h).elim
      · refine ⟨.inr c, he ▸ hc, ?_⟩
        rintro (t | t) ht
        · exact (no_physicalContour_owner hp t ht).elim
        · exact congrArg Sum.inr (hu t (he.symm ▸ ht))

end Lorentz.Geometry
