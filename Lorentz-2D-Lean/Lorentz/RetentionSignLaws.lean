module

public import Lorentz.RetentionBondPartition

@[expose] public section

namespace Lorentz.Geometry

open Function

theorem orbit_reverse_geometry (ω : Config) (e : Dart) (n : ℤ) :
    (orbit ω e n).reverse = orbit ω e.reverse (-n) := by
  let rev : Equiv.Perm Dart := ⟨Dart.reverse, Dart.reverse, Dart.reverse_reverse, Dart.reverse_reverse⟩
  have hc : SemiconjBy rev (successor ω) (successor ω)⁻¹ :=
    Equiv.ext fun d => reverse_successor ω d
  have hp := hc.zpow_right n
  rw [inv_zpow'] at hp
  exact Equiv.congr_fun hp e

/-- The retained halves are based at the two orientations of the
same physical cut bond. The future is a past of the reversed ray. -/
structure CutRetentions (ω : Config) (cut : Dart) where
  past : PastRetention ω cut
  future : PastRetention ω cut.reverse

namespace CutRetentions

variable {ω : Config} {cut : Dart} (R : CutRetentions ω cut)

def retainedTime (i : ℤ) : Prop := R.past.kept i ∨ R.future.kept (-i)

theorem reverse_orbit_bond_injective (h : Injective (fun i : ℤ => (orbit ω cut i).bond)) :
    Injective (fun i : ℤ => (orbit ω cut.reverse i).bond) := by
  intro a b hab
  change (orbit ω cut.reverse a).bond = (orbit ω cut.reverse b).bond at hab
  have ha := orbit_reverse_geometry ω cut (-a)
  have hb := orbit_reverse_geometry ω cut (-b)
  simp only [neg_neg] at ha hb
  rw [← ha, ← hb, Dart.bond_reverse, Dart.bond_reverse] at hab
  exact neg_injective (h hab)

def omittedTrail (hbond : Injective (fun i : ℤ => (orbit ω cut i).bond)) :
    Bool × ℕ → ClosedBondTrail
  | (false,j) => R.past.gapTrail hbond j
  | (true,j) => R.future.gapTrail (reverse_orbit_bond_injective hbond) j

theorem mem_omittedTrail_iff {hbond : Injective (fun i : ℤ => (orbit ω cut i).bond)}
    (c : Bool × ℕ) (i : ℤ) :
    (orbit ω cut i).bond ∈ (R.omittedTrail hbond c).bonds ↔
      if c.1 then R.future.inGap c.2 (-i) else R.past.inGap c.2 i := by
  rcases c with ⟨flag,j⟩
  cases flag with
  | false =>
    change _ ↔ R.past.inGap j i
    rw [omittedTrail, R.past.mem_gapTrail_bonds]
    constructor
    · rintro ⟨k,hk,he⟩
      rwa [hbond he] at hk
    · exact fun h => ⟨i,h,rfl⟩
  | true =>
    change _ ↔ R.future.inGap j (-i)
    rw [← Dart.bond_reverse (orbit ω cut i), orbit_reverse_geometry,
      omittedTrail, R.future.mem_gapTrail_bonds]
    have hb := reverse_orbit_bond_injective hbond
    constructor
    · rintro ⟨k,hk,he⟩
      rwa [hb he] at hk
    · exact fun h => ⟨-i,h,rfl⟩

private theorem inGap_negative {e : Dart} (P : PastRetention ω e) {j : ℕ} {i : ℤ}
    (hi : P.inGap j i) : i < 0 := (hi.2.trans_le ((P.time_le j).trans (by omega)))

private theorem kept_nonpos {e : Dart} (P : PastRetention ω e) {i : ℤ}
    (hi : P.kept i) : i ≤ 0 := by
  obtain ⟨k,rfl⟩ := hi
  exact (P.time_le k).trans (by omega)

theorem omitted_not_retained (hbond : Injective (fun i : ℤ => (orbit ω cut i).bond))
    {c : Bool × ℕ} {i : ℤ} (hm : (orbit ω cut i).bond ∈ (R.omittedTrail hbond c).bonds) :
    ¬ R.retainedTime i := by
  rw [R.mem_omittedTrail_iff] at hm
  rcases c with ⟨flag,j⟩
  rcases flag with _ | _
  · change R.past.inGap j i at hm
    rintro (hp | hf)
    · exact R.past.not_kept_of_inGap hm hp
    · have h₁ := inGap_negative R.past hm
      have h₂ := kept_nonpos R.future hf
      omega
  · change R.future.inGap j (-i) at hm
    rintro (hp | hf)
    · have h₁ := inGap_negative R.future hm
      have h₂ := kept_nonpos R.past hp
      omega
    · exact R.future.not_kept_of_inGap hm hf

/-- Every physical bond of the original double ray belongs to the
retained ray or to exactly one of the actual omitted trails. Both
copies of the marked cut are retained. -/
theorem ray_bond_partition (hbond : Injective (fun i : ℤ => (orbit ω cut i).bond)) (i : ℤ) :
    R.retainedTime i ∨ ∃! c, (orbit ω cut i).bond ∈ (R.omittedTrail hbond c).bonds := by
  by_cases hi : i ≤ 0
  · rcases R.past.time_partition hi with hp | ⟨j,hj,huniq⟩
    · exact Or.inl (Or.inl hp)
    · right
      refine ⟨(false,j), (R.mem_omittedTrail_iff _ _).2 hj, ?_⟩
      rintro ⟨flag,k⟩ hk
      rw [R.mem_omittedTrail_iff] at hk
      cases flag
      · exact congrArg (fun k => (false,k)) (huniq k hk)
      · have h := inGap_negative R.future (show R.future.inGap k (-i) from hk)
        omega
  · rcases R.future.time_partition (show -i ≤ 0 by omega) with hf | ⟨j,hj,huniq⟩
    · exact Or.inl (Or.inr hf)
    · right
      refine ⟨(true,j), (R.mem_omittedTrail_iff _ _).2 hj, ?_⟩
      rintro ⟨flag,k⟩ hk
      rw [R.mem_omittedTrail_iff] at hk
      cases flag
      · have h := inGap_negative R.past (show R.past.inGap k i from hk)
        omega
      · exact congrArg (fun k => (true,k)) (huniq k hk)

end CutRetentions

/-- A single-owner countable contour sum. It is enough to know the
finiteness of nonzero old contributions, since any new contribution
comes from the old support or the unique spare-bond owner. -/
theorem finsum_contour_corrected_step {ι : Type*} (trail : ι → ClosedBondTrail)
    {e f : Dart} (hjoin : e.head = f.tail) (hne : f.direction ≠ e.direction.opposite)
    (he : ∀ c, e.bond ∉ (trail c).bonds) (hf : ∀ c, f.bond ∉ (trail c).bonds)
    (hfinite : (Function.support fun c => (trail c).index (leftDualFace e)).Finite)
    (retained : Bool)
    (hown : f.direction = e.direction →
      if retained then ∀ c, (⟨f.tail,e.direction.quarterTurn⟩ : Dart).bond ∉ (trail c).bonds
      else ∃! c, (⟨f.tail,e.direction.quarterTurn⟩ : Dart).bond ∈ (trail c).bonds) :
    (if f.direction = e.direction then (1 : ZMod 2) else 0) +
      ((∑ᶠ c, (trail c).index (leftDualFace e)) + ∑ᶠ c, (trail c).index (leftDualFace f)) =
      if f.direction = e.direction ∧ retained = true then 1 else 0 := by
  classical
  let A := fun c => (trail c).index (leftDualFace e)
  let B := fun c => (trail c).index (leftDualFace f)
  let D := fun c => (trail c).passageCross e f
  have hpoint (c : ι) : A c + B c = D c :=
    (trail c).index_pair_walk_step hjoin hne (he c) (hf c)
  have hB : B = fun c => A c + D c := by
    funext c
    rw [← hpoint, ← add_assoc, zmodTwo_add_self, zero_add]
  change (if f.direction = e.direction then 1 else 0) + ((∑ᶠ c, A c) + ∑ᶠ c, B c) = _
  have hsum (hD : (Function.support D).Finite) :
      (∑ᶠ c, A c) + ∑ᶠ c, B c = ∑ᶠ c, D c := by
    rw [hB, finsum_add_distrib hfinite hD, ← add_assoc, zmodTwo_add_self, zero_add]
  by_cases hs : f.direction = e.direction
  · specialize hown hs
    change (if retained then _ else _) at hown
    cases retained with
    | true =>
      simp only [ite_true] at hown
      have hz : D = 0 := by
        funext c
        simp [D, ClosedBondTrail.passageCross, ClosedBondTrail.portBit, hs, hown c]
      rw [hsum (by simp [hz]), hz]
      simp [hs]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hown
      obtain ⟨c,hc,hu⟩ := hown
      have hn (b : ι) (hb : b ≠ c) : D b = 0 := by
        simp [D, ClosedBondTrail.passageCross, ClosedBondTrail.portBit, hs,
          show ¬ _ from fun h => hb (hu b h)]
      have hfD : (Function.support D).Finite := (Set.finite_singleton c).subset (by
        intro b hb
        exact by_contra fun h => hb (hn b h))
      rw [hsum hfD, finsum_eq_single D c hn]
      simp [D, ClosedBondTrail.passageCross, ClosedBondTrail.portBit, hs, hc, zmodTwo_add_self]
  · have hz : D = 0 := by
      funext c
      simp [D, ClosedBondTrail.passageCross, hs]
    rw [hsum (by simp [hz]), hz]
    simp [hs]

end Lorentz.Geometry
