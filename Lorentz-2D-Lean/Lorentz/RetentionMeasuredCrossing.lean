module

public import Lorentz.RetentionMeasuredContours

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry Function
open scoped Classical

theorem orbit_visit_cap {ω : Config} {e : Dart} (he : ¬ Periodic ω e) :
    ∀ a b c : ℤ, a ≠ c → b ≠ c →
      (orbit ω e a).tail = (orbit ω e c).tail →
      (orbit ω e b).tail = (orbit ω e c).tail → a = b := by
  intro a b c hac hbc ha hb
  by_contra hab
  let S := {t : ℤ | (orbit ω e t).tail = (orbit ω e c).tail}
  have hF : S.Finite := by simpa [S] using finite_orbit_visits he {(orbit ω e c).tail}
  have hs : ({a,b,c} : Set ℤ) ⊆ S := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact ha
    · exact hb
    · rfl
  have hc := Set.ncard_le_ncard hs hF
  rw [Set.ncard_insert_of_notMem (by simp [hab,hac]), Set.ncard_pair hbc] at hc
  have hmax := card_orbit_visits_le_two he (orbit ω e c).tail
  change S.ncard ≤ 2 at hmax
  omega

private theorem straight_iff_directions (ω : Config) (e : Dart) (i : ℤ) :
    ω (orbit ω e i).tail = .straight ↔
      (orbit ω e i).direction = (orbit ω e (i-1)).direction := by
  have hs : orbit ω e i = successor ω (orbit ω e (i-1)) := by
    rw [← orbit_add_one,sub_add_cancel]
  conv =>
    lhs
    rw [hs, successor_tail]
  conv =>
    rhs
    lhs
    rw [hs]
  change ω (orbit ω e (i-1)).head = .straight ↔
    (ω (orbit ω e (i-1)).head).mate (orbit ω e (i-1)).direction.opposite =
      (orbit ω e (i-1)).direction
  generalize ω (orbit ω e (i-1)).head = b
  generalize (orbit ω e (i-1)).direction = d
  cases b <;> cases d <;> decide

private theorem transverse_directions {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {a b : ℤ} (hab : a ≠ b) (hv : (orbit ω e a).tail = (orbit ω e b).tail)
    (hs : ω (orbit ω e a).tail = .straight) :
    (orbit ω e a).direction ≠ (orbit ω e.reverse (1-b)).direction ∧
    (orbit ω e a).direction ≠ (orbit ω e.reverse (1-b)).direction.opposite := by
  have hr : (orbit ω e (b-1)).reverse = orbit ω e.reverse (1-b) := by
    simpa only [neg_sub] using orbit_reverse_geometry ω e (b-1)
  have hp : (orbit ω e b).direction = (orbit ω e (b-1)).direction :=
    (straight_iff_directions ω e b).mp (hv ▸ hs)
  constructor
  · intro h
    have hh : passagePort ω e a false = passagePort ω e b true :=
      Dart.ext (hv.trans (passagePort_tail ω e b true).symm) (by
        change (orbit ω e a).direction = (orbit ω e (b-1)).reverse.direction
        rwa [hr])
    have := congrArg Prod.snd (@passagePort_injective ω e he (a,false) (b,true) hh)
    contradiction
  · intro h
    rw [← hr] at h
    change (orbit ω e a).direction = (orbit ω e (b-1)).direction.opposite.opposite at h
    rw [Direction.opposite_opposite, ← hp] at h
    exact hab (orbit_bond_injective he (congrArg Dart.bond (Dart.ext hv h)))

private theorem retainedCrossTerm_eq_cutCrossingBit {ω : Config} {e : Dart}
    (R : CutRetentions ω e) (he : ¬ Periodic ω e) (i j : ℕ) :
    retainedCrossTerm ω e R.past.time R.future.time (i,j) =
      cutCrossingBit (RetainedCrossing ω e {t | R.retainedTime t}) 0
        (R.past.time i,1-R.future.time j) := by
  let a := R.past.time i
  let b := 1-R.future.time j
  have ha : a ≤ 0 := (R.past.time_le i).trans (by omega)
  have hb : 0 < b := by
    have := R.future.time_le j
    dsimp [b]
    omega
  have hba : 0 < 1-a := by omega
  have hr : (orbit ω e.reverse (R.future.time j)).tail = (orbit ω e b).tail := by
    simpa only [sub_sub_cancel, b] using reverse_visit_vertex ω e b
  by_cases hv : (orbit ω e a).tail = (orbit ω e b).tail
  · have hp := R.past.shared_visit_no_skip i hb hv.symm
        (fun x y hx hy => orbit_visit_cap he x y b hx hy)
    have hrev : ¬ Periodic ω e.reverse := (periodic_reverse ω e).not.mpr he
    have hm := R.future.shared_visit_no_skip j hba
        ((reverse_visit_vertex ω e a).trans (hv.trans hr.symm))
        (fun x y hx hy => orbit_visit_cap hrev x y (1-a) hx hy)
    have hk : a-1 ∈ {t | R.retainedTime t} ∧ a ∈ {t | R.retainedTime t} ∧
        b-1 ∈ {t | R.retainedTime t} ∧ b ∈ {t | R.retainedTime t} := by
      refine ⟨Or.inl ⟨i+1, by omega⟩, Or.inl ⟨i,rfl⟩, Or.inr ⟨j,by simp [b]⟩,
        Or.inr ⟨j+1,by omega⟩⟩
    have hprev : R.past.time (i+1) = a-1 := by omega
    have hprevRev : R.future.time (j+1) = R.future.time j-1 := by omega
    have hdir : (orbit ω e a).direction = (orbit ω e (R.past.time (i+1))).direction ↔
        ω (orbit ω e a).tail = .straight := by
      rw [hprev]
      exact (straight_iff_directions ω e a).symm
    have hdirRev : (orbit ω e.reverse (R.future.time j)).direction =
        (orbit ω e.reverse (R.future.time (j+1))).direction ↔
        ω (orbit ω e b).tail = .straight := by
      rw [hprevRev, ← hr]
      exact (straight_iff_directions ω e.reverse (R.future.time j)).symm
    suffices (if (orbit ω e a).tail = (orbit ω e.reverse (R.future.time j)).tail ∧
        ((orbit ω e a).direction = (orbit ω e (R.past.time (i+1))).direction) ∧
        ((orbit ω e.reverse (R.future.time j)).direction =
          (orbit ω e.reverse (R.future.time (j+1))).direction) ∧
        (orbit ω e a).direction ≠ (orbit ω e.reverse (R.future.time j)).direction ∧
        (orbit ω e a).direction ≠ (orbit ω e.reverse (R.future.time j)).direction.opposite
        then (1 : ZMod 2) else 0) =
      (if RetainedCrossing ω e {t | R.retainedTime t} (a,b) ∧ a ≤ 0 ∧ 0 < b
        then 1 else 0) by
      simpa only [retainedCrossTerm,retainedPassageCross,cutCrossingBit] using this
    simp only [hdir, hdirRev, hr, ← hv]
    by_cases hs : ω (orbit ω e a).tail = .straight
    · have ht := transverse_directions he (show a ≠ b by omega) hv hs
      have hj : 1-b = R.future.time j := by simp [b]
      rw [hj] at ht
      have hc : RetainedCrossing ω e {t | R.retainedTime t} (a,b) :=
        ⟨by omega,hv,hs,hk⟩
      simp [hs,ht.1,ht.2,hc,ha,hb]
    · have hc : ¬ RetainedCrossing ω e {t | R.retainedTime t} (a,b) :=
        fun hh => hs hh.2.2.1
      simp [hs,hc]
  · have hc : ¬ RetainedCrossing ω e {t | R.retainedTime t} (a,b) :=
      fun hh => hv hh.2.1
    have hn : (orbit ω e a).tail ≠ (orbit ω e.reverse (R.future.time j)).tail := by
      rwa [hr]
    change ¬ RetainedCrossing ω e {t | R.retainedTime t} (R.past.time i,1-R.future.time j) at hc
    change (orbit ω e (R.past.time i)).tail ≠ _ at hn
    simp only [retainedCrossTerm,retainedPassageCross,hn,false_and,ite_false,
      cutCrossingBit,hc]

theorem retainedCrossTerm_finsum_compat {ω : Config} {e : Dart}
    (R : CutRetentions ω e) (he : ¬ Periodic ω e) :
    (∑ᶠ ij, retainedCrossTerm ω e R.past.time R.future.time ij) =
      ∑ᶠ z, cutCrossingBit (RetainedCrossing ω e {t | R.retainedTime t}) 0 z := by
  let A := retainedCrossTerm ω e R.past.time R.future.time
  let B := cutCrossingBit (RetainedCrossing ω e {t | R.retainedTime t}) 0
  let encode (ij : ℕ × ℕ) := (R.past.time ij.1,1-R.future.time ij.2)
  have hval (ij : ℕ × ℕ) : A ij = B (encode ij) :=
    retainedCrossTerm_eq_cutCrossingBit R he ij.1 ij.2
  have hI : Injective encode := by
    intro a b h
    apply Prod.ext
    · exact R.past.time_strictAnti.injective (congrArg Prod.fst h)
    · apply R.future.time_strictAnti.injective
      have hh := congrArg Prod.snd h
      change 1-R.future.time a.2 = 1-R.future.time b.2 at hh
      omega
  have hbij : Set.BijOn encode (support A) (support B) := by
    refine ⟨fun ij hij => ?_, hI.injOn, ?_⟩
    · change B (encode ij) ≠ 0
      rwa [← hval]
    · rintro ⟨a,b⟩ hz
      have hc : RetainedCrossing ω e {t | R.retainedTime t} (a,b) ∧ a ≤ 0 ∧ 0 < b := by
        by_contra hn
        exact hz (by simp [B,cutCrossingBit,hn])
      obtain ⟨⟨_,hv,_,_,ha,hb,_⟩,hle,hpos⟩ := hc
      have hap : R.past.kept a := by
        rcases ha with h | ⟨i,hi⟩
        · exact h
        · have hle' := R.future.time_le i
          have haz : a = 0 := by omega
          exact ⟨0,R.past.zero.trans haz.symm⟩
      have hbm : R.future.kept (1-b) := by
        rcases hb with ⟨j,hj⟩ | ⟨j,hj⟩
        · have hj' := R.past.time_le j
          change R.past.time j = b-1 at hj
          have hb₁ : b = 1 := by omega
          exact ⟨0,by rw [R.future.zero,hb₁]; rfl⟩
        · change R.future.time j = -(b-1) at hj
          exact ⟨j,by omega⟩
      obtain ⟨i,hi⟩ := hap
      obtain ⟨j,hj⟩ := hbm
      have hh : encode (i,j) = (a,b) := Prod.ext hi (by change 1-R.future.time j = b; omega)
      refine ⟨(i,j),?_,hh⟩
      change A (i,j) ≠ 0
      rwa [hval,hh]
  simpa only [finsum_mem_support] using
    (finsum_mem_eq_of_bijOn encode hbij (f := A) (g := B) (fun ij _ => hval ij))

end Lorentz.UniqueRay
