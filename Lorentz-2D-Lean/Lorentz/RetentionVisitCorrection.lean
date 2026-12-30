module

public import Lorentz.RetentionMovingCut

@[expose] public section

namespace Lorentz.Geometry

open Function

open scoped Classical in
/-- At a cut shifted past an actual visit, use a common retained stretch
containing that visit and any other visit to its vertex. The at-most-two
visit bound then makes the transferred transverse contact unique. -/
theorem transferredCrossing_at_physical_visit (ω : Config) (root : Dart) (kept : Set ℤ)
    (k : ℤ)
    (hkeep : ∀ i, (orbit ω root i).tail = (orbit ω root (k+1)).tail →
      i-1 ∈ kept ∧ i ∈ kept)
    (hcap : ∀ i j, i ≠ k+1 → j ≠ k+1 →
      (orbit ω root i).tail = (orbit ω root (k+1)).tail →
      (orbit ω root j).tail = (orbit ω root (k+1)).tail → i = j) :
    (∑ᶠ z, transferredCrossingBit (RetainedCrossing ω root kept) k z) =
      if ω (orbit ω root (k+1)).tail = Pairing.straight ∧
        ∃ i ≠ k+1, (orbit ω root i).tail = (orbit ω root (k+1)).tail then 1 else 0 := by
  classical
  let T := fun z : ℤ × ℤ => RetainedCrossing ω root kept z ∧ (z.1 = k+1 ∨ z.2 = k+1)
  let good := ω (orbit ω root (k+1)).tail = Pairing.straight ∧
    ∃ i ≠ k+1, (orbit ω root i).tail = (orbit ω root (k+1)).tail
  change (∑ᶠ z, if T z then (1 : ZMod 2) else 0) = if good then 1 else 0
  have read (z : ℤ × ℤ) (hz : T z) :
      good ∧ ∃ i, i ≠ k+1 ∧ (orbit ω root i).tail = (orbit ω root (k+1)).tail ∧
        z = (min i (k+1), max i (k+1)) := by
    rcases hz with ⟨⟨hord,hv,hs,_,_,_,_⟩,hz | hz⟩
    · have hn : z.2 ≠ k+1 := by omega
      have he : (orbit ω root z.2).tail = (orbit ω root (k+1)).tail := by rw [← hz, hv]
      refine ⟨⟨by rwa [← hz],z.2,hn,he⟩,z.2,hn,he,Prod.ext ?_ ?_⟩
      · rw [min_eq_right (by omega),hz]
      · rw [max_eq_left (by omega)]
    · have hn : z.1 ≠ k+1 := by omega
      have he : (orbit ω root z.1).tail = (orbit ω root (k+1)).tail := by rwa [← hz]
      refine ⟨⟨he ▸ hs,z.1,hn,he⟩,z.1,hn,he,Prod.ext ?_ ?_⟩
      · rw [min_eq_left (by omega)]
      · rw [max_eq_right (by omega),hz]
  by_cases hgood : good
  · obtain ⟨hs,i,hi,hv⟩ := hgood
    let z := (min i (k+1), max i (k+1))
    have hm := hkeep (k+1) rfl
    have hother := hkeep i hv
    have hz : T z := by
      rcases lt_or_gt_of_ne hi with hl | hh
      · dsimp only [T,z]
        rw [min_eq_left hl.le, max_eq_right hl.le]
        exact ⟨⟨hl,hv,hv.symm ▸ hs,hother.1,hother.2,hm.1,hm.2⟩,Or.inr rfl⟩
      · dsimp only [T,z]
        rw [min_eq_right hh.le, max_eq_left hh.le]
        exact ⟨⟨hh,hv.symm,hs,hm.1,hm.2,hother.1,hother.2⟩,Or.inl rfl⟩
    have hu (q : ℤ × ℤ) (hq : q ≠ z) : ¬ T q := by
      intro ht
      obtain ⟨_,j,hj,hjv,he⟩ := read q ht
      exact hq (by rwa [hcap j i hj hi hjv hv] at he)
    rw [finsum_eq_single (fun q => if T q then (1 : ZMod 2) else 0) z
      (fun q hq => ite_eq_right (hu q hq)), ite_eq_left hz]
    exact (ite_eq_left ⟨hs,i,hi,hv⟩).symm
  · have hz (z : ℤ × ℤ) : ¬ T z := fun hz => hgood (read z hz).1
    simp [hz,hgood]

theorem orbit_direction_at_straight (ω : Config) (root : Dart) (i : ℤ)
    (h : ω (orbit ω root (i+1)).tail = Pairing.straight) :
    (orbit ω root (i+1)).direction = (orbit ω root i).direction := by
  have he : orbit ω root (i+1) = successor ω (orbit ω root i) := by
    rw [add_comm i 1, ← orbit_shift_geometry]
    simp [orbit]
  rw [he] at h ⊢
  rw [successor_tail] at h
  change (ω (orbit ω root i).head).mate (orbit ω root i).direction.opposite = _
  rw [h]
  exact Direction.opposite_opposite _

/-- At a straight physical visit the perpendicular spare bond belongs
to the original ray exactly when there is a second visit at the site. -/
theorem spare_bond_on_ray_iff_second_visit (ω : Config) (root : Dart) (k : ℤ)
    (hb : Injective fun i : ℤ => (orbit ω root i).bond)
    (hs : ω (orbit ω root (k+1)).tail = Pairing.straight) :
    (∃ i : ℤ, (orbit ω root i).bond =
      (⟨(orbit ω root (k+1)).tail,(orbit ω root k).direction.quarterTurn⟩ : Dart).bond) ↔
      ∃ i ≠ k+1, (orbit ω root i).tail = (orbit ω root (k+1)).tail := by
  let v := (orbit ω root (k+1)).tail
  let p := (orbit ω root k).direction
  let spare : Dart := ⟨v,p.quarterTurn⟩
  have hdir : (orbit ω root (k+1)).direction = p := orbit_direction_at_straight ω root k hs
  have he : (orbit ω root k).head = v := orbit_head_geometry ω root k
  have hleft : p ≠ p.quarterTurn := by cases p <;> decide
  have hop : p ≠ p.quarterTurn.opposite := by cases p <;> decide
  change (∃ i : ℤ, (orbit ω root i).bond = spare.bond) ↔ _
  constructor
  · rintro ⟨i,hi⟩
    rcases (Dart.bond_eq_iff _ _).mp hi with hf | hr
    · refine ⟨i,?_,by simpa only [spare,v] using congrArg Dart.tail hf⟩
      intro h
      subst i
      have q := congrArg Dart.direction hf
      exact hleft (hdir.symm.trans q)
    · have hv : (orbit ω root i).head = v := by rw [hr, Dart.head_reverse]
      refine ⟨i+1,?_,(orbit_head_geometry ω root i).symm.trans hv⟩
      intro h
      have hiK : i = k := by omega
      subst i
      exact hop (congrArg Dart.direction hr)
  · rintro ⟨i,hi,hv⟩
    let q := (orbit ω root i).direction
    have hqp : q ≠ p := by
      intro h
      exact hi (hb (congrArg Dart.bond (Dart.ext hv (h.trans hdir.symm))))
    have hqop : q ≠ p.opposite := by
      intro h
      have heq : orbit ω root i = (orbit ω root k).reverse := Dart.ext (hv.trans he.symm) h
      have hk : i = k := hb (by change (orbit ω root i).bond = (orbit ω root k).bond; rw [heq, Dart.bond_reverse])
      have : p = p.opposite := by simpa [q,p,hk] using h
      exact (show ∀ a : Direction, a ≠ a.opposite from by decide) p this
    have hports (a b : Direction) :
        b ≠ a → b ≠ a.opposite → b = a.quarterTurn ∨ b = a.quarterTurn.opposite := by
      cases a <;> cases b <;> decide
    have hpair := hports p q hqp hqop
    rcases hpair with h | h
    · exact ⟨i, congrArg Dart.bond (Dart.ext hv h)⟩
    · have htail : (orbit ω root ((i-1)+1)).tail = v := by rwa [sub_add_cancel]
      have hstraight : ω (orbit ω root ((i-1)+1)).tail = Pairing.straight := by rwa [htail]
      have hj := orbit_direction_at_straight ω root (i-1) hstraight
      rw [sub_add_cancel] at hj
      have hr : (orbit ω root (i-1)).reverse = spare := Dart.ext (by
        change (orbit ω root (i-1)).head = v
        rw [orbit_head_geometry, sub_add_cancel]
        exact hv) (by
          change (orbit ω root (i-1)).direction.opposite = p.quarterTurn
          rw [← hj]
          change q.opposite = _
          rw [h,Direction.opposite_opposite])
      exact ⟨i-1, by rw [← Dart.bond_reverse (orbit ω root (i-1)), hr]⟩

/-- Move the cut once on a common retained ray whose kept stretch
contains both physical passages at the joint vertex. The stochastic
extension theorem supplies this stretch and the finite supports. -/
theorem CutRetentions.sign_successor_on_common_stretch {ω : Config} {e : Dart}
    (R : CutRetentions ω e) (hb : Injective fun i : ℤ => (orbit ω e i).bond)
    (hsurv : ¬ Periodic ω e)
    (hunique : ∀ d, ¬ Periodic ω d → SameTrajectory ω e d)
    (hkeep : ∀ i, (orbit ω e i).tail = (orbit ω e 1).tail →
      R.retainedTime (i-1) ∧ R.retainedTime i)
    (hcap : ∀ i j, i ≠ 1 → j ≠ 1 →
      (orbit ω e i).tail = (orbit ω e 1).tail →
      (orbit ω e j).tail = (orbit ω e 1).tail → i = j)
    (hcrossOld : (support (cutCrossingBit (RetainedCrossing ω e {i | R.retainedTime i}) 0)).Finite)
    (hcrossNew : (support (cutCrossingBit (RetainedCrossing ω e {i | R.retainedTime i}) 1)).Finite)
    (hfinite : (support fun c => (R.contours hb c).index (leftDualFace e)).Finite) :
    retentionSignBit (R.contours hb) (successor ω e)
      (∑ᶠ z, cutCrossingBit (RetainedCrossing ω e {i | R.retainedTime i}) 1 z) =
    retentionSignBit (R.contours hb) e
      (∑ᶠ z, cutCrossingBit (RetainedCrossing ω e {i | R.retainedTime i}) 0 z) := by
  classical
  let f := successor ω e
  let d : Dart := ⟨f.tail,e.direction.quarterTurn⟩
  let kept := {i | R.retainedTime i}
  let cross := RetainedCrossing ω e kept
  let marked := ∃ i, R.retainedTime i ∧ (orbit ω e i).bond = d.bond
  have h₀ : orbit ω e 0 = e := by simp [orbit]
  have h₁ : orbit ω e 1 = f := by simp [orbit,f]
  have hmate (hs : f.direction = e.direction) : ω f.tail = Pairing.straight := by
    have hh : (ω e.head).mate e.direction.opposite = e.direction := hs
    rw [show f.tail = e.head from rfl]
    have aux (q : Pairing) (p : Direction) : q.mate p.opposite = p → q = .straight := by
      cases q <;> cases p <;> decide
    exact aux _ _ hh
  have hstraight (hs : ω f.tail = Pairing.straight) : f.direction = e.direction := by
    rw [← h₁, ← h₀]
    exact orbit_direction_at_straight ω e 0 (h₁.symm ▸ hs)
  have hmarked (hs : ω f.tail = Pairing.straight) :
      marked ↔ ∃ i ≠ 1, (orbit ω e i).tail = (orbit ω e 1).tail := by
    have hsp := spare_bond_on_ray_iff_second_visit ω e 0 hb (h₁.symm ▸ hs)
    rw [zero_add, h₀, h₁] at hsp
    constructor
    · rintro ⟨i,_,hi⟩
      simpa only [h₁] using hsp.mp ⟨i,hi⟩
    · intro h
      rw [h₁] at h
      obtain ⟨i,hi⟩ := hsp.mpr h
      have hav := (Dart.bond_eq_iff _ _).mp hi
      refine ⟨i,?_,hi⟩
      rcases hav with ha | ha
      · have ht : (orbit ω e i).tail = (orbit ω e 1).tail := by rw [ha,h₁]
        exact (hkeep i ht).2
      · have ht : (orbit ω e (i+1)).tail = (orbit ω e 1).tail := by
          rw [← orbit_head_geometry, ha, Dart.head_reverse, h₁]
        simpa only [add_sub_cancel_right] using (hkeep (i+1) ht).1
  have hnone (a : Dart) (ha : ∃ i, R.retainedTime i ∧ (orbit ω e i).bond = a.bond) :
      ∀ c, a.bond ∉ (R.contours hb c).bonds := by
    have h := R.actual_bond_partition hb hsurv hunique a
    rwa [ite_eq_left ha] at h
  have hown : if decide marked then ∀ c, d.bond ∉ (R.contours hb c).bonds
    else ∃! c, d.bond ∈ (R.contours hb c).bonds := by
    have h := R.actual_bond_partition hb hsurv hunique d
    simpa [marked] using h
  have htransfer := transferredCrossing_at_physical_visit ω e kept 0 hkeep hcap
  have htransfer' : (∑ᶠ z, transferredCrossingBit cross 0 z) =
      if f.direction = e.direction ∧ decide marked = true then 1 else 0 := by
    rw [htransfer]
    simp only [zero_add, decide_eq_true_eq]
    apply if_congr ?_ rfl rfl
    rw [h₁]
    exact ⟨fun ⟨a,b⟩ => ⟨hstraight a,(hmarked a).mpr (h₁ ▸ b)⟩,
      fun ⟨a,b⟩ => ⟨hmate a,h₁ ▸ (hmarked (hmate a)).mp b⟩⟩
  have hkeep₀ : R.retainedTime 0 := (hkeep 1 rfl).1
  have hkeep₁ : R.retainedTime 1 := (hkeep 1 rfl).2
  exact retentionSignBit_successor (R.contours hb) ω e cross 0 (fun z hz => hz.1)
    hcrossOld hcrossNew (hnone e ⟨0,hkeep₀,congrArg Dart.bond h₀⟩)
    (hnone f ⟨1,hkeep₁,congrArg Dart.bond h₁⟩) hfinite _ (fun _ => hown) htransfer'

end Lorentz.Geometry
