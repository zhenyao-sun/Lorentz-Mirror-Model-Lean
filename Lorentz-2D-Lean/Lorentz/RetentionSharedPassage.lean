module

public import Lorentz.RetentionMidpointProbe

@[expose] public section

namespace Lorentz.Geometry
open Function

namespace PastRetention

variable {ω : Config} {cut : Dart}

/-- At a supplied opposite-half contact, a kept outgoing occurrence
cannot use a shortcut. Such a shortcut would give a third distinct
physical visit at the same vertex. -/
theorem shared_visit_no_skip (P : PastRetention ω cut) (n : ℕ) {opposite : ℤ}
    (hop : 0 < opposite)
    (hshared : (orbit ω cut opposite).tail = (orbit ω cut (P.time n)).tail)
    (hcap : ∀ i j, i ≠ opposite → j ≠ opposite →
      (orbit ω cut i).tail = (orbit ω cut opposite).tail →
      (orbit ω cut j).tail = (orbit ω cut opposite).tail → i = j) :
    P.time (n+1) + 1 = P.time n := by
  have hvisit : (orbit ω cut (P.time (n+1)+1)).tail = (orbit ω cut (P.time n)).tail := by
    rw [← orbit_head_geometry, P.joined]
  have h₁ := P.time_le n
  have h₂ := P.time_le (n+1)
  exact hcap _ _ (by omega) (by omega) (hvisit.trans hshared.symm) hshared.symm

/-- At a vertex shared across the original cut, keeping either
physical bond of the past passage keeps both. A skipped interval
based here would require another visit in the same half, which the
two-visit condition excludes. -/
theorem shared_visit_kept_iff (P : PastRetention ω cut) {i opposite : ℤ}
    (hi : i ≤ 0) (hop : 0 < opposite)
    (hshared : (orbit ω cut opposite).tail = (orbit ω cut i).tail)
    (hcap : ∀ a b, a ≠ opposite → b ≠ opposite →
      (orbit ω cut a).tail = (orbit ω cut opposite).tail →
      (orbit ω cut b).tail = (orbit ω cut opposite).tail → a = b) :
    P.kept (i-1) ↔ P.kept i := by
  constructor
  · rintro ⟨n,hn⟩
    have hnpos : 0 < n := by
      by_contra! h
      have hz : n = 0 := by omega
      rw [hz,P.zero] at hn
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
    have hj : (orbit ω cut (P.time k)).tail = (orbit ω cut i).tail := by
      rw [← P.joined, orbit_head_geometry, hn, sub_add_cancel]
    have hid : P.time k = i := hcap _ _ (by have := P.time_le k; omega) (by omega)
      (hj.trans hshared.symm) hshared.symm
    exact ⟨k,hid⟩
  · rintro ⟨n,hn⟩
    have heq := P.shared_visit_no_skip n hop (by rwa [hn]) hcap
    exact ⟨n+1,by omega⟩

end PastRetention
theorem reverse_visit_vertex (ω : Config) (cut : Dart) (i : ℤ) :
    (orbit ω cut.reverse (1-i)).tail = (orbit ω cut i).tail := by
  have hr := orbit_reverse_geometry ω cut (i-1)
  rw [show -(i-1) = 1-i by omega] at hr
  rw [← hr]
  show (orbit ω cut (i-1)).head = (orbit ω cut i).tail
  rw [orbit_head_geometry, sub_add_cancel]

private theorem straight_of_direction_eq (ω : Config) (cut : Dart) (i : ℤ)
    (he : (orbit ω cut (i-1)).direction = (orbit ω cut i).direction) :
    ω (orbit ω cut i).tail = Pairing.straight := by
  have hsucc : orbit ω cut i = successor ω (orbit ω cut (i-1)) := by
    rw [show i = 1+(i-1) by omega, ← orbit_shift_geometry]
    simp [orbit]
  rw [hsucc, successor_tail]
  have hm : (ω (orbit ω cut (i-1)).head).mate (orbit ω cut (i-1)).direction.opposite =
      (orbit ω cut (i-1)).direction := by
    rw [hsucc] at he
    exact he.symm
  have aux (b : Pairing) (p : Direction) : b.mate p.opposite = p → b = .straight := by
    cases b <;> cases p <;> decide
  exact aux _ _ hm

/-- A corrected midpoint probe which contributes one reads an actual
transverse contact of the two retained passages. The positive
future visit is essential: the marked midpoint creates no extra
contact at the past endpoint. -/
theorem midpoint_probe_reads_physical_crossing {ω : Config} {cut : Dart}
    (R : CutRetentions ω cut)
    (hcap : ∀ a b c : ℤ, a ≠ c → b ≠ c →
      (orbit ω cut a).tail = (orbit ω cut c).tail →
      (orbit ω cut b).tail = (orbit ω cut c).tail → a = b)
    (n : ℕ) (h : midpointCrossingProbe cut R.past.outward R.future.keptBonds n = 1) :
    ∃ j > 0, RetainedCrossing ω cut {i | R.retainedTime i} (R.past.time n,j) := by
  classical
  let i := R.past.time n
  let probe : Dart :=
    ⟨(R.past.outward (n+1)).tail,(R.past.outward n).direction.quarterTurn⟩
  have hp : probe.tail = (orbit ω cut i).tail := R.past.joined n
  have hi : i ≤ 0 := (R.past.time_le n).trans (by omega)
  have hwrong : ¬ wrongCutEndpoint cut R.past.outward n := by
    intro hw
    simp [midpointCrossingProbe,hw] at h
  have ⟨hstraight,hkept⟩ :
      (R.past.outward (n+1)).direction = (R.past.outward n).direction ∧
        probe.bond ∈ R.future.keptBonds := by
    unfold midpointCrossingProbe crossingProbe at h
    rw [ite_eq_right hwrong] at h
    simpa using h
  obtain ⟨k,hk⟩ := hkept
  let q := R.future.time k
  have hq0 : q ≤ 0 := (R.future.time_le k).trans (by omega)
  have hrev := orbit_reverse_geometry ω cut (-q)
  simp only [neg_neg] at hrev
  have hbond : (orbit ω cut (-q)).bond = probe.bond := by
    rw [← hrev, Dart.bond_reverse] at hk
    exact hk
  obtain ⟨j,hj,hv,hport⟩ : ∃ j > 0,
      (orbit ω cut j).tail = (orbit ω cut i).tail ∧ (R.future.kept (1-j) ∨ R.future.kept (-j)) := by
    rcases (Dart.bond_eq_iff _ _).mp hbond with ha | ha
    · have hne : -q ≠ 0 := by
        intro hz
        have he : orbit ω cut (-q) = cut := by simp [hz,orbit]
        exact hwrong ⟨(congrArg Dart.tail (he.symm.trans ha)).symm,
          (congrArg Dart.bond (he.symm.trans ha)).symm⟩
      refine ⟨-q,by omega,(congrArg Dart.tail ha).trans hp,Or.inr ⟨k,?_⟩⟩
      simp [q]
    · have hh : (orbit ω cut (-q)).head = probe.tail := by rw [ha,Dart.head_reverse]
      refine ⟨-q+1,by omega,?_,Or.inl ⟨k,?_⟩⟩
      · rw [← orbit_head_geometry, hh,hp]
      · dsimp [q]
        omega
  have hjPast (a : ℤ) (ha : (orbit ω cut.reverse a).tail = (orbit ω cut.reverse (1-i)).tail) :
      (orbit ω cut (1-a)).tail = (orbit ω cut i).tail := by
    have hh := reverse_visit_vertex ω cut (1-a)
    rw [show 1-(1-a)=a by omega] at hh
    rw [← hh, ha, reverse_visit_vertex]
  have hcapRev (a b : ℤ) (ha : a ≠ 1-i) (hb : b ≠ 1-i)
      (hva : (orbit ω cut.reverse a).tail = (orbit ω cut.reverse (1-i)).tail)
      (hvb : (orbit ω cut.reverse b).tail = (orbit ω cut.reverse (1-i)).tail) : a = b := by
    have hh := hcap (1-a) (1-b) i (by omega) (by omega) (hjPast a hva) (hjPast b hvb)
    omega
  have hjRev : (orbit ω cut.reverse (1-i)).tail = (orbit ω cut.reverse (1-j)).tail := by
    rw [reverse_visit_vertex, reverse_visit_vertex, hv]
  have hcomplete := R.future.shared_visit_kept_iff (show 1-j ≤ 0 by omega)
    (show 0 < 1-i by omega) hjRev hcapRev
  rw [show 1-j-1 = -j by omega] at hcomplete
  have hf : R.future.kept (-j) ∧ R.future.kept (1-j) := by
    rcases hport with hh | hh
    · exact ⟨hcomplete.mpr hh,hh⟩
    · exact ⟨hh,hcomplete.mp hh⟩
  have hno := R.past.shared_visit_no_skip n hj hv (fun a b ha hb =>
    hcap a b j ha hb)
  have hS : ω (orbit ω cut i).tail = Pairing.straight := by
    apply straight_of_direction_eq
    have hip : i-1 = R.past.time (n+1) := by dsimp [i]; omega
    rw [hip]
    exact (show Function.Involutive Direction.opposite from Direction.opposite_opposite).injective hstraight
  refine ⟨j,hj,?_⟩
  exact ⟨by omega,hv.symm,hS,
    Or.inl ⟨n+1,by dsimp [i]; omega⟩,Or.inl ⟨n,rfl⟩,
    Or.inr (by simpa only [neg_sub] using hf.2),Or.inr hf.1⟩

private theorem dart_head_ne_tail (e : Dart) : e.head ≠ e.tail := by
  rcases e with ⟨⟨x,y⟩,p⟩
  cases p <;> simp [Dart.head, Direction.step]

/-- Every actual retained transverse contact split by the cut yields
its unique corrected probe on the retained past. -/
theorem physical_crossing_reads_midpoint_probe {ω : Config} {cut : Dart}
    (R : CutRetentions ω cut)
    (hb : Injective fun i : ℤ => (orbit ω cut i).bond)
    (hcap : ∀ a b c : ℤ, a ≠ c → b ≠ c →
      (orbit ω cut a).tail = (orbit ω cut c).tail →
      (orbit ω cut b).tail = (orbit ω cut c).tail → a = b)
    {i j : ℤ} (hi : i ≤ 0) (hj : 0 < j)
    (hcross : RetainedCrossing ω cut {v | R.retainedTime v} (i,j)) :
    ∃ n, R.past.time n = i ∧ midpointCrossingProbe cut R.past.outward R.future.keptBonds n = 1 := by
  classical
  obtain ⟨hij,hv,hS,hip,hir,hjp,hjr⟩ := hcross
  have hpi : R.past.kept i := by
    have hir' : R.past.kept i ∨ R.future.kept (-i) := hir
    rcases hir' with hp | ⟨k,hk⟩
    · exact hp
    · have hq := R.future.time_le k
      have he : i = 0 := by omega
      exact ⟨0,R.past.zero.trans he.symm⟩
  obtain ⟨n,hn⟩ := hpi
  have hno : R.past.time (n+1)+1 = i := by
    rw [← hn] at hv
    have hh := R.past.shared_visit_no_skip n hj hv.symm (fun a b ha hb => hcap a b j ha hb)
    exact hh.trans hn
  have hp : i-1 = R.past.time (n+1) := by omega
  have hstraight : (R.past.outward (n+1)).direction = (R.past.outward n).direction := by
    simp only [PastRetention.outward, Dart.reverse, ← hp, hn]
    have hdir := orbit_direction_at_straight ω cut (i-1) (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at hdir
    exact congrArg Direction.opposite hdir.symm
  let v := (orbit ω cut i).tail
  let a := (orbit ω cut i).direction
  let d : Dart := ⟨(R.past.outward (n+1)).tail,(R.past.outward n).direction.quarterTurn⟩
  have hdTail : d.tail = v := (R.past.joined n).trans (congrArg (fun k => (orbit ω cut k).tail) hn)
  have hdDir : d.direction = a.opposite.quarterTurn := by
    simp only [d, PastRetention.outward, Dart.reverse, hn]
    rfl
  have hDirJ : (orbit ω cut (j-1)).direction = (orbit ω cut j).direction := by
    have hh := orbit_direction_at_straight ω cut (j-1) (by rw [sub_add_cancel, ← hv]; exact hS)
    simpa only [sub_add_cancel] using hh.symm
  have hDirI : (orbit ω cut (i-1)).direction = a := by
    have hh := orbit_direction_at_straight ω cut (i-1) (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at hh
    exact hh.symm
  let q := (orbit ω cut j).direction
  have hqa : q ≠ a := by
    intro hh
    exact (ne_of_gt hij) (hb (congrArg Dart.bond (Dart.ext hv.symm hh)))
  have hqopp : q ≠ a.opposite := by
    intro hh
    have htail : (orbit ω cut j).tail = (orbit ω cut (i-1)).reverse.tail := by
      rw [Dart.reverse, orbit_head_geometry, sub_add_cancel, hv]
    have hdir : (orbit ω cut j).direction = (orbit ω cut (i-1)).reverse.direction := by
      rw [Dart.reverse]
      change q = (orbit ω cut (i-1)).direction.opposite
      rw [hDirI]
      exact hh
    have he := congrArg Dart.bond (Dart.ext htail hdir)
    rw [Dart.bond_reverse] at he
    have := hb he
    omega
  have hports (a q : Direction) :
      q ≠ a → q ≠ a.opposite →
        q = a.opposite.quarterTurn ∨ q = (a.opposite.quarterTurn).opposite := by
    cases a <;> cases q <;> decide
  have hQ {u : ℤ} (hu : 0 ≤ u) (hret : R.retainedTime u) : R.future.kept (-u) := by
    rcases hret with ⟨k,hk⟩ | hh
    · have hbound := R.past.time_le k
      have hz : u=0 := by omega
      exact ⟨0,by rw [hz,neg_zero,R.future.zero]⟩
    · exact hh
  have ⟨hkeep,hnot⟩ : d.bond ∈ R.future.keptBonds ∧ ¬ wrongCutEndpoint cut R.past.outward n := by
    rcases hports a q hqa hqopp with hqd | hqd
    · have he : orbit ω cut j = d := Dart.ext (hv.symm.trans hdTail.symm) (hqd.trans hdDir.symm)
      obtain ⟨k,hk⟩ := hQ hj.le hjr
      have hrev := orbit_reverse_geometry ω cut j
      refine ⟨⟨k,?_⟩,?_⟩
      · rw [hk, ← hrev, Dart.bond_reverse, he]
      · intro h
        have hb' : (orbit ω cut j).bond = (orbit ω cut 0).bond := by
          rw [he,show orbit ω cut 0 = cut by simp [orbit]]
          exact h.2
        exact hj.ne' (hb hb')
    · have he : (orbit ω cut (j-1)).reverse = d := Dart.ext (by
          change (orbit ω cut (j-1)).head = d.tail
          rw [orbit_head_geometry,sub_add_cancel,hdTail]
          exact hv.symm)
        (by
          change (orbit ω cut (j-1)).direction.opposite = d.direction
          rw [hDirJ, show (orbit ω cut j).direction = q from rfl, hqd,
            Direction.opposite_opposite, hdDir])
      obtain ⟨k,hk⟩ := hQ (show 0 ≤ j-1 by omega) hjp
      refine ⟨⟨k,?_⟩,?_⟩
      · rw [hk, ← orbit_reverse_geometry, he]
      · intro hw
        have hb' : (orbit ω cut (j-1)).bond = (orbit ω cut 0).bond := by
          rw [← Dart.bond_reverse (orbit ω cut (j-1)), he, show orbit ω cut 0 = cut by simp [orbit]]
          exact hw.2
        have hz := hb hb'
        rw [hz, show orbit ω cut 0 = cut by simp [orbit]] at he
        have ht : cut.head = cut.tail := (congrArg Dart.tail he).trans hw.1
        exact dart_head_ne_tail cut ht
  exact ⟨n,hn,by simp [midpointCrossingProbe,crossingProbe,hnot,hstraight,
    show (⟨(R.past.outward (n+1)).tail,(R.past.outward n).direction.quarterTurn⟩ : Dart).bond ∈
      R.future.keptBonds from hkeep]⟩

/-- The physical transverse contact count is exactly the corrected
midpoint probe count. Reindex only the nonzero terms, using the
unique retained visit on the past side of each transverse contact. -/
theorem CutRetentions.midpoint_probe_eq_crossing_count {ω : Config} {cut : Dart}
    (R : CutRetentions ω cut)
    (hb : Injective fun i : ℤ => (orbit ω cut i).bond)
    (hcap : ∀ a b c : ℤ, a ≠ c → b ≠ c →
      (orbit ω cut a).tail = (orbit ω cut c).tail →
      (orbit ω cut b).tail = (orbit ω cut c).tail → a = b) :
    (∑ᶠ n, midpointCrossingProbe cut R.past.outward R.future.keptBonds n) =
      ∑ᶠ z, cutCrossingBit (RetainedCrossing ω cut {i | R.retainedTime i}) 0 z := by
  classical
  let A := midpointCrossingProbe cut R.past.outward R.future.keptBonds
  let B := cutCrossingBit (RetainedCrossing ω cut {i | R.retainedTime i}) 0
  have hA {n : ℕ} (hn : n ∈ support A) : A n = 1 := by
    by_cases hw : wrongCutEndpoint cut R.past.outward n
    · exact False.elim (hn (by simp [A,midpointCrossingProbe,hw]))
    · by_cases hs : (R.past.outward (n+1)).direction = (R.past.outward n).direction ∧
          (⟨(R.past.outward (n+1)).tail,(R.past.outward n).direction.quarterTurn⟩ : Dart).bond ∈
            R.future.keptBonds
      · simp [A,midpointCrossingProbe,crossingProbe,hw,hs]
      · exact False.elim (hn (by simp [A,midpointCrossingProbe,crossingProbe,hw,hs]))
  have hB {z : ℤ × ℤ} (hz : z ∈ support B) :
      RetainedCrossing ω cut {i | R.retainedTime i} z ∧ z.1 ≤ 0 ∧ 0 < z.2 := by
    by_contra hh
    apply hz
    simp [B,cutCrossingBit,hh]
  have hB' {z : ℤ × ℤ} (hz : z ∈ support B) : B z = 1 := by
    simp [B,cutCrossingBit,hB hz]
  have decode (z : ℤ × ℤ) (hz : z ∈ support B) :
      ∃ n, R.past.time n = z.1 ∧ A n = 1 := by
    obtain ⟨ht,ha,hb'⟩ := hB hz
    exact physical_crossing_reads_midpoint_probe R hb hcap ha hb' ht
  let m := fun z : ℤ × ℤ => if hz : z ∈ support B then Classical.choose (decode z hz) else 0
  have hm (z : ℤ × ℤ) (hz : z ∈ support B) : R.past.time (m z) = z.1 ∧ A (m z) = 1 := by
    have h := Classical.choose_spec (decode z hz)
    simpa only [m,dite_eq_left hz] using h
  have hbij : Set.BijOn m (support B) (support A) := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      change A (m z) ≠ 0
      rw [(hm z hz).2]
      decide
    · intro x hx y hy heq
      have hfirst : x.1 = y.1 := by rw [← (hm x hx).1, ← (hm y hy).1, heq]
      have hx' := hB hx
      have hy' := hB hy
      have ha : x.2 ≠ x.1 := by omega
      have hb' : y.2 ≠ x.1 := by omega
      have hsecond := hcap x.2 y.2 x.1 ha hb' hx'.1.2.1.symm
        (by rw [hfirst]; exact hy'.1.2.1.symm)
      exact Prod.ext hfirst hsecond
    · intro n hn
      obtain ⟨j,hj,hcross⟩ := midpoint_probe_reads_physical_crossing R hcap n (hA hn)
      have hle := (R.past.time_le n).trans (by omega : -(n : ℤ) ≤ 0)
      let z := (R.past.time n,j)
      have hz : z ∈ support B := by
        change B z ≠ 0
        have hc : RetainedCrossing ω cut {i | R.retainedTime i} z ∧ z.1 ≤ 0 ∧ 0 < z.2 :=
          ⟨hcross,hle,hj⟩
        simp [B,cutCrossingBit,hc]
      exact ⟨z,hz,R.past.time_strictAnti.injective (hm z hz).1⟩
  have he := finsum_mem_eq_of_bijOn m hbij (f := B) (g := A) fun z hz =>
    (hB' hz).trans (hm z hz).2.symm
  rw [finsum_mem_support,finsum_mem_support] at he
  exact he.symm

end Lorentz.Geometry
