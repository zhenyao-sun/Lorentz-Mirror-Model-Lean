import LorentzMirror.Homogenization.FiniteBoxReturn
import LorentzMirror.Homogenization.ZeroCutGridCore
import LorentzMirror.Homogenization.CubeBoundary
import LorentzMirror.Moments.ActualJumpTail

open Filter
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

private theorem covered_by_marked_route (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (a : V.ActiveDart ω) :
    (V.alternating ω core).Covered (fun _ => True) a := by
  let A := V.alternating ω core
  obtain ⟨t, ht⟩ := a.property
  let : Std.Symm (V.Joined ω) := ⟨fun _ _ => V.joined_symm ω⟩
  have hrev := symm_of (Relation.ReflTransGen (V.Joined ω)) ht
  suffices h : ∀ {b : V.Dart}, Relation.ReflTransGen (V.Joined ω) (.inr t) b →
      ∀ hb : V.Active ω b, A.Covered (fun _ => True) ⟨b, hb⟩ from h hrev a.property
  intro b hb
  induction hb with
  | refl =>
    intro _
    exact A.covered_stop (e := V.terminalJump ω core t) trivial
  | @tail u v _ huv ih =>
    intro hv
    have hu := V.active_of_joined ω huv hv
    have hc := ih hu
    rcases huv with h | h
    · subst v
      exact A.covered_cross (fun _ _ => trivial) hc
    · subst v
      cases u with
      | inr q => exact A.covered_stop (e := V.terminalJump ω core q) trivial
      | inl q =>
        by_cases hq : q.1.val ∈ core
        · let e : A.Stop := ⟨⟨V.scatter ω (.inl q),hv⟩, by
              apply Subtype.ext
              simp [A,CutVolume.alternating,CutVolume.scatter,CutVolume.exposedTurn,hq]⟩
          exact A.covered_stop (e := e) trivial
        · have he : A.turn ⟨.inl q, hu⟩ = ⟨V.scatter ω (.inl q), hv⟩ := by
            apply Subtype.ext
            simp [A,CutVolume.alternating,CutVolume.exposedTurn,CutVolume.scatter,hq]
          rw [← he]
          exact A.covered_turn (fun _ _ => trivial) hc

private theorem namedStep_ray_step (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (a : State d) (ha : V.cut (physicalBond a) = false)
    (hx : a.1 ∈ V.sites) (hy : (reverseState a).1 ∈ V.sites)
    (hc : (step ω a).1 ∉ core) :
    namedStep ω (finiteBoxCut V) (core : Set (Site d)) (.inl a) = .inl (step ω a) := by
  have hb : ∀ x ∈ physicalBond a, x ∈ V.sites := by
    intro x h
    rcases Sym2.mem_iff.mp h with h | h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hy
  change (reverseState a).1 ∉ core at hc
  simp only [namedStep,Function.comp_apply,namedCross,finiteBoxCut,ite_eq_left hb,ha,
    Bool.false_eq_true,ite_false,namedTurn,Finset.mem_coe,ite_eq_right hc]
  rfl

private theorem finiteDartName_dartSite (V : CutVolume d) (a : V.Dart) :
    physicalDartSite (finiteDartName V a) = V.dartSite a := by
  cases a <;> rfl

/-- An uncut frozen prefix that avoids the finite retained core after
its start occurs in a single oriented physical jump, even when its
starting incidence is in the middle of that jump. -/
theorem finiteRayPrefix_longJumpThrough (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (a : V.PortAt) (ha : V.Active ω (.inl a))
    (m : ℕ)
    (hkeep : ∀ k < m, V.cut (physicalBond (stateAt ω a.state k)) = false ∧
      (stateAt ω a.state k).1 ∈ V.sites ∧ (reverseState (stateAt ω a.state k)).1 ∈ V.sites)
    (havoid : ∀ k, 0 < k → k ≤ m → (stateAt ω a.state k).1 ∉ core)
    (diameter : ℝ) (axis : Fin d)
    (hdiam : diameter ≤ |((stateAt ω a.state m).1 axis : ℝ) - (a.1.val axis : ℝ)|) :
    V.LongJumpThrough ω core (.inl a) diameter := by
  let A := V.alternating ω core
  let start : V.ActiveDart ω := ⟨.inl a,ha⟩
  obtain ⟨e,i,hi,_,hstart⟩ := covered_by_marked_route V ω core start
  change i < A.length e at hi
  have hname (k : ℕ) (hk : k ≤ m) :
      finiteDartName V (A.step^[i+k] e.val).val = .inl (stateAt ω a.state k) := by
    induction k with
    | zero => simpa [start,finiteDartName] using congrArg (fun u : V.ActiveDart ω => finiteDartName V u.val) hstart
    | succ k ih =>
      obtain ⟨hcut,hx,hy⟩ := hkeep k (by omega)
      rw [Nat.add_succ,Function.iterate_succ_apply',stateAt_succ]
      change finiteDartName V ((A.step^[1]) ((A.step^[i+k]) e.val)).val = _
      rw [finiteDartName_iterate_boxCut,Function.iterate_one,ih (by omega)]
      exact namedStep_ray_step V ω core _ hcut hx hy (by simpa only [← stateAt_succ] using havoid (k+1) (by omega) hk)
  have hlt : i+m < A.length e := by
    by_contra! h
    let k := A.length e - i
    have hk : i+k = A.length e := by dsimp [k]; omega
    have hn := hname k (by dsimp [k]; omega)
    rw [hk] at hn
    have hs := congrArg (fun u : V.ActiveDart ω => finiteDartName V u.val) (A.opposite e).property
    change finiteDartName V (V.exposedTurn ω core (A.step^[A.length e] e.val).val) =
      finiteDartName V (A.step^[A.length e] e.val).val at hs
    rw [finiteDartName_turn V ω core (core : Set (Site d)) _ Iff.rfl, hn] at hs
    have hnot := havoid k (by dsimp [k]; omega) (by dsimp [k]; omega)
    simp only [namedTurn, Finset.mem_coe, ite_eq_right hnot, Sum.inl.injEq] at hs
    exact (Matching.apply_ne _ _) (congrArg Prod.snd hs)
  let j : Fin (A.length e) := ⟨i,hi⟩
  let k : Fin (A.length e) := ⟨i+m,hlt⟩
  have hj : V.route ω core e j = .inl a := congrArg Subtype.val hstart
  have hk : V.dartSite (V.route ω core e k) = (stateAt ω a.state m).1 := by
    rw [← finiteDartName_dartSite]
    exact congrArg physicalDartSite (hname m le_rfl)
  refine ⟨e,j,hj,?_⟩
  rcases le_total (a.1.val axis : ℝ) ((stateAt ω a.state m).1 axis : ℝ) with h | h
  · exact ⟨j,k,axis,by
      rw [hj,hk]
      exact (abs_of_nonneg (sub_nonneg.mpr h)) ▸ hdiam⟩
  · refine ⟨k,j,axis,?_⟩
    rw [hj,hk]
    change diameter ≤ (a.1.val axis : ℝ) - ((stateAt ω a.state m).1 axis : ℝ)
    rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hdiam
    exact hdiam


/-- A bond-simple infinite frozen ray leaves every cube about its
initial site, expressed as a witness in one physical coordinate. -/
theorem nonreturning_ray_coordinate_unbounded (ω : Environment d) (a : State d)
    (ha : Nonreturning ω a) (R : ℕ) :
    ∃ m axis, (R : ℝ) ≤ |((stateAt ω a m).1 axis : ℝ) - (a.1 axis : ℝ)| := by
  by_contra! h
  let W := rebaseBox (cube d (2*R+1)) (-a.1)
  have hmem (m : ℕ) : (stateAt ω a m).1 ∈ W := by
    unfold W
    rw [mem_rebaseBox,mem_cube_iff]
    intro j
    have hj := abs_lt.mp (h m j)
    have h₁ : -(R : ℤ) < (stateAt ω a m).1 j - a.1 j := by exact_mod_cast hj.1
    have h₂ : (stateAt ω a m).1 j - a.1 j < (R : ℤ) := by exact_mod_cast hj.2
    simp only [Pi.add_apply,Pi.neg_apply]
    omega
  let f : ℕ → (↥W × Port d) := fun m => (⟨(stateAt ω a m).1,hmem m⟩,(stateAt ω a m).2)
  have hf : Function.Injective f := by
    intro m n hm
    apply nonreturning_bond_injective ω ha
    apply congrArg physicalBond
    exact Prod.ext (congrArg (fun q : ↥W × Port d => q.1.val) hm) (congrArg (Prod.snd : ↥W × Port d → Port d) hm)
  let : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

/-- A zero-cut ray missing the actual retained core gives a large jump
through the original labeled crossing in every sufficiently large
aligned approximating box with locally vanishing cuts. -/
theorem zeroCut_coreAvoidance_eventually_longJump {B b : ℕ} [NeZero B]
    (hb : 0 < b) (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ x, ∀ᶠ n in atTop, cuts n x = false)
    (a : State d) (ha : Nonreturning ω a) (R : ℕ)
    (hmiss : ∀ k, 0 < k → (stateAt ω a k).1 ∉
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits) :
    ∀ᶠ n in atTop, ∃ hn : a.1 ∈ digitRootBox B digits n,
      let V := CutVolume.mk (digitRootBox B digits n) (cuts n)
      V.LongJumpThrough ω
        (finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits (cuts n) n)
        (.inl (⟨a.1,hn⟩,a.2)) (R : ℝ) := by
  obtain ⟨m,axis,hdiam⟩ := nonreturning_ray_coordinate_unbounded ω a ha R
  let boxes := digitRootBox B digits
  let core n := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits (cuts n) n
  have hk (k : Fin m) : ∀ᶠ n in atTop, cuts n (physicalBond (stateAt ω a k)) = false ∧
      (stateAt ω a k).1 ∈ boxes n ∧ (reverseState (stateAt ω a k)).1 ∈ boxes n := by
    filter_upwards [hcuts (physicalBond (stateAt ω a k)),hex (stateAt ω a k).1,
      hex (reverseState (stateAt ω a k)).1] with n hc hx hy
    exact ⟨hc,hx,hy⟩
  have hcore (k : Fin (m+1)) : ∀ᶠ n in atTop, 0 < k.val → (stateAt ω a k).1 ∉ core n :=
    (zeroCutMarkedGridCore_eventually lineCap trailCap incompleteCap expansion mark ω hb digits cuts
      hex hcuts (stateAt ω a k).1).mono fun _ h hk => fun hmem => hmiss k hk (h.mp hmem)
  filter_upwards [hex a.1,eventually_all.mpr hk,eventually_all.mpr hcore] with n hn hkeep hav
  refine ⟨hn,?_⟩
  let V := CutVolume.mk (boxes n) (cuts n)
  let p : V.PortAt := (⟨a.1,hn⟩,a.2)
  have hp : V.Active ω (.inl p) :=
    (V.active_iff_retention ω p).mpr (active_of_nonreturning ω (keptBonds_finite _ _) ha)
  exact finiteRayPrefix_longJumpThrough V ω (core n) p hp m
    (fun k hk => hkeep ⟨k,hk⟩) (fun k hk hkm => hav ⟨k,by omega⟩ hk) R axis hdiam

end LorentzMirror.Homogenization
