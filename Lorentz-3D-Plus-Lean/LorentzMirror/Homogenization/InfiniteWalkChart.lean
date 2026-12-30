import LorentzMirror.Homogenization.PhysicalWalkChart
import LorentzMirror.Homogenization.ActivityLimit
import LorentzMirror.Moments.ActivityBridge

open Filter
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- Read the first return on the infinite named graph when it exists. -/
noncomputable def namedReturn (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (a : PhysicalDart d) : Option (ℕ × PhysicalDart d) :=
  if h : ∃ m, 0 < m ∧ namedTurn ω K ((namedStep ω cut K)^[m] a) =
      (namedStep ω cut K)^[m] a then
    some (Nat.find h, (namedStep ω cut K)^[Nat.find h] a) else none

theorem namedReturn_eq_of_witness (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (a : PhysicalDart d) (m : ℕ) (hm : 0 < m)
    (hstop : namedTurn ω K ((namedStep ω cut K)^[m] a) = (namedStep ω cut K)^[m] a)
    (hprev : ∀ k, 0 < k → k < m →
      namedTurn ω K ((namedStep ω cut K)^[k] a) ≠ (namedStep ω cut K)^[k] a) :
    namedReturn ω cut K a = some (m, (namedStep ω cut K)^[m] a) := by
  have h : ∃ k, 0 < k ∧ namedTurn ω K ((namedStep ω cut K)^[k] a) =
      (namedStep ω cut K)^[k] a := ⟨m,hm,hstop⟩
  have he : Nat.find h = m := by
    apply le_antisymm (Nat.find_min' h ⟨hm,hstop⟩)
    by_contra! hh
    exact hprev _ (Nat.find_spec h).1 hh (Nat.find_spec h).2
  unfold namedReturn
  rw [dite_eq_left h, he]

/-- Infinite outgoing skeleton on the actual active core ports. A
Boolean orientation chooses which of the physical half-routes leave a
vertex. Terminal heads retain their particular labelled cut half. -/
noncomputable def infinitePhysicalPortWalkChart (ω : Environment d)
    (cut : PhysicalBond d → Bool) (K : Set (Site d)) (forward : State d → Bool) :
    PortWalkChart d where
  outgoing x := Finset.univ.filter fun p =>
    x ∈ K ∧ Retention.Active ω (infiniteKept cut) (x,p) ∧ forward (x,p) = true
  jumpEnd a := ((namedReturn ω cut K (.inl a)).map Prod.snd).getD (.inl a)

theorem mem_infinitePhysicalOutgoingPorts_iff (ω : Environment d)
    (cut : PhysicalBond d → Bool) (K : Set (Site d)) (forward : State d → Bool)
    (x : Site d) (p : Port d) :
    p ∈ (infinitePhysicalPortWalkChart ω cut K forward).outgoing x ↔
      x ∈ K ∧ Retention.Active ω (infiniteKept cut) (x,p) ∧ forward (x,p) = true := by
  classical
  simp only [infinitePhysicalPortWalkChart, Finset.mem_filter, Finset.mem_univ, true_and]

theorem active_siteJump_name (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (a : State d) (hs : a.1 ∈ V.sites)
    (hc : a.1 ∈ core) (ha : Retention.Active ω (Retention.keptBonds V.sites V.cuts) a) :
    ∃ j : V.Jump ω core, finiteDartName V j.val.val = .inl a := by
  let x : V.PortAt := (⟨a.1,hs⟩,a.2)
  let A : V.ActiveDart ω := ⟨.inl x,(V.active_iff_retention ω x).mpr ha⟩
  have hstop : (V.alternating ω core).turn A = A := by
    apply Subtype.ext
    change V.exposedTurn ω core (.inl x) = .inl x
    simp [CutVolume.exposedTurn, x, hc]
  exact ⟨⟨A,hstop⟩,rfl⟩

theorem jump_name_site_facts (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (j : V.Jump ω core) (a : State d)
    (h : finiteDartName V j.val.val = .inl a) :
    a.1 ∈ core ∧ Retention.Active ω (Retention.keptBonds V.sites V.cuts) a := by
  classical
  cases he : j.val.val with
  | inr t =>
    simp [he, finiteDartName] at h
  | inl x =>
    have hs : x.state = a := by simpa [he, finiteDartName] using h
    have stop := congrArg Subtype.val j.property
    change V.exposedTurn ω core j.val.val = j.val.val at stop
    rw [he] at stop
    have hx : x.1.val ∈ core := by
      by_contra hh
      simp [CutVolume.exposedTurn, CutVolume.scatter, hh] at stop
      exact (ω x.1.val).property.2 x.2 (congrArg Prod.snd stop)
    have ha := (V.active_iff_retention ω x).mp (he ▸ j.val.property)
    rw [← hs]
    exact ⟨hx,ha⟩

set_option maxHeartbeats 350000 in
/-- Actual outgoing physical stars and their return heads stabilize once
the local core, activity and oriented path sign have stabilized. This
statement joins the finite cut graph, the witnessed physical returns,
and the named port chart used by the common coins. -/
theorem physicalPortWalkChart_eventually (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (forward : State d → Bool)
    (boxes cores : ℕ → Finset (Site d))
    (O : ∀ n, (CutVolume.mk (boxes n) cut).Orientation ω (cores n))
    (hbox : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcore : ∀ x, ∀ᶠ n in atTop, x ∈ cores n ↔ x ∈ K)
    (hactive : ∀ a, ∀ᶠ n in atTop,
      Retention.Active ω (Retention.keptBonds (boxes n) (cutSet cut)) a ↔
        Retention.Active ω (infiniteKept cut) a)
    (hforward : ∀ a, ∀ᶠ n in atTop, ∀ e : (CutVolume.mk (boxes n) cut).Jump ω (cores n),
      finiteDartName (CutVolume.mk (boxes n) cut) e.val.val = .inl a →
        (O n).forward e = forward a)
    (hreturn : ∀ a, Retention.Active ω (infiniteKept cut) a →
      ∃ m, 0 < m ∧ namedTurn ω K ((namedStep ω cut K)^[m] (.inl a)) =
        (namedStep ω cut K)^[m] (.inl a) ∧
        ∀ k, 0 < k → k < m →
          namedTurn ω K ((namedStep ω cut K)^[k] (.inl a)) ≠ (namedStep ω cut K)^[k] (.inl a)) :
    let A := infinitePhysicalPortWalkChart ω cut K forward
    let Aₙ n := physicalPortWalkChart (CutVolume.mk (boxes n) cut) ω (cores n) (O n)
    (∀ x, ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x) ∧
      (∀ x p, p ∈ A.outgoing x → ∀ᶠ n in atTop, (Aₙ n).jumpEnd (x,p) = A.jumpEnd (x,p)) := by
  let A := infinitePhysicalPortWalkChart ω cut K forward
  let V (n : ℕ) : CutVolume d := ⟨boxes n, cut⟩
  let Aₙ n := physicalPortWalkChart (V n) ω (cores n) (O n)
  have hport (x : Site d) (p : Port d) : ∀ᶠ n in atTop, p ∈ (Aₙ n).outgoing x ↔ p ∈ A.outgoing x := by
    let a : State d := (x,p)
    filter_upwards [hbox x, hcore x, hactive a, hforward a] with n hn hk ha hs
    change p ∈ physicalOutgoingPorts (V n) ω (cores n) (O n) x ↔
      p ∈ (infinitePhysicalPortWalkChart ω cut K forward).outgoing x
    rw [mem_physicalOutgoingPorts_iff, mem_infinitePhysicalOutgoingPorts_iff]
    constructor
    · rintro ⟨e,he⟩
      have hs' := jump_name_site_facts (V n) ω (cores n) e.val (x,p) he
      have hSign : (O n).forward e.val = forward (x,p) := hs e.val he
      exact ⟨hk.mp hs'.1, ha.mp hs'.2, hSign.symm.trans e.property⟩
    · rintro ⟨h1,h2,h3⟩
      obtain ⟨e,he⟩ := active_siteJump_name (V n) ω (cores n) (x,p) hn (hk.mpr h1) (ha.mpr h2)
      have hf : (O n).forward e = true := (hs e he).trans h3
      exact ⟨⟨e,hf⟩,he⟩
  have hout (x : Site d) : ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x :=
    (eventually_all.mpr (hport x)).mono fun _ hp => Finset.ext hp
  refine ⟨hout, ?_⟩
  intro x p hp
  let a : State d := (x,p)
  have hactiveA : Retention.Active ω (infiniteKept cut) a := ((mem_infinitePhysicalOutgoingPorts_iff ω cut K forward x p).mp hp).2.1
  obtain ⟨m,hm,hstop,hprev⟩ := hreturn a hactiveA
  have hlim := eventually_finiteFirstReturn_name_eq ω cut K boxes cores (.inl a)
    m hm hbox hcore hstop hprev
  filter_upwards [hout x, hlim] with n hn hj
  have hpn : p ∈ (Aₙ n).outgoing x := hn.symm ▸ hp
  obtain ⟨e,he⟩ := (mem_physicalOutgoingPorts_iff (V n) ω (cores n) (O n) x p).mp hpn
  have hread := (hj e.val he).2
  change physicalArrowEnd (V n) ω (cores n) (O n) e = _ at hread
  change (physicalPortWalkChart (V n) ω (cores n) (O n)).jumpEnd a = A.jumpEnd a
  rw [physicalPortWalkChart_jumpEnd (V n) ω (cores n) (O n) e a he, hread]
  simp [A, infinitePhysicalPortWalkChart, namedReturn_eq_of_witness ω cut K (.inl a) m hm hstop hprev]

end LorentzMirror.Homogenization
