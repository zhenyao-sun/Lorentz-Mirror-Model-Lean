import LorentzMirror.Moments.TerminalBridge
import LorentzMirror.Escape.Retention.Stabilization

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d)

private def physicalState : V.Dart → State d
  | .inl a => a.state
  | .inr t => t.val.state

private theorem trajectory_cross (a : V.Dart) :
    trajectoryBonds ω (V.physicalState (V.cross a)) = trajectoryBonds ω (V.physicalState a) := by
  classical
  cases a with
  | inr t => rfl
  | inl x =>
    by_cases h : V.IsTerminated x
    · simp [physicalState, cross, h]
    · simp only [cross, dite_eq_right h, physicalState]
      change trajectoryBonds ω (reverseState x.state) = trajectoryBonds ω x.state
      exact trajectoryBonds_reverse ω x.state

private theorem trajectory_scatter (a : V.Dart) :
    trajectoryBonds ω (V.physicalState (V.scatter ω a)) = trajectoryBonds ω (V.physicalState a) := by
  cases a with
  | inr t => rfl
  | inl x =>
    have hstep : V.physicalState (V.scatter ω (.inl x)) = stateAtInt ω (reverseState x.state) 1 := by
      change (x.1.val, ω x.1.val x.2) = step ω (reverseState x.state)
      simp [PortAt.state, step, reverseState]
    rw [hstep, trajectoryBonds_shift, trajectoryBonds_reverse]
    rfl

private theorem physical_active_of_orbit (kept : Set (PhysicalBond d)) (s : State d)
    {b : PhysicalBond d} (hb : b ∈ trajectoryBonds ω s) (hk : b ∉ kept) :
    Retention.Active ω kept s := by
  obtain ⟨n, rfl⟩ := hb
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact Or.inl ⟨k, hk⟩
  · right
    refine ⟨k, ?_⟩
    change physicalBond (stateAtInt ω (reverseState s) (k : ℤ)) ∉ kept
    have he := reverseState_stateAtInt ω s (-(k : ℤ))
    rw [neg_neg] at he
    rw [← he, physicalBond_reverseState]
    exact hk

private theorem cut_active_of_terminated (x : V.PortAt) (h : V.IsTerminated x) :
    V.Active ω (.inl x) := by
  classical
  apply (V.active_cross ω (.inl x)).1
  have hc : V.cross (.inl x) = .inr ⟨x, h⟩ := by simp [cross, h]
  rw [hc]
  exact V.terminal_active ω ⟨x, h⟩

private theorem keep_of_inactive (x : V.PortAt) (h : ¬ V.Active ω (.inl x)) :
    physicalBond x.state ∈ Retention.keptBonds V.sites V.cuts := by
  by_contra hk
  exact h (V.cut_active_of_terminated ω x ((V.terminated_iff_not_kept x).2 hk))

private theorem inactive_step (x : V.PortAt) (h : ¬ V.Active ω (.inl x)) :
    ∃ y : V.PortAt, y.state = step ω x.state ∧ ¬ V.Active ω (.inl y) := by
  classical
  have hk : ¬ V.IsTerminated x := fun ht => h (V.cut_active_of_terminated ω x ht)
  have hm : x.neighbor ∈ V.sites := by by_contra hn; exact hk (Or.inl hn)
  let y : V.PortAt := (⟨x.neighbor, hm⟩, ω x.neighbor x.2.opposite)
  refine ⟨y, rfl, ?_⟩
  have he : V.scatter ω (V.cross (.inl x)) = .inl y := by simp [cross, scatter, hk, y]
  rw [← he, V.active_scatter, V.active_cross]
  exact h

private theorem all_kept_of_inactive (x : V.PortAt) (h : ¬ V.Active ω (.inl x)) :
    ∀ n, physicalBond (stateAt ω x.state n) ∈ Retention.keptBonds V.sites V.cuts := by
  have hs (n : ℕ) : ∃ y : V.PortAt, y.state = stateAt ω x.state n ∧ ¬ V.Active ω (.inl y) := by
    induction n with
    | zero => exact ⟨x, rfl, h⟩
    | succ n ih =>
      obtain ⟨z, hz, hza⟩ := ih
      obtain ⟨y, hy, hya⟩ := V.inactive_step ω z hza
      exact ⟨y, by rwa [stateAt_succ, ← hz], hya⟩
  intro n
  obtain ⟨y, hy, hya⟩ := hs n
  rw [← hy]
  exact V.keep_of_inactive ω y hya

/-- The network and the retention proofs use the same activity event. The
network's finite dart connectivity captures exactly the original physical
paths that hit a cut or the outer boundary. -/
theorem active_iff_retention (x : V.PortAt) :
    V.Active ω (.inl x) ↔ Retention.Active ω (Retention.keptBonds V.sites V.cuts) x.state := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    have he : ∀ {a : V.Dart}, Relation.ReflTransGen (V.Joined ω) (.inl x) a →
        trajectoryBonds ω (V.physicalState a) = trajectoryBonds ω x.state := by
      intro a ha
      induction ha with
      | refl => rfl
      | tail _ hjoin ih =>
        rcases hjoin with h | h
        · rw [← h, V.trajectory_cross, ih]
        · rw [← h, V.trajectory_scatter, ih]
    have hb : physicalBond t.val.state ∈ trajectoryBonds ω x.state :=
      he ht ▸ (show physicalBond t.val.state ∈ trajectoryBonds ω (V.physicalState (.inr t)) from ⟨0, rfl⟩)
    exact physical_active_of_orbit ω _ x.state hb ((V.terminated_iff_not_kept t.val).1 t.property)
  · contrapose!
    intro h
    have hk : ¬ V.IsTerminated x := fun ht => h (V.cut_active_of_terminated ω x ht)
    have hm : x.neighbor ∈ V.sites := by by_contra hn; exact hk (Or.inl hn)
    let y : V.PortAt := (⟨x.neighbor, hm⟩, x.2.opposite)
    have hy : ¬ V.Active ω (.inl y) := by
      rw [show (.inl y : V.Dart) = V.cross (.inl x) by simp [cross, hk, y], V.active_cross]
      exact h
    have he : y.state = reverseState x.state := rfl
    intro ha
    rcases ha with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact hn (V.all_kept_of_inactive ω x h n)
    · rw [← he] at hn
      exact hn (V.all_kept_of_inactive ω y hy n)

/-- Adding cuts preserves activity at each original site-port. This transfers
the retention worker's physical-path monotonicity to the graph constructor. -/
theorem active_mono_cuts (sites : Finset (Site d)) (c c' : PhysicalBond d → Bool)
    (hc : ∀ b, c b = true → c' b = true)
    (x : {x : Site d // x ∈ sites} × Port d) :
    (⟨sites, c⟩ : CutVolume d).Active ω (.inl x) →
      (⟨sites, c'⟩ : CutVolume d).Active ω (.inl x) := by
  rw [active_iff_retention, active_iff_retention]
  apply Retention.active_of_subset ω
  rintro b ⟨hb, hcut, hsites⟩
  exact ⟨hb, (fun h => hcut (hc b h)), hsites⟩

end LorentzMirror.Moments.CutVolume
