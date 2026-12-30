import LorentzMirror.Moments.MarkedIntervals

namespace LorentzMirror.Moments.CutVolume

open scoped Classical BigOperators

private abbrev Sites {d : ℕ} (V : CutVolume d) := {x : Site d // x ∈ V.sites}

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- Crossing a physical axial bond, including one joining two cells,
exchanges its signed ports if the bond is uncut. -/
theorem axial_cross_of_step (x y : V.Sites) (v : Port d)
    (hxy : y.val = x.val + v.displacement) (hc : ¬ V.IsTerminated (x, v)) :
    V.cross (.inl (x, v)) = .inl (y, v.opposite) := by
  rw [cross, dite_eq_right hc]
  exact congrArg Sum.inl (Prod.ext (Subtype.ext hxy.symm) rfl)

/-- Cut flags on the two signed ports of an adjacent bond agree. -/
theorem axial_terminated_iff (x y : V.Sites) (v : Port d)
    (hxy : y.val = x.val + v.displacement) :
    V.IsTerminated (x, v) ↔ V.IsTerminated (y, v.opposite) := by
  have hyx : x.val = y.val + v.opposite.displacement := by
    rw [hxy, Port.displacement_opposite, add_neg_cancel_right]
  constructor <;> intro hc <;> by_contra hu
  · have he := congrArg V.cross (V.axial_cross_of_step y x v.opposite hyx hu)
    rw [V.cross_involutive, Port.opposite_opposite, cross, dite_eq_left hc] at he
    cases he
  · have he := congrArg V.cross (V.axial_cross_of_step x y v hxy hu)
    rw [V.cross_involutive, cross, dite_eq_left hc] at he
    cases he

private theorem axial_exposed_step (x y : V.Sites) (v : Port d)
    (hxy : y.val = x.val + v.displacement) (hc : ¬ V.IsTerminated (x, v))
    (hcore : y.val ∉ core) (hs : ω y.val = Matching.straight d) :
    V.exposedTurn ω core (V.cross (.inl (x, v))) = .inl (y, v) := by
  rw [V.axial_cross_of_step x y v hxy hc]
  simp only [exposedTurn, ite_eq_right hcore, scatter, hs]
  change Sum.inl (y, v.opposite.opposite) = _
  rw [Port.opposite_opposite]

private theorem axial_trace_before_stop (e : V.Jump ω core) (x : ℕ → V.Sites)
    (v : Port d) (N : ℕ) (hstart : e.val.val = .inl (x 0, v))
    (hnext : ∀ j < N, (x (j + 1)).val = (x j).val + v.displacement)
    (hcut : ∀ j < N, ¬ V.IsTerminated (x j, v))
    (hinner : ∀ j < N, (x (j + 1)).val ∉ core ∧ ω (x (j + 1)).val = Matching.straight d) :
    ∀ j ≤ N, (((V.alternating ω core).step^[j]) e.val).val = .inl (x j, v) := by
  intro j
  induction j with
  | zero => intro _; exact hstart
  | succ j ih =>
    intro hj
    have hj' : j < N := by omega
    rw [Function.iterate_succ_apply']
    change V.exposedTurn ω core (V.cross (((V.alternating ω core).step^[j]) e.val).val) = _
    rw [ih hj'.le]
    exact V.axial_exposed_step ω core _ _ _ (hnext j hj') (hcut j hj')
      (hinner j hj').1 (hinner j hj').2

private theorem axial_stop_after_trace (e f : V.Jump ω core) (x : ℕ → V.Sites)
    (v : Port d) (N : ℕ) (hstart : e.val.val = .inl (x 0, v))
    (hnext : ∀ j < N, (x (j + 1)).val = (x j).val + v.displacement)
    (hcut : ∀ j < N, ¬ V.IsTerminated (x j, v))
    (hinner : ∀ j < N, (x (j + 1)).val ∉ core ∧ ω (x (j + 1)).val = Matching.straight d)
    (hstop : V.exposedTurn ω core (V.cross (.inl (x N, v))) = f.val.val) :
    V.reverseJump ω core e = f := by
  let A := V.alternating ω core
  have htrace := V.axial_trace_before_stop ω core e x v N hstart hnext hcut hinner
  have he : A.step^[N + 1] e.val = f.val := by
    rw [Function.iterate_succ_apply']
    apply Subtype.ext
    change V.exposedTurn ω core (V.cross (A.step^[N] e.val).val) = f.val.val
    rw [htrace N le_rfl]
    exact hstop
  have hup : A.length e ≤ N + 1 := A.length_le_of_hit e (Nat.succ_pos _) (by rw [he]; exact f.property)
  have hlo : N < A.length e := by
    by_contra! hle
    have hlen := A.length_pos e
    have hnot := (hinner (A.length e - 1) (by omega)).1
    have hstop := (A.opposite e).property
    apply_fun Subtype.val at hstop
    change V.exposedTurn ω core (A.step^[A.length e] e.val).val =
      (A.step^[A.length e] e.val).val at hstop
    simp only [show A.length e - 1 + 1 = A.length e by omega] at hnot
    rw [htrace _ hle] at hstop
    have hs := (hinner (A.length e - 1) (by omega)).2
    simp only [show A.length e - 1 + 1 = A.length e by omega] at hs
    simp only [exposedTurn, ite_eq_right hnot, scatter, hs, Sum.inl.injEq] at hstop
    exact Port.opposite_ne v (congrArg Prod.snd hstop)
  have hlen : A.length e = N + 1 := by omega
  apply Subtype.ext
  change A.step^[A.length e] e.val = f.val
  rw [hlen, he]

/-- The actual signed interval between two retained marks. The site
sequence can cross an elementary-cell face. -/
theorem axial_interval_jumps (e f : V.Jump ω core) (x : ℕ → V.Sites)
    (v : Port d) (N : ℕ)
    (hstart : e.val.val = .inl (x 0, v))
    (hend : f.val.val = .inl (x (N + 1), v.opposite))
    (hnext : ∀ j ≤ N, (x (j + 1)).val = (x j).val + v.displacement)
    (hinner : ∀ j < N, (x (j + 1)).val ∉ core ∧ ω (x (j + 1)).val = Matching.straight d) :
    V.reverseJump ω core e = f ∨
      ∃ t t' : V.Terminal, V.reverseJump ω core e = V.terminalJump ω core t ∧
        V.reverseJump ω core f = V.terminalJump ω core t' := by
  by_cases hcut : ∃ j ≤ N, V.IsTerminated (x j, v)
  · right
    let M := Nat.find hcut
    have hm : M ≤ N ∧ V.IsTerminated (x M, v) := Nat.find_spec hcut
    let t : V.Terminal := ⟨(x M, v), hm.2⟩
    have he : V.reverseJump ω core e = V.terminalJump ω core t :=
      V.axial_stop_after_trace ω core e _ x v M hstart
        (fun j hj => hnext j (by omega)) (fun j hj hc => Nat.find_min hcut hj ⟨by omega, hc⟩)
        (fun j hj => hinner j (by omega)) (by
          change V.exposedTurn ω core (V.cross (.inl (x M, v))) = .inr t
          rw [cross, dite_eq_left hm.2]
          rfl)
    have hre : ∃ j ≤ N, V.IsTerminated (x (N - j), v) := by
      exact ⟨N - M, by omega, by rw [show N - (N - M) = M by omega]; exact hm.2⟩
    let R := Nat.find hre
    have hr : R ≤ N ∧ V.IsTerminated (x (N - R), v) := Nat.find_spec hre
    let y (j : ℕ) := x (N + 1 - j)
    have hy (j : ℕ) (hj : j ≤ R) : y j = x (N - j + 1) ∧ y (j + 1) = x (N - j) := by
      simp only [y, show N + 1 - j = N - j + 1 by omega, show N + 1 - (j + 1) = N - j by omega,
        and_self]
    have hco (j : ℕ) (hj : j ≤ R) :
        V.IsTerminated (x (N - j), v) ↔ V.IsTerminated (y j, v.opposite) := by
      rw [(hy j hj).1]
      exact V.axial_terminated_iff _ _ _ (hnext _ (Nat.sub_le _ _))
    let t' : V.Terminal := ⟨(y R, v.opposite), (hco _ le_rfl).mp hr.2⟩
    have hey : f.val.val = .inl (y 0, v.opposite) := by simpa [y] using hend
    have hf : V.reverseJump ω core f = V.terminalJump ω core t' := by
      apply V.axial_stop_after_trace ω core f _ y v.opposite R hey
      · intro j hj
        rw [(hy j hj.le).1, (hy j hj.le).2, hnext _ (Nat.sub_le _ _),
          Port.displacement_opposite, add_neg_cancel_right]
      · intro j hj hbad
        exact Nat.find_min hre hj ⟨by omega, (hco j hj.le).mpr hbad⟩
      · intro j hj
        rw [(hy j hj.le).2, show N - j = (N - j - 1) + 1 by omega]
        exact hinner _ (by omega)
      · change V.exposedTurn ω core (V.cross (.inl (y R, v.opposite))) = .inr t'
        rw [cross, dite_eq_left t'.property]
        rfl
    exact ⟨t, t', he, hf⟩
  · left
    have hkeep (j : ℕ) (hj : j ≤ N) : ¬ V.IsTerminated (x j, v) := fun hc => hcut ⟨j, hj, hc⟩
    apply V.axial_stop_after_trace ω core e f x v N hstart
      (fun j hj => hnext _ hj.le) (fun j hj => hkeep _ hj.le) hinner
    rw [V.axial_cross_of_step _ _ _ (hnext N le_rfl) (hkeep N le_rfl), ← hend]
    exact congrArg Subtype.val f.property

/-- Following a blank axial run that ends at a cut or a physical
boundary stops at the first terminated bond on that run. -/
theorem axial_interval_to_terminal (e : V.Jump ω core) (x : ℕ → V.Sites)
    (v : Port d) (N : ℕ) (hstart : e.val.val = .inl (x 0, v))
    (hnext : ∀ j < N, (x (j + 1)).val = (x j).val + v.displacement)
    (hinner : ∀ j < N, (x (j + 1)).val ∉ core ∧ ω (x (j + 1)).val = Matching.straight d)
    (hend : V.IsTerminated (x N, v)) :
    ∃ t : V.Terminal, V.reverseJump ω core e = V.terminalJump ω core t := by
  classical
  have hex : ∃ j ≤ N, V.IsTerminated (x j, v) := ⟨N, le_rfl, hend⟩
  let j := Nat.find hex
  have hj : j ≤ N ∧ V.IsTerminated (x j, v) := Nat.find_spec hex
  let t : V.Terminal := ⟨(x j, v), hj.2⟩
  refine ⟨t, V.axial_stop_after_trace ω core e _ x v j hstart
    (fun i hi => hnext _ (hi.trans_le hj.1)) (fun i hi he => Nat.find_min hex hi ⟨hi.le.trans hj.1, he⟩)
    (fun i hi => hinner _ (hi.trans_le hj.1)) ?_⟩
  change V.exposedTurn ω core (V.cross (.inl (x j, v))) = .inr t
  rw [cross, dite_eq_left hj.2]
  rfl

/-- If every bond between the retained endpoints is uncut, the
forward jump has exactly the prescribed opposite stop. -/
theorem axial_interval_uncut (e f : V.Jump ω core) (x : ℕ → V.Sites)
    (v : Port d) (N : ℕ)
    (hstart : e.val.val = .inl (x 0, v))
    (hend : f.val.val = .inl (x (N + 1), v.opposite))
    (hnext : ∀ j ≤ N, (x (j + 1)).val = (x j).val + v.displacement)
    (hcut : ∀ j ≤ N, ¬V.IsTerminated (x j, v))
    (hinner : ∀ j < N, (x (j + 1)).val ∉ core ∧ ω (x (j + 1)).val = Matching.straight d) :
    V.reverseJump ω core e = f := by
  apply V.axial_stop_after_trace ω core e f x v N hstart
    (fun j hj => hnext _ hj.le) (fun j hj => hcut _ hj.le) hinner
  rw [V.axial_cross_of_step _ _ _ (hnext N le_rfl) (hcut N le_rfl), ← hend]
  exact congrArg Subtype.val f.property

end LorentzMirror.Moments.CutVolume
