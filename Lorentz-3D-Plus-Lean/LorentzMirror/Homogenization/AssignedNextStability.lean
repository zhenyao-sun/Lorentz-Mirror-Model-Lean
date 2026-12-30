import LorentzMirror.Homogenization.PhysicalRouteOrder
import LorentzMirror.Homogenization.InfiniteWalkChart
import LorentzMirror.Homogenization.CommonPathSigns

open Filter
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

/-- Physical assignment step in observable jump names. A positive
first return to a core port is followed by the real scatter, while
an individual terminal ends the assignment trace. -/
noncomputable def namedFirstReturnAssignedNext (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (a : PhysicalDart d) : Option (PhysicalDart d) :=
  match namedReturn ω cut K a with
  | some (_, .inl x) => some (namedTurn ω ∅ (.inl x))
  | _ => none

/-- Once a named first return has a finite witness, the next observed
assignment label stabilizes under the actual physical finite
compression, with exactly the same terminal end marker. -/
theorem namedFirstReturnAssignedNext_eventually_eq
    (ω : Environment d) (cut : PhysicalBond d → Bool) (K : Set (Site d))
    (boxes cores : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hc : ∀ x, ∀ᶠ n in atTop, x ∈ cores n ↔ x ∈ K)
    (a : PhysicalDart d) (m : ℕ) (hm : 0 < m)
    (hstop : namedTurn ω K ((namedStep ω cut K)^[m] a) = (namedStep ω cut K)^[m] a)
    (hprev : ∀ k, 0 < k → k < m →
      namedTurn ω K ((namedStep ω cut K)^[k] a) ≠ (namedStep ω cut K)^[k] a) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (boxes n) cut
      ∀ (s : V.PathSigns ω) (flags : V.sites → Bool)
        (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
        (hcore : ∀ x : V.sites, x.val ∈ cores n → flags x = true),
        let B := V.exposureBoxOrientation ω s
        let C := V.exposureCompression ω s (cores n) flags hblank
        let J := V.exposureJumpLabelEquiv ω s (cores n) flags hblank hcore
        let O := V.orientationFromSigns ω (cores n) s
        let known := V.exposureKnown ω (cores n)
        ∀ (P : B.ActiveCompletions flags known), B.Realizes ω P.val → ∀ e : C.Label,
          physicalArrowName V ω (cores n) O (J e) = a →
          let Q := B.compressedCompletionsEquiv flags known
            (V.exposure_feasible ω s (cores n) flags hblank) P
          (Q.val.next C.graph e).map (fun b => physicalArrowName V ω (cores n) O (J b)) =
          namedFirstReturnAssignedNext ω cut K a := by
  filter_upwards [eventually_finiteFirstReturn_name_eq ω cut K boxes cores a m hm hex hc hstop hprev]
    with n hn
  intro V s flags hblank hcore B C J O known P hP e he Q
  have hnext := exposure_successor_eq_namedTurn V ω s (cores n) flags hblank hcore P hP e
  change (Q.val.next C.graph e).map (fun b => physicalArrowName V ω (cores n) O (J b)) =
    match physicalArrowEnd V ω (cores n) O (J e) with
    | .inr _ => none
    | .inl x => some (namedTurn ω ∅ (.inl x)) at hnext
  have hEnd := (hn (J e).val he).2
  change physicalArrowEnd V ω (cores n) O (J e) = (namedStep ω cut K)^[m] a at hEnd
  rw [hnext,hEnd,namedFirstReturnAssignedNext,namedReturn_eq_of_witness ω cut K a m hm hstop hprev]
  cases (namedStep ω cut K)^[m] a <;> rfl

/-- A named physical dart lies on the stopped cut path if its outward
state is active or its terminal flag is genuinely cut. -/
def NamedPathActive (ω : Environment d) (cut : PhysicalBond d → Bool) : PhysicalDart d → Prop
  | .inl a => Active ω (infiniteKept cut) a
  | .inr a => cut (physicalBond a) = true

private theorem namedCross_preserves_active (ω : Environment d) (cut : PhysicalBond d → Bool)
    {a : PhysicalDart d} (ha : NamedPathActive ω cut a) :
    NamedPathActive ω cut (namedCross cut a) := by
  cases a with
  | inl a =>
    by_cases h : cut (physicalBond a) = true
    · simpa [namedCross,NamedPathActive,h]
    · simpa [namedCross,NamedPathActive,h,active_reverseState] using ha
  | inr a =>
    exact Or.inl ⟨0, by simp [show cut (physicalBond a) = true from ha]⟩

private theorem namedTurn_preserves_active (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) {a : PhysicalDart d} (ha : NamedPathActive ω cut a) :
    NamedPathActive ω cut (namedTurn ω K a) := by
  cases a with
  | inr a => exact ha
  | inl a =>
    by_cases h : a.1 ∈ K
    · simpa [namedTurn,h] using ha
    · have he : (a.1, ω a.1 a.2) = LorentzMirror.step ω (reverseState a) := by
        cases a
        simp [LorentzMirror.step, reverseState]
      simpa [namedTurn,h,he,NamedPathActive] using active_step_any_kept ω _ _
        ((active_reverseState ω _ a).mpr ha)

private theorem namedIterate_preserves_active (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) {a : PhysicalDart d} (ha : NamedPathActive ω cut a) (m : ℕ) :
    NamedPathActive ω cut ((namedStep ω cut K)^[m] a) := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact namedTurn_preserves_active ω cut K (namedCross_preserves_active ω cut ih)

/-- The next observed departure stays on the same active cut path. -/
theorem namedFirstReturnAssignedNext_preserves_active (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) {a b : PhysicalDart d} (ha : NamedPathActive ω cut a)
    (h : namedFirstReturnAssignedNext ω cut K a = some b) : NamedPathActive ω cut b := by
  unfold namedFirstReturnAssignedNext namedReturn at h
  by_cases hreturn : ∃ m, 0 < m ∧ namedTurn ω K ((namedStep ω cut K)^[m] a) =
      (namedStep ω cut K)^[m] a
  · rw [dite_eq_left hreturn] at h
    have hp := namedIterate_preserves_active ω cut K ha (Nat.find hreturn)
    cases he : (namedStep ω cut K)^[Nat.find hreturn] a with
    | inr t => simp [he] at h
    | inl x =>
      rw [he] at hp h
      have hx := Option.some.inj h
      exact hx ▸ namedTurn_preserves_active ω cut ∅ hp
  · rw [dite_eq_right hreturn] at h
    contradiction

/-- At positive cut rate every name along an active assigned path has a
finite first return, including an actual cut-half source. -/
theorem all_active_namedAssignedReturns_ae (ω : Environment d) (rate : unitInterval)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ a : PhysicalDart d, NamedPathActive ω cut a →
      ∀ K : Set (Site d), ∃ m, 0 < m ∧
        namedTurn ω K ((namedStep ω cut K)^[m] a) = (namedStep ω cut K)^[m] a ∧
        ∀ k, 0 < k → k < m → namedTurn ω K ((namedStep ω cut K)^[k] a) ≠
          (namedStep ω cut K)^[k] a := by
  filter_upwards [all_active_namedFirstReturns_ae ω rate hpos,
    all_cut_terminals_have_traversal_ae ω rate hpos] with cut hOut hIn a ha K
  cases a with
  | inl a => exact hOut a ha K
  | inr a =>
    obtain ⟨m,hm⟩ := hIn (reverseState a) (by simpa using (show cut (physicalBond a) = true from ha))
    let w := fullNamedPathWitness_of_traversal ω cut a hm (k := 1) (by omega) hm.positive
    obtain ⟨n,hn,_,hstop,hprev⟩ := exists_namedFirstReturn_of_terminal ω cut K (.inr a)
      (m+1) (by omega) (show (namedStep ω cut ∅)^[m+1] (.inr a) = .inr w.last from w.finish)
    exact ⟨n,hn,hstop,hprev⟩


/-- The single-source chronological prefix on the actual finite
assignments stabilizes, including the padded end marker. The input
realizations are the assignments of the same frozen matching field. -/
theorem namedAssignedPrefix_eventually_eq
    (ω : Environment d) (cut : PhysicalBond d → Bool) (K : Set (Site d))
    (boxes cores : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hc : ∀ x, ∀ᶠ n in atTop, x ∈ cores n ↔ x ∈ K)
    (a : PhysicalDart d) (ha : NamedPathActive ω cut a)
    (hr : ∀ c : PhysicalDart d, NamedPathActive ω cut c → ∃ m, 0 < m ∧
      namedTurn ω K ((namedStep ω cut K)^[m] c) = (namedStep ω cut K)^[m] c ∧
      ∀ k, 0 < k → k < m →
        namedTurn ω K ((namedStep ω cut K)^[k] c) ≠ (namedStep ω cut K)^[k] c)
    (depth : ℕ) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (boxes n) cut
      ∀ (s : V.PathSigns ω) (flags : V.sites → Bool)
        (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
        (hcore : ∀ x : V.sites, x.val ∈ cores n → flags x = true),
        let B := V.exposureBoxOrientation ω s
        let C := V.exposureCompression ω s (cores n) flags hblank
        let J := V.exposureJumpLabelEquiv ω s (cores n) flags hblank hcore
        let O := V.orientationFromSigns ω (cores n) s
        let known := V.exposureKnown ω (cores n)
        ∀ (P : B.ActiveCompletions flags known), B.Realizes ω P.val → ∀ e : C.Label,
          physicalArrowName V ω (cores n) O (J e) = a →
          let Q := B.compressedCompletionsEquiv flags known
            (V.exposure_feasible ω s (cores n) flags hblank) P
          (tracePrefix (Q.val.next C.graph) e depth).map
            (Option.map (fun b => physicalArrowName V ω (cores n) O (J b))) =
          tracePrefix (namedFirstReturnAssignedNext ω cut K) a depth := by
  let next := namedFirstReturnAssignedNext ω cut K
  have hActive (k : ℕ) (x : PhysicalDart d) (hx : traceLabel next a k = some x) :
      NamedPathActive ω cut x := by
    induction k generalizing x with
    | zero =>
      have he : a = x := Option.some.inj hx
      exact he ▸ ha
    | succ k ih =>
      cases hh : traceLabel next a k with
      | none => simp [traceLabel,hh] at hx
      | some y =>
        apply namedFirstReturnAssignedNext_preserves_active ω cut K (ih y hh)
        simpa [traceLabel,hh,next] using hx
  have hlabel (k : ℕ) :
      ∀ᶠ n in atTop,
        let V := CutVolume.mk (boxes n) cut
        ∀ (s : V.PathSigns ω) (flags : V.sites → Bool)
          (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
          (hcore : ∀ x : V.sites, x.val ∈ cores n → flags x = true),
          let B := V.exposureBoxOrientation ω s
          let C := V.exposureCompression ω s (cores n) flags hblank
          let J := V.exposureJumpLabelEquiv ω s (cores n) flags hblank hcore
          let O := V.orientationFromSigns ω (cores n) s
          let known := V.exposureKnown ω (cores n)
          ∀ (P : B.ActiveCompletions flags known), B.Realizes ω P.val → ∀ e : C.Label,
            physicalArrowName V ω (cores n) O (J e) = a →
            let Q := B.compressedCompletionsEquiv flags known
              (V.exposure_feasible ω s (cores n) flags hblank) P
            (traceLabel (Q.val.next C.graph) e k).map
              (fun b => physicalArrowName V ω (cores n) O (J b)) = traceLabel next a k := by
    induction k with
    | zero =>
      apply Eventually.of_forall
      intro n V s flags hblank hcore B C J O known P hP e he Q
      exact congrArg some he
    | succ k ih =>
      cases hx : traceLabel next a k with
      | none =>
        filter_upwards [ih] with n hn V s flags hblank hcore B C J O known P hP e he Q
        have h := hn s flags hblank hcore P hP e he
        change (traceLabel (Q.val.next C.graph) e k).map
          (fun b => physicalArrowName V ω (cores n) O (J b)) = traceLabel next a k at h
        rw [hx] at h
        have hnil := Option.map_eq_none_iff.mp h
        simp only [traceLabel,hnil,hx,Option.bind_none,Option.map_none]
      | some c =>
        obtain ⟨m,hm,hstop,hprev⟩ := hr c (hActive k c hx)
        filter_upwards [ih,namedFirstReturnAssignedNext_eventually_eq ω cut K boxes cores
          hex hc c m hm hstop hprev] with n hn hNext V s flags hblank hcore B C J O known P hP e he Q
        have h := hn s flags hblank hcore P hP e he
        change (traceLabel (Q.val.next C.graph) e k).map
          (fun b => physicalArrowName V ω (cores n) O (J b)) = traceLabel next a k at h
        rw [hx] at h
        cases he' : traceLabel (Q.val.next C.graph) e k with
        | none => simp [he'] at h
        | some q =>
          rw [he'] at h
          have hq : physicalArrowName V ω (cores n) O (J q) = c := Option.some.inj h
          simp only [traceLabel,he',hx,Option.bind_some]
          exact hNext s flags hblank hcore P hP q hq
  induction depth with
  | zero =>
    apply Eventually.of_forall
    intro n V s flags hblank hcore B C J O known P hP e he Q
    rfl
  | succ k ih =>
    filter_upwards [ih,hlabel (k+1)] with n hk hs V s flags hblank hcore B C J O known P hP e he Q
    have h₁ := hk s flags hblank hcore P hP e he
    have h₂ := hs s flags hblank hcore P hP e he
    simp only [tracePrefix,List.map_concat]
    rw [h₁,h₂]


end LorentzMirror.Homogenization
