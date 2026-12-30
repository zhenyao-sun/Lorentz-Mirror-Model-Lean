import LorentzMirror.Homogenization.FiniteBoxExterior

open Filter
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

private theorem namedStop_site_mem (ω : Environment d) (K : Set (Site d)) (a : State d)
    (h : namedTurn ω K (.inl a) = .inl a) : a.1 ∈ K := by
  by_contra hn
  have he : (a.1, ω a.1 a.2) = a := Sum.inl.inj (by simpa only [namedTurn,ite_eq_right hn] using h)
  exact (Matching.apply_ne (ω a.1) a.2) (congrArg Prod.snd he)

/-- Active named departures at a retained vertex or a genuine terminal
have an identical finite first-return name and length on exhausting
boxes. The exterior matching can be filled arbitrarily at each size. -/
theorem namedReturn_boxMatching_eventually_eq (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (boxes cores : ℕ → Finset (Site d)) (η : ℕ → Environment d)
    (hη : ∀ n x, x ∈ boxes n → η n x = ω x)
    (hbox : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcore : ∀ x, ∀ᶠ n in atTop, x ∈ cores n ↔ x ∈ K)
    (a : PhysicalDart d) (ha : NamedPathActive ω cut a)
    (hstop : namedTurn ω K a = a)
    (hr : ∃ m, 0 < m ∧
      namedTurn ω K ((namedStep ω cut K)^[m] a) = (namedStep ω cut K)^[m] a ∧
      ∀ k, 0 < k → k < m →
        namedTurn ω K ((namedStep ω cut K)^[k] a) ≠ (namedStep ω cut K)^[k] a) :
    ∀ᶠ n in atTop,
      namedReturn (η n) (finiteBoxCut (CutVolume.mk (boxes n) cut)) (cores n : Set (Site d)) a =
        namedReturn ω cut K a := by
  obtain ⟨m,hm,hhit,hprev⟩ := hr
  have hlim := eventually_finiteFirstReturn_name_eq ω cut K boxes cores a m hm hbox hcore hhit hprev
  have hstart : ∀ᶠ n in atTop, ∃ e : (CutVolume.mk (boxes n) cut).Jump ω (cores n),
      finiteDartName _ e.val.val = a := by
    cases a with
    | inr t =>
      filter_upwards [hbox t.1] with n hn
      let V := CutVolume.mk (boxes n) cut
      let p : V.PortAt := (⟨t.1,hn⟩,t.2)
      have hp : V.IsTerminated p := Or.inr ha
      exact ⟨V.terminalJump ω (cores n) ⟨p,hp⟩,rfl⟩
    | inl t =>
      have ht := namedStop_site_mem ω K t hstop
      filter_upwards [hbox t.1,hcore t.1] with n hn hk
      exact active_siteJump_name (CutVolume.mk (boxes n) cut) ω (cores n) t hn (hk.mpr ht)
        (active_of_fewer_kept (boxKept_subset_infinite cut (boxes n)) ha)
  filter_upwards [hlim,hstart,hbox (physicalDartSite a)] with n hn ⟨e,he⟩ hsite
  have hh := namedReturn_finiteBoxCut (CutVolume.mk (boxes n) cut) ω (cores n) e
  obtain ⟨hlen,hend⟩ := hn e he
  change finiteDartName (CutVolume.mk (boxes n) cut)
    ((CutVolume.mk (boxes n) cut).reverseJump ω (cores n) e).val.val = _ at hend
  rw [he,hlen,hend] at hh
  rw [namedReturn_boxCut_congr (CutVolume.mk (boxes n) cut) (η n) ω (hη n)
    (cores n : Set (Site d)) a hsite,hh,namedReturn_eq_of_witness ω cut K a m hm hhit hprev]

private theorem namedFirstReturnAssignedNext_isStop (ω : Environment d)
    (cut : PhysicalBond d → Bool) (K : Set (Site d)) (a b : PhysicalDart d)
    (h : namedFirstReturnAssignedNext ω cut K a = some b) :
    namedTurn ω K b = b := by
  unfold namedFirstReturnAssignedNext namedReturn at h
  by_cases hret : ∃ m, 0 < m ∧
      namedTurn ω K ((namedStep ω cut K)^[m] a) = (namedStep ω cut K)^[m] a
  · rw [dite_eq_left hret] at h
    let z := (namedStep ω cut K)^[Nat.find hret] a
    have hz : namedTurn ω K z = z := (Nat.find_spec hret).2
    change (match some (Nat.find hret,z) with
      | some (_,Sum.inl x) => some (namedTurn ω ∅ (.inl x))
      | _ => none) = some b at h
    cases hb : z with
    | inr t => simp [hb] at h
    | inl x =>
      rw [hb] at hz
      have hx := namedStop_site_mem ω K x hz
      have he : namedTurn ω ∅ (.inl x) = b := Option.some.inj (by simpa only [hb] using h)
      rw [← he]
      simp [namedTurn,hx]
  · rw [dite_eq_right hret] at h
    contradiction

/-- The chronological finite-box prefix equals its infinite named
counterpart eventually, even when the matching is reconstructed from
each finite sample by an arbitrary exterior extension. -/
theorem namedAssignedPrefix_boxMatching_eventually_eq (ω : Environment d)
    (cut : PhysicalBond d → Bool) (K : Set (Site d)) (boxes cores : ℕ → Finset (Site d))
    (η : ℕ → Environment d) (hη : ∀ n x, x ∈ boxes n → η n x = ω x)
    (hbox : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcore : ∀ x, ∀ᶠ n in atTop, x ∈ cores n ↔ x ∈ K)
    (a : PhysicalDart d) (ha : NamedPathActive ω cut a)
    (hstop : namedTurn ω K a = a)
    (hr : ∀ a, NamedPathActive ω cut a → ∃ m, 0 < m ∧
      namedTurn ω K ((namedStep ω cut K)^[m] a) = (namedStep ω cut K)^[m] a ∧
      ∀ k, 0 < k → k < m →
        namedTurn ω K ((namedStep ω cut K)^[k] a) ≠ (namedStep ω cut K)^[k] a)
    (depth : ℕ) :
    ∀ᶠ n in atTop,
      tracePrefix (namedFirstReturnAssignedNext (η n) (finiteBoxCut (CutVolume.mk (boxes n) cut))
        (cores n : Set (Site d))) a depth =
      tracePrefix (namedFirstReturnAssignedNext ω cut K) a depth := by
  let P := namedFirstReturnAssignedNext ω cut K
  let Q (n : ℕ) := namedFirstReturnAssignedNext (η n) (finiteBoxCut (CutVolume.mk (boxes n) cut))
    (cores n : Set (Site d))
  have hActive (j : ℕ) (b : PhysicalDart d) (hb : traceLabel P a j = some b) :
      NamedPathActive ω cut b ∧ namedTurn ω K b = b := by
    induction j generalizing b with
    | zero => exact Option.some.inj hb ▸ ⟨ha,hstop⟩
    | succ j ih =>
      cases hh : traceLabel P a j with
      | none => simp [traceLabel,hh] at hb
      | some x =>
        have hnext : P x = some b := by simpa only [traceLabel,hh,Option.bind_some] using hb
        exact ⟨namedFirstReturnAssignedNext_preserves_active ω cut K (ih x hh).1 hnext,
          namedFirstReturnAssignedNext_isStop ω cut K x b hnext⟩
  have hnext (b : PhysicalDart d) (hb : NamedPathActive ω cut b)
      (hs : namedTurn ω K b = b) : ∀ᶠ n in atTop, Q n b = P b := by
    have hlim := namedReturn_boxMatching_eventually_eq ω cut K boxes cores η hη hbox hcore
      b hb hs (hr b hb)
    cases h : namedReturn ω cut K b with
    | none =>
      filter_upwards [hlim] with n hn
      simp only [Q,P,namedFirstReturnAssignedNext,hn,h]
    | some z =>
      rcases z with ⟨m,z⟩
      cases z with
      | inr z =>
        filter_upwards [hlim] with n hn
        simp only [Q,P,namedFirstReturnAssignedNext,hn,h]
      | inl z =>
        filter_upwards [hlim,hbox z.1] with n hn hz
        simp only [Q,P,namedFirstReturnAssignedNext,hn,h,namedTurn,Set.mem_empty_iff_false,
          ite_false,hη n _ hz]
  have hlabel (j : ℕ) : ∀ᶠ n in atTop, traceLabel (Q n) a j = traceLabel P a j := by
    induction j with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ j ih =>
      cases hh : traceLabel P a j with
      | none =>
        filter_upwards [ih] with n hn
        simp only [traceLabel,hn,hh,Option.bind_none]
      | some b =>
        filter_upwards [ih,hnext b (hActive j b hh).1 (hActive j b hh).2] with n hn hq
        simp only [traceLabel,hn,hh,Option.bind_some,hq]
  change ∀ᶠ n in atTop, tracePrefix (Q n) a depth = tracePrefix P a depth
  induction depth with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ j ih =>
    filter_upwards [ih,hlabel (j+1)] with n hn hq
    simp only [tracePrefix,hn,hq]

end LorentzMirror.Homogenization
