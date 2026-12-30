import LorentzMirror.Homogenization.FullHarmonicWalk

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
  (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O
local notation "A" => physicalPortWalkChart V ω K O

theorem actualOutgoing_nonempty (x : V.Interior ω K) :
    ((A).outgoing x.val.val).Nonempty := by
  obtain ⟨t, ht⟩ := V.physicalOrientation_reachesSink ω K s x
  rcases ht.cases_head with heq | ⟨v, ⟨e,he,_⟩, _⟩
  · cases heq
  · obtain ⟨p,hp⟩ := (physicalArrowName_tail_site V ω K O e x).mp he
    exact ⟨p,(mem_physicalOutgoingPorts_iff V ω K O _ _).mpr ⟨e,hp⟩⟩

def actualSourceArrow (t : V.Terminal) (ht : V.IsSource ω K O t) :
    V.Arrow ω K O :=
  ⟨V.terminalJump ω K t,ht⟩

/-- The physical walk mean as a potential on the actual finite vertex
types, evaluating a source immediately after its unique first arrow. -/
noncomputable def physicalHarmonicWalk (f : State d → ℂ) :
    V.Interior ω K ⊕ V.Terminal → ℂ :=
  Sum.elim
    (fun x => chartWalkMean A (.inl (x.val.val,(actualOutgoing_nonempty V ω K s x).choose)) f)
    (fun t => if h : V.IsSource ω K O t then
      chartWalkMean A (physicalArrowEnd V ω K O (actualSourceArrow V ω K s t h)) f
      else f t.val.state)

/-- The same finite harmonic value is obtained with any named port at
an interior site. -/
theorem physicalHarmonicWalk_interior (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x, ‖f x‖ ≤ R) (x : V.Interior ω K) (q : Port d) :
    physicalHarmonicWalk V ω K s f (.inl x) =
      chartWalkMean A (.inl (x.val.val,q)) f :=
  chartWalkMean_congr_incoming A x.val.val _ q f hR hf (actualOutgoing_nonempty V ω K s x)

theorem physicalHarmonicWalk_head (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x, ‖f x‖ ≤ R) (e : V.Arrow ω K O) :
    physicalHarmonicWalk V ω K s f ((G).head e) =
      chartWalkMean A (physicalArrowEnd V ω K O e) f := by
  have h := physicalArrowEnd_represents V ω K O e
  cases hh : (G).head e with
  | inl x =>
    rw [hh] at h
    obtain ⟨p,hp⟩ := h
    rw [hp]
    exact chartWalkMean_congr_incoming A x.val.val _ p f hR hf (actualOutgoing_nonempty V ω K s x)
  | inr t =>
    rw [hh] at h
    rw [h,chartWalkMean_terminal]
    change (if h : V.IsSource ω K O t then _ else _) = _
    exact dite_eq_right (head_terminal_not_source V ω K s hh)

/-- Substituting the actual finite stopped-walk value into the
terminal-zero energy identity requires no extra harmonic premise. -/
theorem physicalHarmonicWalk_star_zero (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x, ‖f x‖ ≤ R) (x : V.Interior ω K ⊕ V.Terminal) :
    ∑ e ∈ endpointFibre (G).tail x,
      (physicalHarmonicWalk V ω K s f ((G).head e) - physicalHarmonicWalk V ω K s f x) = 0 := by
  let u := physicalHarmonicWalk V ω K s f
  have hu := physicalHarmonicWalk_head V ω K s f hR hf
  have hs := V.physicalOrientation_reachesSink ω K s
  have hreal (x : V.Interior ω K) (L : ℂ → ℝ) (hL : ∀ q : PortCoin d → ℂ,
      L ((∑ c, q c) / (Fintype.card (PortCoin d) : ℂ)) =
        (∑ c, L (q c)) / (Fintype.card (PortCoin d) : ℝ)) :
      (G).outAverage (fun y => L (u y)) x = L (u (.inl x)) := by
    let p := (actualOutgoing_nonempty V ω K s x).choose
    have h := congrArg L (chartWalkMean_first_step A (.inl (x.val.val,p)) f hR hf)
    rw [hL] at h
    change L (u (.inl x)) = _ at h
    rw [← uniformCoin_exitStep V ω K O hs x (fun y => L (u y))]
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    cases he : physicalArrowCoin V ω K O (some x) c with
    | none => exact (physicalArrowCoin_live V ω K O hs x c he).elim
    | some e =>
      rw [physicalArrowCoin_nextHead V ω K O x p c e he,← hu e]
      rfl
  cases x with
  | inl x =>
    apply Complex.ext
    · simp only [Complex.re_sum,Complex.sub_re,Complex.zero_re]
      exact outgoing_real_star_zero G hs _ (fun y => hreal y Complex.re
        (fun q => by simp [Complex.div_natCast_re,Complex.re_sum])) x
    · simp only [Complex.im_sum,Complex.sub_im,Complex.zero_im]
      exact outgoing_real_star_zero G hs _ (fun y => hreal y Complex.im
        (fun q => by simp [Complex.div_natCast_im,Complex.im_sum])) x
  | inr t =>
    by_cases ht : V.IsSource ω K O t
    · let e := actualSourceArrow V ω K s t ht
      have he : endpointFibre (G).tail (.inr t) = {e} := by
        ext a
        simp only [endpointFibre,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        rw [V.tail_terminal_iff ω K O t a]
        exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      rw [he,Finset.sum_singleton,hu]
      change _ - (if h : V.IsSource ω K O t then
        chartWalkMean A (physicalArrowEnd V ω K O (actualSourceArrow V ω K s t h)) f
        else f t.val.state) = 0
      rw [dite_eq_left ht,sub_self]
    · have he : endpointFibre (G).tail (.inr t) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        have hh : (G).tail e = .inr t := by simpa [endpointFibre] using he
        have ht' := (V.tail_terminal_iff ω K O t e).mp hh
        apply ht
        rw [CutVolume.IsSource,← ht']
        exact e.property
      simp [he]

/-- Finite physical energy for the actual stopped-walk payoff, with the
exact signed source and sink masses. -/
theorem physicalHarmonicWalk_energy (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x, ‖f x‖ ≤ R) :
    let u := physicalHarmonicWalk V ω K s f
    (∑ e, Complex.normSq (u ((G).head e) - u ((G).tail e))) =
      ∑ t : V.Terminal, if V.IsSource ω K O t then -Complex.normSq (u (.inr t))
        else Complex.normSq (f t.val.state) := by
  dsimp only
  rw [physical_harmonic_energy_eq_terminalMass V ω K s _
    (physicalHarmonicWalk_star_zero V ω K s f hR hf)]
  exact Finset.sum_congr rfl fun t _ => by
    by_cases ht : V.IsSource ω K O t <;> simp [ht,physicalHarmonicWalk]

end LorentzMirror.Homogenization
