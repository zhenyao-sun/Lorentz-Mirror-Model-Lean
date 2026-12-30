import LorentzMirror.Homogenization.HarmonicTerminalEnergy
import LorentzMirror.Moments.DirichletBoundary

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

theorem outgoing_real_star_zero {I T E : Type*} [Fintype I] [Fintype E]
    (G : DirectedNetwork I T E) (hs : G.ReachesSink) (u : I ⊕ T → ℝ)
    (hu : G.Harmonic u) (x : I) :
    (∑ e ∈ endpointFibre G.tail (.inl x), (u (G.head e) - u (.inl x))) = 0 := by
  let p (e : E) := G.tail e = .inl x
  let S := Finset.univ.filter p
  have he : endpointFibre G.tail (.inl x) = S := by ext e; simp [endpointFibre,S,p]
  have hsum (f : E → ℝ) : (∑ e ∈ S, f e) = G.outFlux f x := by
    unfold DirectedNetwork.outFlux
    exact (Finset.sum_filter p f).trans (Finset.sum_congr rfl fun e _ => by
      by_cases hp : p e <;> simp only [p] at hp <;> simp [p,hp])
  have h := (div_eq_iff (G.positive_outDegree hs x).ne').mp (hu x)
  change G.outFlux (fun e => u (G.head e)) x = u (.inl x) * G.outDegree x at h
  rw [he,Finset.sum_sub_distrib, hsum (fun e => u (G.head e)),h]
  have hcard : (S.card : ℝ) = G.outDegree x := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,DirectedNetwork.outDegree] using
      hsum (fun _ => (1 : ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul, hcard]
  ring

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
  (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O

theorem head_terminal_not_source {e : V.Arrow ω K O} {t : V.Terminal}
    (ht : (G).head e = .inr t) : ¬ V.IsSource ω K O t := by
  intro h
  have he := (V.head_terminal_iff ω K O t e).mp ht
  have hf := e.property
  change (O).forward (V.terminalJump ω K t) = true at h
  simp only [he,(O).reverse_forward,h,Bool.not_true,Bool.false_eq_true] at hf

/-- The actual retained finite graph has a complex harmonic solution
for any sink payoff. The source values are fixed by their unique
outgoing arrows, including arrows directly joining two terminals. -/
theorem physical_harmonicTerminal_exists (g : V.Terminal → ℂ) :
    ∃ u : V.Interior ω K ⊕ V.Terminal → ℂ,
      (∀ t, ¬ V.IsSource ω K O t → u (.inr t) = g t) ∧
      (∀ x, ∑ e ∈ endpointFibre (G).tail x, (u ((G).head e) - u x) = 0) := by
  have hb := V.orientationFromSigns_balanced ω K s
  have hg := V.reachesGround ω K O
  have hs := (G).reachesSink_of_balanced hb hg
  obtain ⟨re,hre,_⟩ := (G).harmonic_existsUnique hb hg (fun t => (g t).re)
  obtain ⟨im,him,_⟩ := (G).harmonic_existsUnique hb hg (fun t => (g t).im)
  let w : V.Interior ω K ⊕ V.Terminal → ℂ := Sum.elim (fun x => ⟨re x,im x⟩) g
  let out (t : V.Terminal) (ht : V.IsSource ω K O t) : V.Arrow ω K O :=
    ⟨V.terminalJump ω K t, ht⟩
  let u : V.Interior ω K ⊕ V.Terminal → ℂ := Sum.elim (fun x => w (.inl x))
    (fun t => if ht : V.IsSource ω K O t then w ((G).head (out t ht)) else g t)
  have hu (e : V.Arrow ω K O) : u ((G).head e) = w ((G).head e) := by
    cases ht : (G).head e with
    | inl x => rfl
    | inr t =>
      have hn := head_terminal_not_source V ω K s ht
      change (if h : V.IsSource ω K O t then w ((G).head (out t h)) else g t) = g t
      rw [dite_eq_right hn]
  refine ⟨u, fun t ht => ?_, fun x => ?_⟩
  · change (if h : V.IsSource ω K O t then w ((G).head (out t h)) else g t) = g t
    rw [dite_eq_right ht]
  · cases x with
    | inl x =>
      simp_rw [hu]
      change (∑ e ∈ endpointFibre (G).tail (.inl x), (w ((G).head e) - w (.inl x))) = 0
      have hRe (z : V.Interior ω K ⊕ V.Terminal) :
          (w z).re = DirectedNetwork.potential re (fun t => (g t).re) z := by cases z <;> rfl
      have hIm (z : V.Interior ω K ⊕ V.Terminal) :
          (w z).im = DirectedNetwork.potential im (fun t => (g t).im) z := by cases z <;> rfl
      apply Complex.ext
      · simp only [Complex.re_sum,Complex.sub_re,hRe,Complex.zero_re]
        exact outgoing_real_star_zero G hs _ hre x
      · simp only [Complex.im_sum,Complex.sub_im,hIm,Complex.zero_im]
        exact outgoing_real_star_zero G hs _ him x
    | inr t =>
      by_cases ht : V.IsSource ω K O t
      · have he : endpointFibre (G).tail (.inr t) = {out t ht} := by
          ext e
          simpa only [endpointFibre,Finset.mem_filter,Finset.mem_univ,true_and,
            Finset.mem_singleton] using (V.tail_terminal_iff ω K O t e).trans
              (show e.val = V.terminalJump ω K t ↔ e = out t ht from
                ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
        rw [he,Finset.sum_singleton,hu]
        change _ - (if h : V.IsSource ω K O t then w ((G).head (out t h)) else g t) = 0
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

/-- The actual harmonic sink extension attains the finite energy versus
sink-count bound, with no harmonic existence hypothesis. -/
theorem physical_harmonicTerminal_energy_le (g : V.Terminal → ℂ)
    (hg : ∀ t, ¬ V.IsSource ω K O t → Complex.normSq (g t) ≤ 1) :
    ∃ u : V.Interior ω K ⊕ V.Terminal → ℂ,
      (∀ t, ¬ V.IsSource ω K O t → u (.inr t) = g t) ∧
      (∀ x, ∑ e ∈ endpointFibre (G).tail x, (u ((G).head e) - u x) = 0) ∧
      (∑ e, Complex.normSq (u ((G).head e) - u ((G).tail e))) ≤
        ∑ t : V.Terminal, if V.IsSource ω K O t then (0 : ℝ) else 1 := by
  obtain ⟨u,hu,h⟩ := physical_harmonicTerminal_exists V ω K s g
  refine ⟨u,hu,h, physical_harmonic_energy_le_sinkCount V ω K s u h fun t ht => ?_⟩
  rw [hu t ht]
  exact hg t ht

end LorentzMirror.Homogenization
