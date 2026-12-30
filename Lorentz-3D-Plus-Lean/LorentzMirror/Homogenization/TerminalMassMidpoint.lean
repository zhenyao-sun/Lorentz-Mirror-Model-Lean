import LorentzMirror.Homogenization.TerminalMassPhysicalLimit
import LorentzMirror.Homogenization.RootedEnergy

open Filter MeasureTheory Set
open scoped Classical BigOperators NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b : ℕ} [NeZero b]

/-- Bond midpoints without any choice of direction. -/
def terminalMassBondMidpoint : PhysicalBond d → Space d :=
  Sym2.lift ⟨fun x y => (1/2:ℝ) • (realSite x+realSite y), fun x y => by simp only [add_comm]⟩

@[simp] theorem terminalMassBondMidpoint_eq (a : State d) :
    terminalMassBondMidpoint (physicalBond a) = bondMidpoint a := rfl

theorem norm_terminalMassMidpoint_sub_meshPoint (ε : ℝ) (hε : 0 ≤ ε) (x : Site d) (i : Fin d) :
    ‖ε • terminalMassBondMidpoint (physicalBond (x,(i,true))) - terminalMassMeshPoint ε x‖ =
      ε / 2 := by
  rw [terminalMassBondMidpoint_eq]
  have he : terminalMassMeshPoint ε x = ε • realSite x := by
    rfl
  rw [he,← smul_sub,norm_smul,Real.norm_of_nonneg hε,norm_bondMidpoint_sub_site]
  ring

/-- Moving the deterministic tests from the physical midpoint to the
positive base costs one mesh width times the expected normalized cut
count. The random harmonic readouts are the very same readouts in both sums. -/
theorem rootedDoubleSourceBoxMass_midpoint_sub_base_L1_tendsto
    (hd : 2 < d) (p : ℝ) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ j, l j ≤ u j)
    (rank : State d → ℕ) (φ : Space d → ℝ) (f : Space d → ℂ) {Cφ Cf : ℝ≥0}
    (hφ : LipschitzWith Cφ φ) (hf : LipschitzWith Cf f)
    (hφ₁ : ∀ x, |φ x| ≤ 1) (hf₁ : ∀ x, ‖f x‖ ≤ 1)
    (U : ℕ → State d → RootedSignedSample b d → ℂ) (hU : ∀ k a s, ‖U k a s‖ ≤ 1) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    Tendsto (fun k => ∫ s : RootedSignedSample b d,
      ‖(((ε k)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε k) l u, ∑ i : Fin d,
        rootedDoubleSourceMassSlot rank (x,(i,true))
          (fun r => φ (ε k • terminalMassBondMidpoint r))
          (fun r => f (ε k • terminalMassBondMidpoint r)) (U k) s) -
        rootedDoubleSourceBoxMass (ε k) l u rank (φ ∘ terminalMassMeshPoint (ε k))
          (f ∘ terminalMassMeshPoint (ε k)) (U k) s‖
      ∂rootedSignedLaw b d p (rate k)) atTop (𝓝 0) := by
  intro rate
  let C : ℝ := 4*Cφ+2*Cf
  let μ k := rootedSignedLaw b d p (rate k)
  have hC : 0 ≤ C := by unfold C; positivity
  have hpoint (k : ℕ) (x : Site d) (i : Fin d) (s : RootedSignedSample b d) :
      let a : State d := (x,(i,true))
      let P := terminalMassMeshPoint (ε k) x
      let Q := ε k • terminalMassBondMidpoint (physicalBond a)
      ‖rootedDoubleSourceMassSlot rank a (fun _ => φ Q) (fun _ => f Q) (U k) s -
        rootedDoubleSourceMassSlot rank a (fun _ => φ P) (fun _ => f P) (U k) s‖ ≤
        (terminalMassPalmGate (b := b) rank a).indicator (fun _ => C*ε k) s := by
    dsimp only
    let a : State d := (x,(i,true))
    let P := terminalMassMeshPoint (ε k) x
    let Q := ε k • terminalMassBondMidpoint (physicalBond a)
    change ‖rootedDoubleSourceMassSlot rank a (fun _ => φ Q) (fun _ => f Q) (U k) s -
      rootedDoubleSourceMassSlot rank a (fun _ => φ P) (fun _ => f P) (U k) s‖ ≤
      (terminalMassPalmGate (b := b) rank a).indicator (fun _ => C*ε k) s
    by_cases hs : s ∈ terminalMassPalmGate (b := b) rank a
    · have hs' : rootedDoubleSourceProjection s ∈ doubleSourceEvent a rank := hs
      simp only [rootedDoubleSourceMassSlot,if_pos hs',Set.indicator_of_mem hs]
      have hQ : ‖Q-P‖ = ε k/2 := norm_terminalMassMidpoint_sub_meshPoint (ε k) (hε k).le x i
      have hφs : |φ Q-φ P| ≤ (Cφ:ℝ)*(ε k/2) := by
        calc
          _ = dist (φ Q) (φ P) := by rw [dist_eq_norm,Real.norm_eq_abs]
          _ ≤ (Cφ:ℝ) * dist Q P := hφ.dist_le_mul Q P
          _ = _ := by rw [dist_eq_norm,hQ]
      have hfs : ‖f Q-f P‖ ≤ (Cf:ℝ)*(ε k/2) := by
        simpa only [dist_eq_norm,hQ] using hf.dist_le_mul Q P
      let A := f Q - U k a s + (f Q - U k (reverseState a) s)
      let D := f P - U k a s + (f P - U k (reverseState a) s)
      have hA : ‖A‖ ≤ 4 := by
        exact (norm_add_le _ _).trans (by
          linarith [norm_sub_le (f Q) (U k a s),norm_sub_le (f Q) (U k (reverseState a) s),
            hf₁ Q,hU k a s,hU k (reverseState a) s])
      have hD : ‖A-D‖ ≤ (Cf:ℝ)*ε k := by
        rw [show A-D = (f Q-f P)+(f Q-f P) by unfold A D; abel]
        exact (norm_add_le _ _).trans (by linarith)
      change ‖(2 * φ Q) • A - (2 * φ P) • D‖ ≤ _
      rw [show (2 * φ Q) • A - (2 * φ P) • D =
        (2 * (φ Q-φ P)) • A + (2*φ P) • (A-D) by module]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      calc
        _ ≤ (2 * ((Cφ:ℝ)*(ε k/2))) * 4 + (2 * 1) * ((Cf:ℝ)*ε k) := by
          have hε₀ : 0 ≤ ε k := (hε k).le
          gcongr <;> first | positivity | exact hφ₁ P
        _ = _ := by unfold C; ring
    · have hs' : rootedDoubleSourceProjection s ∉ doubleSourceEvent a rank := hs
      simp [rootedDoubleSourceMassSlot,hs',Set.indicator_of_notMem hs]
  have hcard := terminalMassSites_scaled_card_tendsto ε hε hlim l u hlu
  have hvan := (hlim.mul hcard).const_mul ((d:ℝ)*C)
  rw [zero_mul,mul_zero] at hvan
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvan
    (fun _ => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
  haveI : IsProbabilityMeasure (μ k) := by
    unfold μ rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
    infer_instance
  let F (x : Site d) (i : Fin d) :=
    (terminalMassPalmGate (b := b) rank (x,(i,true))).indicator (fun _ => C*ε k)
  have hFi (x i) : Integrable (F x i) (μ k) :=
    (integrable_const _).indicator (terminalMassPalmGate_measurableSet p (rate k) rank _)
  calc
    _ ≤ ∫ s, (ε k)^(d-2) * ∑ x ∈ terminalMassSites (ε k) l u, ∑ i, F x i s ∂μ k := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun i _ => hFi x i).const_mul _) ?_
      exact ae_of_all _ fun s => by
        dsimp only [rootedDoubleSourceBoxMass]
        rw [← smul_sub,norm_smul,Real.norm_of_nonneg (pow_nonneg (hε k).le _),← Finset.sum_sub_distrib]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hε k).le _)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        simpa only [rootedDoubleSourceMassSlot,Function.comp_apply] using hpoint k x i s
    _ ≤ (ε k)^(d-2) * ∑ _x ∈ terminalMassSites (ε k) l u, ∑ _i : Fin d,
        (rate k:ℝ) * (C*ε k) := by
      rw [integral_const_mul,integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun i _ => hFi x i)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hε k).le _)
      apply Finset.sum_le_sum
      intro x _
      rw [integral_finsetSum _ fun i _ => hFi x i]
      apply Finset.sum_le_sum
      intro i _
      dsimp only [F]
      rw [integral_indicator (terminalMassPalmGate_measurableSet p (rate k) rank _),
        setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (terminalMassPalmGate_mass_le p (rate k) rank _)
        (mul_nonneg hC (hε k).le)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
      change (ε k)^(d-2) * (↑(terminalMassSites (ε k) l u).card * ((d:ℝ)*((ε k)^2*(C*ε k)))) = _
      have hp : (ε k)^d = (ε k)^(d-2) * (ε k)^2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hp]
      ring

end
end LorentzMirror.Homogenization
