import LorentzMirror.Moments.FullBoxGroundingAverage
import LorentzMirror.Moments.ReportMomentAssembly
import LorentzMirror.Moments.FullBoxSignedCovariance

namespace LorentzMirror.Moments
open CutVolume DirectedNetwork LorentzMirror.Retention
open scoped Classical BigOperators ENNReal unitInterval

/-- The unchanged finite endpoint estimate follows from the actual
full-box witness estimate and numerical choices of the source scales. -/
theorem uniformCutMoment_of_fullBox_uncut_witness (n B b : ℕ) [NeZero B]
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16*(3^(n+3)+2) ≤ b)
    (L K M N : ℕ) (slope c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hK : K < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (hbudget : 2*(n+3)*N + (2*(M+1))*K ≤ B/3 + 1)
    (hcost : c + Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤ (flagLowerMass (n+3) p).toReal * N)
    (hWitness : ∀ (anchor : Site (n+3)) top, FullBoxWitnessBound anchor B b top p L K M slope
      (ENNReal.ofReal (Real.exp (-κ)))) :
    let face := B^((n+3)-1) - 2*(K*B^((n+3)-2))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let Q : ℝ := 8 * (L : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2
    let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    0 < face → η < 1 → 16*C*(10*Q+20) ≤ face → UniformCutMomentEstimate (n+3) B b p := by
  intro face η Q C hface hη hcov
  have hb' : 3 ≤ b := by
    have hh := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  have hb₀ : 0 < b := by omega
  have hd : 0 < n+3 := by omega
  obtain ⟨J20,h20⟩ := normalizedFullBox_jumpPower_of_uncut_witness p hp hB hb hd transverse hne
    L K M N hbudget slope c κ hc hκ hsmall hcost 20
  obtain ⟨J40,h40⟩ := normalizedFullBox_jumpPower_of_uncut_witness p hp hB hb hd transverse hne
    L K M N hbudget slope c κ hc hκ hsmall hcost 40
  obtain ⟨T,hT,htrace⟩ := normalizedFullBox_heatTrace_of_uncut_witness n B b hb' p L K M slope κ hκ
    hsmall hK hface hs transverse hne
  obtain ⟨U,_,hground⟩ := normalizedFullBox_ones_of_uncut_witness n B b hb' p L K M slope κ hκ
    hsmall hK hface hs transverse hne 0 hη
  let A : ℝ := 8 * (L : ℝ) * (L+1) +
    128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^3 / slope^2
  let var := 2 * (1 + 4*((2*(n+3) : ℕ) : ℝ)*A)
  have hvar : 0 ≤ var := by dsimp [var,A]; positivity
  let P20 := max J20 0
  let P40 := max J40 0
  let V := ((2*var)^20 * (2*(2*(n+3 : ℝ))^19))*P40
  let J := ((2:ℝ)^19*(2*(n+3 : ℝ))*(2*(2*(n+3 : ℝ))^19))*P20
  let D := V^(1/20 : ℝ)*T^(19/20 : ℝ)
  let Y := ((4*(n+3 : ℝ)+J)^(8/17 : ℝ)+
    D^(143/306 : ℝ)*J^(1/306 : ℝ)/(143/135-1))^(17/8 : ℝ)
  let K' := ((2:ℝ)^((82/39 : ℝ)-1))^2*2*((4*(n+3 : ℝ)+(4*(n+3 : ℝ)+P20))+(4*(n+3 : ℝ)+Y))
  let D' := 4*(n+3 : ℝ)+4*(n+3 : ℝ)^2*U
  let C' := (n+3 : ℝ)*(2:ℝ)^((41/20 : ℝ)-1)*
    ((4*(n+3 : ℝ)+K')+traversalConstant*D'^(1/40 : ℝ)*K'^(39/40 : ℝ))
  let C'' := (n+3 : ℝ)^(1/40 : ℝ)*C'
  refine ⟨max C'' 1, (by norm_num : (0:ℝ)<1).trans_le (le_max_right _ _), ?_⟩
  intro top rate hrate _
  let side := B*b^top
  let anchor : Site (n+3) := fun _ => -((side/2 : ℕ) : ℤ)
  let sites := cellSites anchor side
  let select := fullBoxMomentCoreRule (B := B) (top := top) anchor hb₀ L K M slope
  have hm (j : Fin (n+3)) (t : ℝ) (ht : 0 < t) :=
    normalizedFullBox_signed_covariance n B b top hb' anchor p rate L K M slope hK hs transverse hne j
      ht hη hface hcov
  have hsCard : sites.card = side^(n+3) := fullBox_card (B := B) (b := b) (top := top) anchor
  have hsites : 0 < sites.card := by rw [hsCard]; exact pow_pos (Nat.mul_pos (NeZero.pos B) (pow_pos hb₀ _)) _
  have h := PositiveMomentReport.expectedTerminalMoment_le_of_report_heat_and_jumps
    (select := select) hd hsites rate hrate
    (fun cut u x hx => fullBoxMomentCoreRule_isMarked anchor hb₀ L K M slope cut _ _ x hx)
    P20 P40 T var U (le_max_right _ _) (le_max_right _ _) hT hvar
    (fun j => (h20 anchor top rate j (hWitness anchor top)).trans (le_max_left _ _))
    (fun j => (h40 anchor top rate j (hWitness anchor top)).trans (le_max_left _ _))
    (htrace anchor top rate (hWitness anchor top)) hm
    (hground anchor top rate hrate (hWitness anchor top))
  rw [cube_eq_cellSites_centered]
  rw [show (1 - (41/20 : ℝ) / 2) = -(1/40) by norm_num]
  change expectedTerminalMoment sites _ p rate ≤ _
  refine h.trans ?_
  rw [hsCard, Nat.cast_pow]
  calc
    _ = C'' * ((side : ℝ)^(n+3) * (rate : ℝ)^(-(1/40) : ℝ)) := by
      dsimp [C'',C',D',K',Y,D,J,V,var,A,P20,P40]
      push_cast
      ring
    _ ≤ _ := by
      rw [mul_assoc (max C'' 1)]
      exact mul_le_mul_of_nonneg_right (le_max_left C'' 1) (by positivity)

end LorentzMirror.Moments
