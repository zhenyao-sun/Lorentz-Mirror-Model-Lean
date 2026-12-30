import LorentzMirror.Homogenization.ZeroWalkAveragedEndpoints
import LorentzMirror.Homogenization.AnchoredCocycleOscillation

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- A physical cell cube indexed by coordinates between -R and R. -/
def zeroWalkCellWindow (d R : ℕ) : Finset (Site d) :=
  Finset.univ.image (anchorCubeCell (d := d) R)

theorem mem_zeroWalkCellWindow (R : ℕ) (x : Site d) :
    x ∈ zeroWalkCellWindow d R ↔ ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R := by
  constructor
  · intro h i
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    have hi := (q i).isLt
    simp only [anchorCubeCell]
    omega
  · intro hx
    let y (i : Fin d) := x i + (R : ℤ)
    have h0 i : 0 ≤ y i := by dsimp [y]; linarith [(hx i).1]
    have hi i : (y i).toNat < 2*R+1 := by
      have h := (hx i).2
      dsimp [y] at *
      omega
    let q : AmbientCell d (2*R+1) := fun i => ⟨(y i).toNat,hi i⟩
    refine Finset.mem_image.mpr ⟨q,Finset.mem_univ _,?_⟩
    ext i
    simp [anchorCubeCell,q,Int.toNat_of_nonneg (h0 i),y]

theorem zeroWalkCellWindow_card (R : ℕ) :
    (zeroWalkCellWindow d R).card = (2*R+1)^d := by
  unfold zeroWalkCellWindow
  rw [Finset.card_image_of_injective _ (show Function.Injective (anchorCubeCell (d := d) R) from by
    intro x y h
    funext i
    apply Fin.ext
    have h := congrFun h i
    dsimp [anchorCubeCell] at h
    omega)]
  simp [Fintype.card_pi,Finset.prod_const]

theorem zeroWalkCellWindow_add_mem (R : ℕ) (q a : Site d)
    (hq : q ∈ zeroWalkCellWindow d R) (ha : a ∈ zeroWalkCellWindow d (2*R)) :
    q+a ∈ zeroWalkCellWindow d (3*R) := by
  rw [mem_zeroWalkCellWindow] at hq ha ⊢
  intro i
  specialize hq i
  specialize ha i
  simp only [Pi.add_apply,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> omega

/-- An excessive cell offset forces an actual large coordinate jump of
the absolute walk. A single within-cell residue costs at most B. -/
theorem zeroWalk_outsideCellWindow_displacement (R : ℕ) (hR : 0 < R) (q : Site d)
    (t t₀ : AmbientCell d B)
    (hout : q ∉ zeroWalkCellWindow d (2*R)) :
    ∃ i, (R : ℝ) ≤ |(walkCellSite B q t i : ℝ) - (walkCellSite B 0 t₀ i : ℝ)| := by
  classical
  rw [mem_zeroWalkCellWindow] at hout
  push_neg at hout
  obtain ⟨i,hi⟩ := hout
  refine ⟨i,?_⟩
  have hb : 0 < (B : ℤ) := by exact_mod_cast NeZero.pos B
  have hneg : -((B : ℤ)-1) ≤ ((t i).val : ℤ)-((t₀ i).val : ℤ) := by
    have hh := (t₀ i).isLt
    omega
  have hpos : ((t i).val : ℤ)-((t₀ i).val : ℤ) ≤ (B : ℤ)-1 := by
    have hh := (t i).isLt
    omega
  have hbig : (R : ℤ) ≤ |(B : ℤ)*q i + ((t i).val : ℤ)-((t₀ i).val : ℤ)| := by
    by_cases hside : -(↑(2 * R) : ℤ) ≤ q i
    · have hi' : 2*(R : ℤ)+1 ≤ q i := by have := hi hside; omega
      have hm := mul_le_mul_of_nonneg_left hi' hb.le
      have hp : (R : ℤ) ≤ (B : ℤ)*q i + ((t i).val : ℤ)-((t₀ i).val : ℤ) := by
        nlinarith [mul_nonneg (show 0 ≤ (B : ℤ)-1 by omega) (show 0 ≤ (R : ℤ) by omega)]
      exact hp.trans (le_abs_self _)
    · have hi' : q i ≤ -(2*(R : ℤ)+1) := by omega
      have hm := mul_le_mul_of_nonneg_left hi' hb.le
      have hn : (R : ℤ) ≤ -((B : ℤ)*q i + ((t i).val : ℤ)-((t₀ i).val : ℤ)) := by
        nlinarith [mul_nonneg (show 0 ≤ (B : ℤ)-1 by omega) (show 0 ≤ (R : ℤ) by omega)]
      exact hn.trans (neg_le_abs _)
  have he : (R : ℝ) ≤ |(((B : ℤ)*q i + ((t i).val : ℤ)-((t₀ i).val : ℤ)) : ℝ)| := by
    exact_mod_cast hbig
  simpa [walkCellSite,Int.cast_add,Int.cast_mul,Int.cast_sub] using he

/-- The large-cell event in the physical walk is bounded by its
actual squared lattice displacement. Thus (20) bounds the event by
(C(n+1)/R^2) on the original Palm law. -/
theorem zeroWalkEndpointCube_tail_le (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (n R : ℕ) (hR : 0 < R) (C : ℝ)
    (hint : Integrable (fun h : ZeroWalkHistory b d B (n+1) =>
      ‖realSite (zeroWalkHistoryPosition L M K slope (n+1) h) -
        realSite (walkCellSite B 0 (zeroWalkHistoryStart (n+1) h).2)‖^2)
        (zeroWalkFinitePathLaw L M K slope p rank hr true (n+1)))
    (hbound :
      (∫ h : ZeroWalkHistory b d B (n+1),
        ‖realSite (zeroWalkHistoryPosition L M K slope (n+1) h) -
          realSite (walkCellSite B 0 (zeroWalkHistoryStart (n+1) h).2)‖^2
          ∂zeroWalkFinitePathLaw L M K slope p rank hr true (n+1)) ≤ C * (n+1)) :
    (∫⁻ h : ZeroWalkHistory b d B (n+1),
      if (∑ j : Fin (n+1), zeroWalkRecordOffset (zeroWalkHistoryRecords L M K slope true (n+1) h j))
        ∈ zeroWalkCellWindow d (2*R) then 0 else 1
        ∂zeroWalkFinitePathLaw L M K slope p rank hr true (n+1)) ≤
          ENNReal.ofReal (C*(n+1)/(R : ℝ)^2) := by
  let μ := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true (n+1)
  let D (h : ZeroWalkHistory b d B (n+1)) :=
    realSite (zeroWalkHistoryPosition L M K slope (n+1) h) -
      realSite (walkCellSite B 0 (zeroWalkHistoryStart (n+1) h).2)
  let off (h : ZeroWalkHistory b d B (n+1)) :=
    ∑ j : Fin (n+1), zeroWalkRecordOffset (zeroWalkHistoryRecords L M K slope true (n+1) h j)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  calc
    _ ≤ ∫⁻ h, ENNReal.ofReal (‖D h‖^2 / (R : ℝ)^2) ∂μ := by
      apply lintegral_mono
      intro h
      by_cases hmem : off h ∈ zeroWalkCellWindow d (2*R)
      · simpa only [off,show _ from hmem,ite_true] using
          (zero_le : 0 ≤ ENNReal.ofReal (‖D h‖^2 / (R : ℝ)^2))
      · have he := zeroWalk_outsideCellWindow_displacement R hR (off h)
          (zeroWalkHistoryView L M K slope (n+1) h).2 (zeroWalkHistoryStart (n+1) h).2 hmem
        obtain ⟨i,hi⟩ := he
        have hD : (R : ℝ) ≤ ‖D h‖ := by
          exact hi.trans (by
            change ‖(D h) i‖ ≤ ‖D h‖
            exact PiLp.norm_apply_le _ _)
        change (if off h ∈ _ then 0 else 1) ≤ _
        rw [ite_eq_right hmem,← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr
          (by simpa only [one_mul] using pow_le_pow_left₀ hR'.le hD 2))
    _ = ENNReal.ofReal ((∫ h, ‖D h‖^2 ∂μ) / (R : ℝ)^2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _) (Eventually.of_forall fun _ => by positivity),
        integral_div]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hbound (by positivity))

end LorentzMirror.Homogenization
