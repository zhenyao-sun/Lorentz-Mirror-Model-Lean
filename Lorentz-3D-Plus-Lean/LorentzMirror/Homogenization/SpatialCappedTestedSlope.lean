import LorentzMirror.Homogenization.SpatialCappedPairing

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 750000 in
/-- Fixed-cap spatial slope passage on the common physical
subsequence. Every route letter uses its original window geometry,
its actual outgoing flag, and the same ordinary-law slot field. -/
theorem exposedCappedAnchorIntegral_tested_limit
    (L M K h : ℝ)
    (E : ℕ → Set (RootedZeroSignedSample b d)) (S : ℕ → Finset (State d))
    (D : ∀ j, DeparturePartition b d (S j) (Fin j → Bool))
    (hinclude : cappedAnchorWordCylinders (B := B) L M K h ⊆ Set.range E)
    (hflag : ∀ a : State d, ∃ j : ℕ, E j = {z : RootedZeroSignedSample b d | z.2 a = true})
    (hzero : ∀ j (z : RootedZeroSignedSample b d) (l : Fin j),
      (D j).zero (B := B) L M K h z l = decide (zeroDepartureView (B := B) L M K h z ∈ E l))
    (hplus : ∀ j (z : RootedSignedSample b d) (l : Fin j),
      (D j).positive (B := B) L M K h z l =
        decide ((forgetRootedCuts z, fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E l))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (r m : ℕ → ℕ) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n)))
      atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (k : Space d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (i : Fin d) (J : ℕ) :
    let μ₀ := zeroObservedLaw b d p rank
    let W a n := normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank p
      (rates (r n)) (ε (r n)) k a (Z (r n))
    let words := (finite_cappedOriginalAnchorWords (B := B) (b := b) L M K h 0 i J).toFinset
    ∀ w : PhysicalDart d → Lp ℂ 2 (τ.prod μ₀),
      (∀ a (g : Lp ℂ 2 (τ.prod μ₀)), Tendsto (fun n => ∫ v, star (W a n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ (w a) g))) →
      ∀ (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ),
      let A n x := ∫ z, Z (r n) z * exposedCappedAnchorIntegral (B := B) L M K h rank
        (midpointFourierPayoff k (ε (r n))) (ε (r n)) (fun j => ⌊x j / (ε (r n) * B)⌋) i J z
        ∂rootedSignedLaw b d p (rates (r n))
      let c word a t (z : RootedZeroSignedSample b d) :=
        cappedLetterCoefficient a t ((cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero
          (B := B) L M K h z)
      let slope word a t := ∫ v, star (w (cappedLetterSlot B a t) v) * (ψ v.1 * star (c word a t v.2))
        ∂τ.prod μ₀
      Tendsto (fun n => ∫ x, ψ x * star (A n x) ∂τ) atTop
        (𝓝 (∑ word ∈ words, ∑ l : Fin word.length,
          (slope word word[l] true + slope word word[l] false))) := by
  intro μ₀ W words w hw ψ hψ Mψ hψb A c slope
  let F n word a t x := ψ x * star (∫ z, cappedPhysicalLetterTerm (B := B) L M K h rank (ε (r n))
    k i J word a t (Z (r n)) x z ∂rootedSignedLaw b d p (rates (r n)))
  have hF (n : ℕ) (word : OriginalRouteWord d) (a : OriginalRouteLetter d) (t : Bool) : Integrable (F n word a t) τ :=
    integrable_cappedPhysicalLetterPairing (B := B) L M K h rank p (rates (r n)) (ε (r n)) (hε (r n))
      k i J word a t (Z (r n)) (hZ (r n)) (hZb (r n)) τ ψ hψ Mψ hψb
  have ht (word : OriginalRouteWord d) (a : OriginalRouteLetter d) (t : Bool) :
      Tendsto (fun n => ∫ x, F n word a t x ∂τ) atTop (𝓝 (slope word a t)) := by
    obtain ⟨j,read,hP,hQ⟩ := exists_cappedAnchorLetterCoefficients (B := B) L M K h 0 i J word a
      E S D hinclude hflag hzero hplus
    let forget (l : ℕ) (hl : j ≤ l) (u : Fin l → Bool) : Fin j → Bool := fun a => u (Fin.castLE hl a)
    have hP' (l : ℕ) (hl : j ≤ l) z : forget l hl ((D l).positive (B := B) L M K h z) =
        (D j).positive (B := B) L M K h z := by
      funext a
      simp [forget,hplus]
    have hQ' (l : ℕ) (hl : j ≤ l) z : forget l hl ((D l).zero (B := B) L M K h z) =
        (D j).zero (B := B) L M K h z := by
      funext a
      simp [forget,hzero]
    exact cappedPhysicalLetterTerm_tested_limit (B := B) D j forget L M K h hP' hQ' rank hr hb
      p rates ε hε hrate r m hm hnull τ k Z hZ hZb i J word a t read hP hQ _ (hw _) ψ hψ Mψ hψb
  have hsum := tendsto_finsetSum words fun word _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin word.length)) fun l _ => (ht word word[l] true).add (ht word word[l] false)
  refine hsum.congr fun n => ?_
  let G (word : OriginalRouteWord d) (l : Fin word.length) (x : Space d) :=
    F n word word[l] true x + F n word word[l] false x
  have hG (word : OriginalRouteWord d) (l : Fin word.length) : Integrable (G word l) τ :=
    (hF n word word[l] true).add (hF n word word[l] false)
  let H (word : OriginalRouteWord d) (x : Space d) := ∑ l, G word l x
  have hH (word : OriginalRouteWord d) : Integrable (H word) τ :=
    integrable_finsetSum _ fun l _ => hG word l
  have he (word : OriginalRouteWord d) :
      (∑ l : Fin word.length, ((∫ x, F n word word[l] true x ∂τ) + (∫ x, F n word word[l] false x ∂τ))) =
        ∫ x, H word x ∂τ := by
    change _ = ∫ x, (∑ l : Fin word.length, G word l x) ∂τ
    rw [integral_finsetSum (μ := τ) (f := G word) Finset.univ (fun l _ => hG word l)]
    exact Finset.sum_congr rfl fun l _ => (integral_add (hF n word word[l] true) (hF n word word[l] false)).symm
  change (∑ word ∈ words, ∑ l : Fin word.length,
    ((∫ x, F n word word[l] true x ∂τ) + (∫ x, F n word word[l] false x ∂τ))) =
      ∫ x, ψ x * star (A n x) ∂τ
  rw [Finset.sum_congr rfl (fun word _ => he word),
    ← integral_finsetSum (μ := τ) (f := H) words (fun word _ => hH word)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hpos : 0 < (rates (r n) : ℝ) := by rw [hrate]; exact pow_pos (hε (r n)) _
  have hA := cappedAnchorExpectation_eq_finite_letter_pairings (B := B) L M K h rank hr hb p
    (rates (r n)) hpos (ε (r n)) (hε (r n)) k i J (Z (r n)) (hZ (r n)) (hZb (r n)) x
  dsimp only [A] at hA ⊢
  rw [hA]
  simp only [star_sum,star_add,Finset.mul_sum,F,mul_add,H,G,words]

end LorentzMirror.Homogenization
