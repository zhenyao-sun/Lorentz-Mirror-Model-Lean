import LorentzMirror.Homogenization.SpatialCappedAnchorReindex
import LorentzMirror.Homogenization.RefinedDeparturePairing

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The two endpoint choices for a relative comparison letter. -/
def cappedLetterSlot (B : ℕ) (a : OriginalRouteLetter d) (first : Bool) : PhysicalDart d :=
  .inl (if first then a.firstPort (gridCellCorner B 0) else a.lastPort (gridCellCorner B 0))

def cappedLetterCoefficient (a : OriginalRouteLetter d) (first : Bool) (x : Bool × Bool) : ℂ :=
  if first then cappedAnchorFirstCoefficient a x else cappedAnchorLastCoefficient a x

theorem norm_cappedLetterCoefficient_le (a : OriginalRouteLetter d) (first : Bool) (s : Bool × Bool) :
    ‖cappedLetterCoefficient a first s‖ ≤ 1 := by
  have h : ‖cappedAnchorLetterSign a‖ = 1 := by unfold cappedAnchorLetterSign; split <;> simp
  cases first <;> simp only [cappedLetterCoefficient,Bool.false_eq_true,if_false,if_true,
    cappedAnchorFirstCoefficient,cappedAnchorLastCoefficient] <;> split <;> simp [h]

/-- The physical one-letter term, using the actual observation at the
moving spatial cell and the unaltered whole-sample multiplier. -/
noncomputable def cappedPhysicalLetterTerm (L M K h : ℝ) (rank : State d → ℕ)
    (ε : ℝ) (k : Space d) (i : Fin d) (J : ℕ) (word : OriginalRouteWord d)
    (a : OriginalRouteLetter d) (first : Bool) (Z : RootedSignedSample b d → ℂ)
    (x : Space d) (z : RootedSignedSample b d) : ℂ :=
  let q : Site d := fun j => ⌊x j / (ε * B)⌋
  let c := (cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).positive
    (B := B) L M K h (shiftPositiveObserved (B := B) q (observePositiveSigns rank z))
  Z z * cappedLetterCoefficient a first c *
    (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k ε)
      (shiftDart (cellOffset B q) (cappedLetterSlot B a first)) z / (ε : ℂ))

variable {PP AA : ℕ → Type*} [∀ j, Fintype (PP j)] [∀ j, Fintype (AA j)]
variable [∀ j, MeasurableSpace (AA j)] [∀ j, MeasurableSingletonClass (AA j)]

/-- Each actual capped anchor letter passes through the common weak
slot subsequence against the same bounded spatial test. The first
and last endpoints both use the actual symmetric sign observation. -/
theorem cappedPhysicalLetterTerm_tested_limit
    (D : ∀ j, DeparturePartition b d (PP j) (AA j)) (j : ℕ)
    (forget : ∀ m, j ≤ m → AA m → AA j) (L M K h : ℝ)
    (hplus : ∀ m (hm : j ≤ m) z, forget m hm ((D m).positive (B := B) L M K h z) =
      (D j).positive (B := B) L M K h z)
    (hzero : ∀ m (hm : j ≤ m) z, forget m hm ((D m).zero (B := B) L M K h z) =
      (D j).zero (B := B) L M K h z)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (r m : ℕ → ℕ) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n)))
      atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (k : Space d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (i : Fin d) (J : ℕ) (word : OriginalRouteWord d) (a : OriginalRouteLetter d) (first : Bool)
    (read : AA j → Bool × Bool)
    (hrplus : ∀ z, read ((D j).positive (B := B) L M K h z) =
      (cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).positive (B := B) L M K h z)
    (hrzero : ∀ z, read ((D j).zero (B := B) L M K h z) =
      (cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero (B := B) L M K h z) :
    let μ₀ := zeroObservedLaw b d p rank
    let W n := normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank p
      (rates (r n)) (ε (r n)) k (cappedLetterSlot B a first) (Z (r n))
    ∀ (w : Lp ℂ 2 (τ.prod μ₀)),
      (∀ g : Lp ℂ 2 (τ.prod μ₀), Tendsto (fun n => ∫ v, star (W n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ w g))) →
      ∀ (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ),
      Tendsto (fun n => ∫ x, ψ x * star (∫ z, cappedPhysicalLetterTerm (B := B) L M K h rank
        (ε (r n)) k i J word a first (Z (r n)) x z ∂rootedSignedLaw b d p (rates (r n))) ∂τ) atTop
        (𝓝 (∫ v, star (w v) * (ψ v.1 * star (cappedLetterCoefficient a first
          ((cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero (B := B) L M K h v.2)))
          ∂τ.prod μ₀)) := by
  intro μ₀ W w hw ψ hψ Mψ hψb
  let c (s : AA j) := star (cappedLetterCoefficient a first (read s))
  have hc (s : AA j) : ‖c s‖ ≤ 1 := by simpa [c] using norm_cappedLetterCoefficient_le a first (read s)
  have ht := refinedDeparture_tested_limit (B := B) D j forget L M K h hplus hzero rank hr hb p rates ε
    hε hrate r m hm hnull τ k (cappedLetterSlot B a first) Z hZ hZb w hw ψ hψ Mψ hψb c 1 zero_le_one hc
  simp only [c,hrzero,star_star] at ht
  refine ht.congr fun n => ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have hp := spatialDepartureAtomExpectation_pairing (B := B) (D j) L M K h rank p
      (rates (r n)) (ε (r n)) (hε (r n)) k (cappedLetterSlot B a first) (Z (r n)) (hZ (r n))
      (hZb (r n)) x (fun s => cappedLetterCoefficient a first (read s))
    dsimp only at hp ⊢
    rw [hp]
    simp [cappedPhysicalLetterTerm,hrplus]

end LorentzMirror.Homogenization
