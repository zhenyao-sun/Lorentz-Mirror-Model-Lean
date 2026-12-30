import LorentzMirror.Moments.PathSignMoments

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace LorentzMirror.Affine

noncomputable section

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d)
variable {L : Type*} [Fintype L]

/-- The ideal fair signs on the local trails. -/
def localCoinLaw (L : Type*) [Fintype L] : Measure (L → Bool) :=
  Measure.pi fun _ => Ber(true, false, (⟨1 / 2, by constructor <;> norm_num⟩ : I))

instance : IsProbabilityMeasure (localCoinLaw L) := by unfold localCoinLaw; infer_instance

/-- A reference orientation change either preserves or reverses a coin. -/
def orientCoin (flip b : Bool) : Bool := if flip then !b else b

theorem map_orientCoin (flip : Bool) :
    Ber(true, false, (⟨1 / 2, by constructor <;> norm_num⟩ : I)).map (orientCoin flip) = Ber(true, false, (⟨1 / 2, by constructor <;> norm_num⟩ : I)) := by
  rw [map_bernoulliMeasure]
  cases flip
  · rfl
  · have hs : unitInterval.symm (⟨1 / 2, by constructor <;> norm_num⟩ : I) =
        (⟨1 / 2, by constructor <;> norm_num⟩ : I) := by
      apply Subtype.ext
      norm_num [unitInterval.symm]
    simp only [orientCoin, ite_eq_left rfl, Bool.not_true, Bool.not_false,
      bernoulliMeasure_def, hs]
    exact add_comm _ _

/-- On each fixed unsigned sample with distinct full paths for the local
trails, the restriction of full-path coins, with reference signs corrected,
has exactly the ideal independent law. This includes two exploration
windows at once by taking the local labels to be their disjoint union. -/
theorem map_distinct_trail_coins (path : L → V.PathRepresentative ω)
    (hinj : Function.Injective path) (flip : L → Bool) :
    (V.pathCoinLaw ω).map (fun c l => orientCoin (flip l) (c (path l))) = localCoinLaw L := by
  classical
  have hi : iIndepFun (fun l (c : V.PathCoins ω) => c (path l)) (V.pathCoinLaw ω) :=
    (V.independent_pathCoins ω).precomp hinj
  have hs (l : L) : Measurable (orientCoin (flip l)) := measurable_of_countable _
  have hf (l : L) : Measurable (fun c : V.PathCoins ω => orientCoin (flip l) (c (path l))) :=
    (hs l).comp (measurable_pi_apply _)
  have hj := hi.comp (fun l => orientCoin (flip l)) hs
  rw [hj.map_fun_eq_pi_map (fun l => (hf l).aemeasurable)]
  unfold localCoinLaw
  apply congrArg Measure.pi
  funext l
  rw [show (fun c : V.PathCoins ω => orientCoin (flip l) (c (path l))) =
    orientCoin (flip l) ∘ (fun c => c (path l)) from rfl,
    ← Measure.map_map (hs l) (measurable_pi_apply _), Moments.CutVolume.pathCoinLaw,
    Measure.pi_map_eval]
  simp only [measure_univ, Finset.prod_const_one, one_smul, map_orientCoin]

/-- A coupling on every unsigned sample. If two local trails map to the same
full path, the second marginal is supplied by fresh independent local coins.
The selection uses no physical coin. -/
def coupleTrailCoins (path : L → V.PathRepresentative ω) (flip : L → Bool)
    : V.PathCoins ω × (L → Bool) → V.PathCoins ω × (L → Bool) := by
  classical
  exact if Function.Injective path
    then fun sample => (sample.1, fun l => orientCoin (flip l) (sample.1 (path l)))
    else id

theorem coupleTrailCoins_marginals (path : L → V.PathRepresentative ω) (flip : L → Bool) :
    let coupling := ((V.pathCoinLaw ω).prod (localCoinLaw L)).map (coupleTrailCoins V ω path flip)
    coupling.map Prod.fst = V.pathCoinLaw ω ∧ coupling.map Prod.snd = localCoinLaw L := by
  classical
  have hg : Measurable (fun (c : V.PathCoins ω) l => orientCoin (flip l) (c (path l))) :=
    measurable_pi_iff.2 fun l => (measurable_of_countable (orientCoin (flip l))).comp (measurable_pi_apply (path l))
  dsimp only
  by_cases h : Function.Injective path
  · let F (sample : V.PathCoins ω × (L → Bool)) : V.PathCoins ω × (L → Bool) :=
      (sample.1, fun l => orientCoin (flip l) (sample.1 (path l)))
    have hc : coupleTrailCoins V ω path flip = F := by
      unfold coupleTrailCoins
      split
      · rfl
      · contradiction
    have hF : Measurable F := measurable_fst.prodMk (hg.comp measurable_fst)
    rw [hc]
    constructor
    · rw [Measure.map_map measurable_fst hF]
      change ((V.pathCoinLaw ω).prod (localCoinLaw L)).map Prod.fst = _
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    · rw [Measure.map_map measurable_snd hF]
      change ((V.pathCoinLaw ω).prod (localCoinLaw L)).map
        ((fun (c : V.PathCoins ω) l => orientCoin (flip l) (c (path l))) ∘ Prod.fst) = _
      rw [← Measure.map_map hg measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      exact map_distinct_trail_coins V ω path h flip
  · have hc : coupleTrailCoins V ω path flip = id := by
      unfold coupleTrailCoins
      split
      · contradiction
      · rfl
    simp [hc, measure_univ]

end

end LorentzMirror.Affine
