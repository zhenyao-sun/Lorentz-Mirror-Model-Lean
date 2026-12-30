import LorentzMirror.Affine.JointWindowLaw
import LorentzMirror.Affine.ExteriorSignBridge

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Affine

noncomputable section

abbrev fairCoin : Measure Bool :=
  Ber(true,false,(⟨1 / 2, by constructor <;> norm_num⟩ : I))

/-- Independent ambient coins realize the true physical representative
coin law. The ambient index can be fixed before the environment is
revealed, even though the representatives depend on that environment. -/
theorem ambient_physical_coins_law {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d)
    (embed : V.Dart ↪ ℕ) :
    (Measure.infinitePi (fun _ : ℕ => fairCoin)).map
      (fun (z : ℕ → Bool) (p : V.PathRepresentative ω) => z (embed p.val.val.val)) =
      V.pathCoinLaw ω := by
  apply iid_restrict_map
  intro p q h
  exact Subtype.ext (Subtype.ext (Subtype.ext (embed.injective h)))

theorem flip_ideal_coins_law {L : Type*} [Fintype L] (flip : L → Bool) :
    (localCoinLaw L).map (fun z l => orientCoin (flip l) (z l)) = localCoinLaw L := by
  have hi : iIndepFun (fun l (z : L → Bool) => z l) (localCoinLaw L) :=
    iIndepFun_pi (X := fun _ b => b) (fun _ => measurable_id.aemeasurable)
  have hm (l : L) : Measurable (orientCoin (flip l)) := measurable_of_countable _
  have h := hi.comp (fun l => orientCoin (flip l)) hm
  have h' : iIndepFun (fun l (z : L → Bool) => orientCoin (flip l) (z l)) (localCoinLaw L) := h
  have he : (localCoinLaw L).map (fun z l => orientCoin (flip l) (z l)) =
      Measure.pi (fun l => (localCoinLaw L).map (fun z => orientCoin (flip l) (z l))) :=
    h'.map_fun_eq_pi_map (fun l => ((hm l).comp (measurable_pi_apply l)).aemeasurable)
  rw [he]
  unfold localCoinLaw
  apply congrArg Measure.pi
  funext l
  rw [show (fun (z : L → Bool) => orientCoin (flip l) (z l)) =
    orientCoin (flip l) ∘ (fun z => z l) from rfl,
    ← Measure.map_map (hm l) (measurable_pi_apply l),Measure.pi_map_eval]
  simp only [measure_univ,Finset.prod_const_one,one_smul,map_orientCoin]

variable {X Y S M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] [Fintype M]
  {T L : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] [Fintype L]
  {d : ℕ}

abbrev MatchingDraw (d : ℕ) (S M : Type*) := (S → Matching d) × (M → Matching d)
abbrev CoinDraw (T L : Type*) := (T → Bool) × (L → Bool)

/-- Flip reference directions after sharing the ambient coin. The flip
can inspect the entire pre-sign sample, including its physical and
ideal matchings. -/
def selectedTrailCoins (good : Set (X × MatchingDraw d S M))
    (pick : X × MatchingDraw d S M → L → T)
    (flip : X × MatchingDraw d S M → L → Bool)
    (q : (X × MatchingDraw d S M) × CoinDraw T L) : L → Bool :=
  fun l => orientCoin (flip q.1 l) (shareSeeds good pick q.1 q.2 l)

private theorem selectedTrailCoins_preserving
    (μ : Measure (X × MatchingDraw d S M)) [IsFiniteMeasure μ]
    (good : Set (X × MatchingDraw d S M)) (hg : MeasurableSet good)
    (pick : X × MatchingDraw d S M → L → T)
    (hp : ∀ l, Measurable (fun q => pick q l))
    (hinj : ∀ q ∈ good, Function.Injective (pick q))
    (flip : X × MatchingDraw d S M → L → Bool)
    (hf : ∀ l, Measurable (fun q => flip q l)) :
    MeasurePreserving (fun q => (q.1,selectedTrailCoins good pick flip q))
      (μ.prod ((Measure.infinitePi (fun _ : T => fairCoin)).prod (localCoinLaw L)))
      (μ.prod (localCoinLaw L)) := by
  have hshare := shareSeeds_preserves_joint_law fairCoin μ good hg pick hp hinj
  have hm : Measurable (fun q : (X × MatchingDraw d S M) × (L → Bool) =>
      fun l => orientCoin (flip q.1 l) (q.2 l)) := by
    apply measurable_pi_iff.2
    intro l
    have h₁ : Measurable (fun q : (X × MatchingDraw d S M) × (L → Bool) => flip q.1 l) :=
      (hf l).comp measurable_fst
    have h₂ : Measurable (fun q : (X × MatchingDraw d S M) × (L → Bool) => q.2 l) :=
      (measurable_pi_apply l).comp measurable_snd
    exact (measurable_of_countable (fun z : Bool × Bool => orientCoin z.1 z.2)).comp (h₁.prodMk h₂)
  have hflip := (MeasurePreserving.id μ).skew_product hm
    (ae_of_all _ fun q => flip_ideal_coins_law (flip q))
  exact hflip.comp hshare

/-- Joint ideal law on the raw tape, the vertex matchings and the trail
signs. The tape can be the adaptive i.i.d. answer stream. Matching
selection inspects only the raw sample. Trail-sign selection may
inspect the full matching stage, with the exterior-link event included
in the decision to fall back to fresh independent signs. -/
theorem joint_ideal_affine_law (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (raw : X → Y) (hr : MeasurePreserving raw μ ν)
    (goodMatch : Set X) (hgm : MeasurableSet goodMatch) (pickMatch : X → M → S)
    (hpm : ∀ m, Measurable (fun x => pickMatch x m))
    (him : ∀ x ∈ goodMatch, Function.Injective (pickMatch x))
    (goodSign : Set (X × MatchingDraw d S M)) (hgs : MeasurableSet goodSign)
    (pickSign : X × MatchingDraw d S M → L → T)
    (hps : ∀ l, Measurable (fun x => pickSign x l))
    (his : ∀ x ∈ goodSign, Function.Injective (pickSign x))
    (flip : X × MatchingDraw d S M → L → Bool)
    (hf : ∀ l, Measurable (fun x => flip x l)) :
    let drawM := (Measure.infinitePi (fun _ : S => uniformMatching d)).prod (idealMatchingLaw d M)
    let drawS := (Measure.infinitePi (fun _ : T => fairCoin)).prod (localCoinLaw L)
    ((μ.prod drawM).prod drawS).map (fun z =>
      ((raw z.1.1, shareSeeds goodMatch pickMatch z.1.1 z.1.2),
        selectedTrailCoins goodSign pickSign flip z)) =
      (ν.prod (idealMatchingLaw d M)).prod (localCoinLaw L) := by
  let drawM := (Measure.infinitePi (fun _ : S => uniformMatching d)).prod (idealMatchingLaw d M)
  letI : IsProbabilityMeasure drawM := by dsimp [drawM,idealMatchingLaw]; infer_instance
  have hm := shareSeeds_preserves_joint_law (uniformMatching d) μ goodMatch hgm pickMatch hpm him
  have hraw := (hr.prod (MeasurePreserving.id (idealMatchingLaw d M))).comp hm
  have hs := selectedTrailCoins_preserving (μ.prod drawM) goodSign hgs pickSign hps his flip hf
  exact ((hraw.prod (MeasurePreserving.id (localCoinLaw L))).comp hs).map_eq

end

end LorentzMirror.Affine
