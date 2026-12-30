import LorentzMirror.Affine.IndexedStageTrails

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {s : SearchState d} {V : CutVolume d} {core : Finset (Site d)}
    (E : StagePort s ≃ registeredPorts V core) (edge : StagePort s → StagePort s → Prop)
    (ω : Environment d) (m : Fin s.idealSize → Matching d)
    (hturn : ∀ a, E (stageTurn m a) = registeredTurn V ω core (E a))
    (hcert : ∀ a b, edge a b → ErasedRoute V ω core (E a).val (E b).val)
    (hreport : selectedExteriorPorts V ω core (fun x y => ¬ stageRegistration E edge x y) = none)
    (hactive : ∀ a : registeredPorts V core, V.Active ω (.inl a.val))
    (rank : StagePort s ↪ ℕ)

/-- All possible canonical labels use the same ambient finite stage-port
type, even though the subset naming a trail depends on the matching.
Unused labels read their own fictitious coins. -/
noncomputable def stageTapeIndex (embed : V.Dart ↪ ℕ) (a : StagePort s) :
    ℕ ⊕ StagePort s :=
  if H : ∃ P : StageTrail m edge, P.left = a ∧ rank P.left < rank P.right then
    let Q := (indexedStageTrail m edge rank ⟨a,H⟩).physical E edge ω m hturn hcert hreport hactive
    .inl (embed (Q.coinLabel V ω core).val.val.val)
  else .inr a

noncomputable def stageTapeFlip (a : StagePort s) : Bool :=
  if H : ∃ P : StageTrail m edge, P.left = a ∧ rank P.left < rank P.right then
    let Q := (indexedStageTrail m edge rank ⟨a,H⟩).physical E edge ω m hturn hcert hreport hactive
    decide (¬V.IsRepresentative ω (V.pathEntry ω (V.reverseJump ω core Q.left).val))
  else false

theorem stageTapeIndex_injective (embed : V.Dart ↪ ℕ) :
    Function.Injective (stageTapeIndex E edge ω m hturn hcert hreport hactive rank embed) := by
  have hcoin := StageTrail.physical_coins_injective E edge ω m hturn hcert hreport hactive
    (indexedStageTrail m edge rank) (indexedStageTrail_disjoint m edge E ω hturn hcert hreport hactive rank)
  intro a b he
  unfold stageTapeIndex at he
  split at he <;> split at he
  · rename_i ha hb
    have hlabels := hcoin (Subtype.ext (Subtype.ext (Subtype.ext (embed.injective (Sum.inl.inj he)))))
    exact congrArg Subtype.val hlabels
  · cases he
  · cases he
  · exact Sum.inr.inj he

noncomputable def fixedStageTrailTape (embed : V.Dart ↪ ℕ)
    (seed : (ℕ ⊕ StagePort s) → Bool) (a : StagePort s) : Bool :=
  orientCoin (stageTapeFlip E edge ω m hturn hcert hreport hactive rank a)
    (seed (stageTapeIndex E edge ω m hturn hcert hreport hactive rank embed a))

/-- This law is on a fixed whole ideal tape, rather than a product space
whose dimension varies with the realized matching. -/
theorem fixedStageTrailTape_law (embed : V.Dart ↪ ℕ) :
    (Measure.infinitePi (fun _ : ℕ ⊕ StagePort s => fairCoin)).map
      (fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed) = localCoinLaw (StagePort s) := by
  let index := stageTapeIndex E edge ω m hturn hcert hreport hactive rank embed
  let flip := stageTapeFlip E edge ω m hturn hcert hreport hactive rank
  let F (z : StagePort s → Bool) (a : StagePort s) := orientCoin (flip a) (z a)
  have hm : Measurable F := measurable_of_countable _
  change (Measure.infinitePi (fun _ : ℕ ⊕ StagePort s => fairCoin)).map
    (F ∘ fun z a => z (index a)) = _
  rw [← Measure.map_map hm (measurable_pi_iff.2 fun a => measurable_pi_apply (index a)),
    iid_restrict_map fairCoin index (stageTapeIndex_injective E edge ω m hturn hcert hreport hactive rank embed)]
  exact flip_ideal_coins_law flip

/-- Recover a signed trail label from the matching-only graph. Outside
the success event this definition still makes sense as an option. -/
noncomputable def stageCoinLocation (a : StagePort s) :
    Option (CanonicalTrailPort m edge rank × Bool) :=
  if H : ∃ i : CanonicalTrailPort m edge rank, ∃ rev : Bool,
      Relation.ReflTransGen (stageSuccessor m edge)
        (stageTurn m (indexedStageTrail m edge rank i).left) (if rev then stageTurn m a else a) then
    some (H.choose,H.choose_spec.choose)
  else none

include hturn hcert hreport hactive in
theorem stageCoinLocation_some (a : StagePort s) :
    ∃ i : CanonicalTrailPort m edge rank, ∃ rev : Bool,
      stageCoinLocation edge m rank a = some (i,rev) ∧
      Relation.ReflTransGen (stageSuccessor m edge)
        (stageTurn m (indexedStageTrail m edge rank i).left) (if rev then stageTurn m a else a) := by
  obtain ⟨i,u,hu,ht,_⟩ := indexedStageTrail_covers m edge E ω hturn hcert hreport hactive rank a
  have H : ∃ i : CanonicalTrailPort m edge rank, ∃ rev : Bool,
      Relation.ReflTransGen (stageSuccessor m edge)
        (stageTurn m (indexedStageTrail m edge rank i).left) (if rev then stageTurn m a else a) := by
    rcases hu with rfl | rfl
    · exact ⟨i,false,ht⟩
    · exact ⟨i,true,ht⟩
  exact ⟨H.choose,H.choose_spec.choose,by simp only [stageCoinLocation,dite_eq_left H],H.choose_spec.choose_spec⟩

noncomputable def stageOutFromTape (tape : StagePort s → Bool) (a : StagePort s) : Bool :=
  match stageCoinLocation edge m rank a with
  | none => false
  | some (i,rev) => orientCoin rev (tape i.val)

include hturn in
theorem stageTurn_forward_not (signs : V.PathSigns ω) (a : StagePort s) :
    (V.orientationFromSigns ω core signs).forward (stageJump E ω hactive (stageTurn m a)) =
      !(V.orientationFromSigns ω core signs).forward (stageJump E ω hactive a) := by
  change signs.forward (V.pathEntry ω (stageJump E ω hactive (stageTurn m a)).val) =
    !signs.forward (V.pathEntry ω (stageJump E ω hactive a).val)
  rw [← pathEntry_of_windowSuccessor V ω core (stageTrail_entry E ω m hturn hactive a),
    V.pathEntry_reverseJump, signs.opposite_forward]

/-- One tape draw produces all physical outgoing directions at once.
The lookup is purely on the ideal matching graph; the physical graph is
used only to prove correctness of the shared coins on success. -/
theorem stageOutFromTape_eq_physical (embed : V.Dart ↪ ℕ)
    (seed : (ℕ ⊕ StagePort s) → Bool) (a : StagePort s) :
    let coins : V.PathCoins ω := fun q => seed (.inl (embed q.val.val.val))
    stageOutFromTape edge m rank (fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed seed) a =
      (V.orientationFromSigns ω core (V.signsOfCoins ω coins)).forward (stageJump E ω hactive a) := by
  intro coins
  obtain ⟨i,rev,hi,hr⟩ := stageCoinLocation_some E edge ω m hturn hcert hreport hactive rank a
  let P := indexedStageTrail m edge rank i
  have hDir := P.orient_all E edge ω m hturn hcert hreport hactive coins _ hr
  unfold stageOutFromTape
  rw [hi]
  have he : fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed seed i.val =
      orientCoin
        (decide (¬V.IsRepresentative ω (V.pathEntry ω (V.reverseJump ω core
          (P.physical E edge ω m hturn hcert hreport hactive).left).val)))
        (coins (P.physical E edge ω m hturn hcert hreport hactive).coinLabel) := by
    dsimp only [fixedStageTrailTape, stageTapeFlip, stageTapeIndex]
    rw [dite_eq_left i.property, dite_eq_left i.property]
    rfl
  change orientCoin rev (fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed seed i.val) = _
  rw [he, ← hDir]
  cases rev
  · rfl
  · simp only [ite_true]
    rw [stageTurn_forward_not E ω m hturn hactive]
    simp [orientCoin]

end LorentzMirror.Affine.Raw
