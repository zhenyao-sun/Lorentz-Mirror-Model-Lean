import LorentzMirror.Affine.StagePairBirth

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
    (rank : StagePort s ↪ ℕ) (hOrder : StageParentOrder edge)

include hturn hcert hreport hactive in
/-- At a fresh local representative, the canonical trail's first pair
is that very representative. Thus no two fresh local coordinates read
the same full trail coin. -/
theorem freshPair_location_first {a : StagePort s} {i : CanonicalTrailPort m edge rank} {rev : Bool}
    (ha : FreshStagePair edge m a) (hi : stageCoinLocation edge m rank a = some (i,rev)) :
    stagePairBirth edge m hOrder i.val = a := by
  obtain ⟨j,b,hjb,hp⟩ := stageCoinLocation_some E edge ω m hturn hcert hreport hactive rank a
  have he := Option.some.inj (hi.symm.trans hjb)
  have he' : i = j := congrArg Prod.fst he
  have he'' : rev = b := congrArg Prod.snd he
  subst j
  subst b
  have htrace := stagePairBirth_traversal edge m hOrder hp
  rw [stagePairBirth_turn, indexedStageTrail_left] at htrace
  rw [← stagePairBirth_fixed edge m hOrder a ha]
  cases rev
  · exact htrace
  · exact htrace.trans (stagePairBirth_turn edge m hOrder a)

/-- Local representatives with inherited coins, and coordinates that are
not pair representatives, have their own unused fallback draws. -/
noncomputable def freshPairCoinIndex (a : StagePort s) : StagePort s ⊕ StagePort s :=
  if FreshStagePair edge m a then
    match stageCoinLocation edge m rank a with
    | some (i,_) => .inl i.val
    | none => .inr a
  else .inr a

noncomputable def freshPairCoinFlip (a : StagePort s) : Bool :=
  if FreshStagePair edge m a then
    match stageCoinLocation edge m rank a with
    | some (_,rev) => rev
    | none => false
  else false

include hturn hcert hreport hactive hOrder in
theorem freshPairCoinIndex_injective : Function.Injective (freshPairCoinIndex edge m rank) := by
  intro a b he
  by_cases ha : FreshStagePair edge m a
  · obtain ⟨i,u,hi,_⟩ := stageCoinLocation_some E edge ω m hturn hcert hreport hactive rank a
    by_cases hb : FreshStagePair edge m b
    · obtain ⟨j,v,hj,_⟩ := stageCoinLocation_some E edge ω m hturn hcert hreport hactive rank b
      simp only [freshPairCoinIndex,ha,hb,ite_true,hi,hj,Sum.inl.injEq] at he
      exact (freshPair_location_first E edge ω m hturn hcert hreport hactive rank hOrder ha hi).symm.trans
        ((congrArg (stagePairBirth edge m hOrder) he).trans
          (freshPair_location_first E edge ω m hturn hcert hreport hactive rank hOrder hb hj))
    · simp [freshPairCoinIndex,ha,hb,hi] at he
  · by_cases hb : FreshStagePair edge m b
    · obtain ⟨j,v,hj,_⟩ := stageCoinLocation_some E edge ω m hturn hcert hreport hactive rank b
      simp [freshPairCoinIndex,ha,hb,hj] at he
    · simpa [freshPairCoinIndex,ha,hb] using he

noncomputable def freshPairCoinTape (z : (StagePort s ⊕ StagePort s) → Bool) (a : StagePort s) : Bool :=
  orientCoin (freshPairCoinFlip edge m rank a) (z (freshPairCoinIndex edge m rank a))

include hturn hcert hreport hactive hOrder in
/-- The full local-port coin array has the usual independent fair law
at fixed matching. Inherited, unused and fresh coordinates all fit the
same product space. -/
theorem freshPairCoinTape_law :
    (Measure.infinitePi (fun _ : StagePort s ⊕ StagePort s => fairCoin)).map
      (freshPairCoinTape edge m rank) = localCoinLaw (StagePort s) := by
  let F (t : StagePort s → Bool) (a : StagePort s) := orientCoin (freshPairCoinFlip edge m rank a) (t a)
  have hm : Measurable F := measurable_of_countable _
  change (Measure.infinitePi (fun _ : StagePort s ⊕ StagePort s => fairCoin)).map
    (F ∘ fun z a => z (freshPairCoinIndex edge m rank a)) = _
  rw [← Measure.map_map hm (measurable_pi_iff.2 fun a => measurable_pi_apply (freshPairCoinIndex edge m rank a)),
    iid_restrict_map fairCoin _ (freshPairCoinIndex_injective E edge ω m hturn hcert hreport hactive rank hOrder)]
  exact flip_ideal_coins_law (freshPairCoinFlip edge m rank)

include hturn hcert hreport hactive in
theorem freshPairCoinTape_first (z : (StagePort s ⊕ StagePort s) → Bool) {a : StagePort s}
    (ha : FreshStagePair edge m a) :
    freshPairCoinTape edge m rank z a = stageOutFromTape edge m rank (z ∘ Sum.inl) a := by
  obtain ⟨i,b,hi,_⟩ := stageCoinLocation_some E edge ω m hturn hcert hreport hactive rank a
  simp only [freshPairCoinTape,freshPairCoinFlip,freshPairCoinIndex,ha,ite_true,hi,stageOutFromTape,
    Function.comp_apply]

end LorentzMirror.Affine.Raw
