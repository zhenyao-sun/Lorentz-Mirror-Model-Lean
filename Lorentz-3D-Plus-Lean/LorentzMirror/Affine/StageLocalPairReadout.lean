import LorentzMirror.Affine.FreshPairCoinTape

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {s : SearchState d}

theorem stagePair_eq_iff {m : Fin s.idealSize → Matching d} {a b : StagePort s} :
    stagePair m a = stagePair m b ↔ a = b ∨ a = stageTurn m b := by
  constructor
  · intro h
    rcases stagePair_eq_port_or_turn m a with ha | ha <;>
      rcases stagePair_eq_port_or_turn m b with hb | hb
    · exact Or.inl (ha.symm.trans (h.trans hb))
    · exact Or.inr (ha.symm.trans (h.trans hb))
    · have h' := congrArg (stageTurn m) (ha.symm.trans (h.trans hb))
      rw [stageTurn_stageTurn] at h'
      exact Or.inr h'
    · have h' := congrArg (stageTurn m) (ha.symm.trans (h.trans hb))
      rw [stageTurn_stageTurn,stageTurn_stageTurn] at h'
      exact Or.inl h'
  · rintro (rfl | rfl)
    · rfl
    · exact stagePair_turn m b

theorem freshPair_at_root {edge : StagePort s → StagePort s → Prop} (m : Fin s.idealSize → Matching d)
    (a : StagePort s) (hroot : ∀ b c, edge b c → c.1 ≠ a.1) :
    FreshStagePair edge m (stagePair m a) := by
  refine ⟨stagePair_stagePair m a, ?_⟩
  rintro ⟨b,c,hb,hc⟩
  apply hroot b c hb
  have hfst := congrArg Prod.fst hc
  exact hfst

theorem freshPair_at_child {edge : StagePort s → StagePort s → Prop} (m : Fin s.idealSize → Matching d)
    (hOrder : StageParentOrder edge) {parent incoming a : StagePort s}
    (hEdge : edge parent incoming) (hSite : a.1 = incoming.1)
    (ha : a ≠ incoming) (ha' : a ≠ stageTurn m incoming) :
    FreshStagePair edge m (stagePair m a) := by
  refine ⟨stagePair_stagePair m a, ?_⟩
  rintro ⟨b,c,hb,hc⟩
  have hh : c.1 = a.1 := by
    have hfst := congrArg Prod.fst hc
    exact hfst
  have hc' := (hOrder.incoming_unique hb hEdge (hh.trans hSite)).2
  rw [hc',stagePair_stagePair] at hc
  exact (stagePair_eq_iff.mp hc.symm).elim ha ha'

variable {V : CutVolume d} {core : Finset (Site d)}
    (E : StagePort s ≃ registeredPorts V core) (edge : StagePort s → StagePort s → Prop)
    (ω : Environment d) (m : Fin s.idealSize → Matching d)
    (hturn : ∀ a, E (stageTurn m a) = registeredTurn V ω core (E a))
    (hcert : ∀ a b, edge a b → ErasedRoute V ω core (E a).val (E b).val)
    (hreport : selectedExteriorPorts V ω core (fun x y => ¬ stageRegistration E edge x y) = none)
    (hactive : ∀ a : registeredPorts V core, V.Active ω (.inl a.val))
    (rank : StagePort s ↪ ℕ) (hOrder : StageParentOrder edge) (embed : V.Dart ↪ ℕ)

noncomputable def goodLocalCoinInput (ambient : (ℕ ⊕ StagePort s) → Bool)
    (unused : StagePort s → Bool) : StagePort s ⊕ StagePort s → Bool :=
  Sum.elim (fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed ambient) unused

local notation "Z" => goodLocalCoinInput E edge ω m hturn hcert hreport hactive rank embed
local notation "FC" => freshPairCoinTape edge m rank
local notation "Out" => stageOutFromTape edge m rank

theorem fixedStageOut_mate (ambient : (ℕ ⊕ StagePort s) → Bool) (a : StagePort s) :
    Out (fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed ambient) (stageTurn m a) =
      !Out (fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed ambient) a := by
  rw [stageOutFromTape_eq_physical,stageOutFromTape_eq_physical]
  exact stageTurn_forward_not E ω m hturn hactive _ a

include hturn hcert hreport hactive in
private theorem canonical_pair_coin_reads (ambient : (ℕ ⊕ StagePort s) → Bool)
    (unused : StagePort s → Bool) (a : StagePort s)
    (ha : FreshStagePair edge m (stagePair m a)) :
    rootOut (m a.1) (fun v => FC (Z ambient unused) (a.1,v)) a.2 =
      Out (fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed ambient) a := by
  let tape := fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed ambient
  have hread := freshPairCoinTape_first E edge ω m hturn hcert hreport hactive rank (Z ambient unused) ha
  change FC (Z ambient unused) (stagePair m a) = Out tape (stagePair m a) at hread
  unfold rootOut
  change orientCoin (decide (a.2 ≠ pairLeader (m a.1) a.2)) (FC (Z ambient unused) (stagePair m a)) = _
  rw [hread]
  rcases stagePair_eq_port_or_turn m a with he | he
  · have hv : pairLeader (m a.1) a.2 = a.2 := congrArg Prod.snd he
    simp [hv,he,orientCoin,tape]
  · have hv : pairLeader (m a.1) a.2 = m a.1 a.2 := congrArg Prod.snd he
    have hn : a.2 ≠ pairLeader (m a.1) a.2 := (hv.symm ▸ (m a.1).apply_ne a.2).symm
    rw [he,fixedStageOut_mate E edge ω m hturn hcert hreport hactive rank embed ambient a]
    simp [hn,orientCoin]

include hturn hcert hreport hactive in
/-- The ordinary ideal root orientation reads the shared direction from
the completed independent local pair tape. -/
theorem freshPairCoinTape_rootOut (ambient : (ℕ ⊕ StagePort s) → Bool)
    (unused : StagePort s → Bool) (a : StagePort s) (hroot : ∀ b c, edge b c → c.1 ≠ a.1) :
    rootOut (m a.1) (fun v => FC (Z ambient unused) (a.1,v)) a.2 =
      Out (fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed ambient) a :=
  canonical_pair_coin_reads E edge ω m hturn hcert hreport hactive rank embed ambient unused a
    (freshPair_at_root m a hroot)

include hturn hcert hreport hactive hOrder in
/-- An arriving port obeys the existing decorated rule. Its inherited
pair is forced; every other pair reads its own local tape coordinate. -/
theorem freshPairCoinTape_childOut (ambient : (ℕ ⊕ StagePort s) → Bool)
    (unused : StagePort s → Bool) {parent incoming a : StagePort s}
    (hEdge : edge parent incoming) (hSite : a.1 = incoming.1)
    (hin : Out (fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed ambient) incoming = false) :
    childOut (m a.1) (fun v => FC (Z ambient unused) (a.1,v)) incoming.2 a.2 =
      Out (fixedStageTrailTape E edge ω m hturn hcert hreport hactive rank embed ambient) a := by
  by_cases he : a.2 = incoming.2
  · have hh : a = incoming := Prod.ext hSite he
    rw [hh,hin]
    simp [childOut]
  · by_cases he' : a.2 = m a.1 incoming.2
    · have hh : a = stageTurn m incoming := Prod.ext hSite (by simpa [stageTurn,hSite] using he')
      rw [hh,fixedStageOut_mate,hin]
      simp [childOut,stageTurn,(m incoming.1).apply_ne incoming.2]
    · have h₁ : a ≠ incoming := fun h => he (congrArg Prod.snd h)
      have h₂ : a ≠ stageTurn m incoming := by
        intro h
        apply he'
        rw [h]
        rfl
      rw [childOut,ite_eq_right he,ite_eq_right he']
      exact canonical_pair_coin_reads E edge ω m hturn hcert hreport hactive rank embed ambient unused a
        (freshPair_at_child m hOrder hEdge hSite h₁ h₂)

end LorentzMirror.Affine.Raw
