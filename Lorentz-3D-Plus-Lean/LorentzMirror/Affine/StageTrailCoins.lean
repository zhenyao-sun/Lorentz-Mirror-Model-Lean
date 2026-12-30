import LorentzMirror.Affine.StageRegistration
import LorentzMirror.Affine.PhysicalLayerMatching
import LorentzMirror.Affine.JointAffineLaw

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {s : SearchState d} {V : CutVolume d} {core : Finset (Site d)}

/-- The directed traversal and its two exterior-facing incidences are
specified entirely on the stage graph with the shared stage matchings. -/
structure StageTrail (m : Fin s.idealSize → Matching d) (edge : StagePort s → StagePort s → Prop) where
  left : StagePort s
  right : StagePort s
  connects : Relation.ReflTransGen (stageSuccessor m edge) (stageTurn m left) right
  leftDangling : ∀ b, ¬ symmetricStageEdge edge left b
  rightDangling : ∀ b, ¬ symmetricStageEdge edge right b

variable (E : StagePort s ≃ registeredPorts V core) (edge : StagePort s → StagePort s → Prop)
    (ω : Environment d) (m : Fin s.idealSize → Matching d)
    (hturn : ∀ a, E (stageTurn m a) = registeredTurn V ω core (E a))
    (hcert : ∀ a b, edge a b → ErasedRoute V ω core (E a).val (E b).val)
    (hreport : selectedExteriorPorts V ω core (fun x y => ¬ stageRegistration E edge x y) = none)
    (hactive : ∀ a : registeredPorts V core, V.Active ω (.inl a.val))

noncomputable def stageJump (a : StagePort s) : V.Jump ω core :=
  coreJumpAt (ω := ω) core (E a).val (E a).property (hactive (E a))

include hturn hcert hreport in
theorem stageTrail_to_physical {a b : StagePort s}
    (h : Relation.ReflTransGen (stageSuccessor m edge) a b) :
    Relation.ReflTransGen (WindowSuccessor V ω core)
      (stageJump E ω hactive a) (stageJump E ω hactive b) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    exact ih.tail ((registeredSuccessor_iff_physical V ω core (stageRegistration E edge)
      (stageRegistration_route E edge ω hcert) hreport rfl rfl).mp
      ((stageSuccessor_registered_iff E edge ω m hturn _ _).mp hs))

include hturn in
theorem stageTrail_entry (a : StagePort s) :
    WindowSuccessor V ω core (V.reverseJump ω core (stageJump E ω hactive a))
      (stageJump E ω hactive (stageTurn m a)) := by
  refine ⟨(E a).val, by rw [V.reverseJump_reverseJump]; rfl, ?_⟩
  change V.scatter ω (.inl (E a).val) = .inl (E (stageTurn m a)).val
  rw [hturn]
  rfl

/-- Lift an ideal trail to its actual labelled physical terminal trail.
The only exterior input is the port-level success event. -/
noncomputable def StageTrail.physical (P : StageTrail m edge) : PhysicalTrail V ω core := by
  let j := stageJump E ω hactive
  have hd (a : StagePort s) (ha : ∀ b, ¬ symmetricStageEdge edge a b) (y : V.PortAt) :
      ¬stageRegistration E edge (E a).val y := by
    rintro ⟨x,b,hx,_,h⟩
    exact ha b ((E.injective (Subtype.ext hx)) ▸ h)
  exact physicalTrail_of_port_report V ω core (j P.left) (j P.right) (E P.left).val (E P.right).val rfl rfl
    ((stageTrail_to_physical E edge ω m hturn hcert hreport hactive P.connects).head
      (stageTrail_entry E ω m hturn hactive P.left))
    (fun x y => ¬ stageRegistration E edge x y) (hd _ P.leftDangling) (hd _ P.rightDangling) hreport

/-- All directed incidences on the ideal trail use the same physical
whole-path coin, with a single reference flip for the entire trail. -/
theorem StageTrail.orient_all (P : StageTrail m edge) (coins : V.PathCoins ω) :
    let Q := P.physical E edge ω m hturn hcert hreport hactive
    let flip := decide (¬V.IsRepresentative ω (V.pathEntry ω (V.reverseJump ω core Q.left).val))
    ∀ a : StagePort s, Relation.ReflTransGen (stageSuccessor m edge) (stageTurn m P.left) a →
      (V.orientationFromSigns ω core (V.signsOfCoins ω coins)).forward (stageJump E ω hactive a) =
        orientCoin flip (coins (Q.coinLabel V ω core)) := by
  intro Q flip a ha
  apply (Q.orient_directed_scans V ω core _ coins ?_).1
  exact (stageTrail_to_physical E edge ω m hturn hcert hreport hactive ha).head
    (stageTrail_entry E ω m hturn hactive P.left)

theorem StageTrail.physical_coins_injective {L : Type*} (P : L → StageTrail m edge)
    (hdisj : ∀ i j, i ≠ j → ∀ a,
      (a = (P i).left ∨ a = (P i).right) → ¬(a = (P j).left ∨ a = (P j).right)) :
    Function.Injective (fun i => ((P i).physical E edge ω m hturn hcert hreport hactive).coinLabel V ω core) := by
  have hj : Function.Injective (stageJump E ω hactive) := by
    intro x y h
    apply E.injective
    apply Subtype.ext
    exact Sum.inl.inj (congrArg (fun j : V.Jump ω core => j.val.val) h)
  apply trailCoinLabel_injective
  intro i j hij e hi hj'
  rcases hi with hi | hi
  · apply hdisj i j hij (P i).left (Or.inl rfl)
    rcases hj' with ht | ht
    · exact Or.inl (hj (hi.symm.trans ht))
    · exact Or.inr (hj (hi.symm.trans ht))
  · apply hdisj i j hij (P i).right (Or.inr rfl)
    rcases hj' with ht | ht
    · exact Or.inl (hj (hi.symm.trans ht))
    · exact Or.inr (hj (hi.symm.trans ht))

include hturn hcert hreport hactive in
/-- A matching-only stage trail exists through every port. The successful
port report is used to verify its physical realization, with no fresh
orientation choices along the traversal. -/
theorem stageTrail_exists_through (a : StagePort s) :
    ∃ P : StageTrail m edge,
      Relation.ReflTransGen (stageSuccessor m edge) (stageTurn m P.left) a ∧
      Relation.ReflTransGen (stageSuccessor m edge) a P.right := by
  let reg := stageRegistration E edge
  have hsym (x y) : reg x y → reg y x := by
    rintro ⟨a,b,ha,hb,h⟩
    exact ⟨b,a,hb,ha,h.symm⟩
  obtain ⟨l,r,hld,hrd,hl,hr⟩ := registeredTrail_both_dangling V ω core reg hsym
    (stageRegistration_route E edge ω hcert) hreport hactive (E a)
  let left := E.symm l
  let right := E.symm r
  have hleft : E left = l := E.apply_symm_apply _
  have hright : E right = r := E.apply_symm_apply _
  have hlo : ∀ b, ¬symmetricStageEdge edge left b := by
    intro b hb
    exact hld (E b).val (by simpa only [← hleft] using (stageRegistration_iff E edge left b).mpr hb)
  have hro : ∀ b, ¬symmetricStageEdge edge right b := by
    intro b hb
    exact hrd (E b).val (by simpa only [← hright] using (stageRegistration_iff E edge right b).mpr hb)
  have hL := (stageTrail_registered_iff E edge ω m hturn (stageTurn m left) a).mpr
    (by rwa [hturn, hleft])
  have hR := (stageTrail_registered_iff E edge ω m hturn a right).mpr (by rwa [hright])
  exact ⟨⟨left,right,hL.trans hR,hlo,hro⟩,hL,hR⟩

open MeasureTheory ProbabilityTheory

/-- Conditional on the realized field, the whole collection of distinct
verified stage trails carries the exact product of fair coins. The flip
from the canonical physical terminal is performed for the full trail. -/
theorem StageTrail.ambient_joint_coin_law {L : Type*} [Fintype L] (P : L → StageTrail m edge)
    (hdisj : ∀ i j, i ≠ j → ∀ a,
      (a = (P i).left ∨ a = (P i).right) → ¬(a = (P j).left ∨ a = (P j).right))
    (embed : V.Dart ↪ ℕ) :
    let Q (i : L) := (P i).physical E edge ω m hturn hcert hreport hactive
    let flip (i : L) := decide (¬V.IsRepresentative ω (V.pathEntry ω (V.reverseJump ω core (Q i).left).val))
    let index (i : L) := embed ((Q i).coinLabel V ω core).val.val.val
    (Measure.infinitePi (fun _ : ℕ => fairCoin)).map
      (fun (z : ℕ → Bool) (i : L) => orientCoin (flip i) (z (index i))) = localCoinLaw L := by
  intro Q flip index
  have hinj : Function.Injective index := by
    intro i j he
    apply StageTrail.physical_coins_injective E edge ω m hturn hcert hreport hactive P hdisj
    exact Subtype.ext (Subtype.ext (Subtype.ext (embed.injective he)))
  have hm : Measurable (fun (z : L → Bool) (i : L) => orientCoin (flip i) (z i)) :=
    measurable_of_countable _
  rw [show (fun (z : ℕ → Bool) (i : L) => orientCoin (flip i) (z (index i))) =
      (fun (z : L → Bool) (i : L) => orientCoin (flip i) (z i)) ∘ (fun z i => z (index i)) from rfl,
    ← Measure.map_map hm (measurable_pi_iff.2 fun i => measurable_pi_apply (index i)),
    iid_restrict_map fairCoin index hinj]
  exact flip_ideal_coins_law flip

end LorentzMirror.Affine.Raw
