import LorentzMirror.Affine.MarkedJointFailure

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}

local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

private theorem measurable_scan_history (ask : Adaptive.Query (Site d)) (n : ℕ) :
    Measurable (fun z : Site d ⊕ ℕ → Bool => Adaptive.history ask z n) := by
  have he (z : Site d ⊕ ℕ → Bool) :
      Adaptive.history ask z n = List.ofFn (fun i : Fin n => Adaptive.answer ask z i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [Adaptive.history_get ask z (by simpa using hi),List.getElem_ofFn]
  rw [show (fun z => Adaptive.history ask z n) =
    (List.ofFn : (Fin n → Bool) → List Bool) ∘ (fun z i => Adaptive.answer ask z i.val) from funext he]
  exact (measurable_of_countable (List.ofFn : (Fin n → Bool) → List Bool)).comp
    (Adaptive.measurable_answer_prefix ask n)

theorem measurableSet_idealFails (cutoff : ℕ) (s : SearchState d) :
    MeasurableSet (idealFails cutoff s) := by
  rw [show idealFails cutoff s = ⋃ n : ℕ, {F |
    (replay cutoff s (Adaptive.history (query cutoff s) F n)).failed = true} by ext F; simp [idealFails]]
  exact MeasurableSet.iUnion fun n => (measurable_scan_history (query cutoff s) n)
    ((Set.to_countable {b : List Bool | (replay cutoff s b).failed = true}).measurableSet)

theorem measurableSet_activeDisagrees (cutoff : ℕ) (s : SearchState d) :
    MeasurableSet (activeDisagrees cutoff s) := by
  let ask := query cutoff s
  let act (n : ℕ) (z : Site d ⊕ ℕ → Bool) := z (.inl (ask (Adaptive.history ask z n)))
  have ha (n : ℕ) : Measurable (act n) := by
    let eval (z : List Bool × (Site d ⊕ ℕ → Bool)) := z.2 (.inl (ask z.1))
    have he : Measurable eval := measurable_from_prod_countable_right (fun b => by
      change Measurable (fun z : Site d ⊕ ℕ → Bool => z (.inl (ask b)))
      exact measurable_pi_apply _)
    exact he.comp ((measurable_scan_history ask n).prodMk measurable_id)
  have hit (j : ℕ) : MeasurableSet {z : Site d ⊕ ℕ → Bool | Adaptive.answer ask z j = act j z} :=
    measurableSet_eq_fun ((measurable_pi_apply j).comp (Adaptive.measurable_answer_stream ask)) (ha j)
  have hdecomp : activeDisagrees cutoff s =
      ⋃ n : ℕ, ({z | (replay cutoff s (Adaptive.history ask z n)).pending ≠ []} ∩
        (⋂ j : Fin n, {z | Adaptive.answer ask z j.val = act j.val z})) ∩
        {z | Adaptive.answer ask z n = act n z}ᶜ := by
    ext z
    simp [activeDisagrees,ask,act,Fin.forall_iff]
    exact exists_congr fun _ => and_assoc.symm
  rw [hdecomp]
  exact MeasurableSet.iUnion fun n =>
    (((measurable_scan_history ask n)
      ((Set.to_countable {b : List Bool | (replay cutoff s b).pending ≠ []}).measurableSet)).inter
      (MeasurableSet.iInter fun j : Fin n => hit j.val)).inter (hit n).compl

theorem markedExperimentProject_measurable : Measurable (markedExperimentProject (sites := sites)) := by
  apply measurable_from_prod_countable_left
  intro a
  exact ((sites.measurable_restrict.comp
    ((measurable_markedPhysicalDraw a.val).comp measurable_fst)).prodMk measurable_snd).prodMk measurable_const

theorem markedReplayFailure_measurable
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (cutoff K : ℕ) :
    MeasurableSet (markedReplayFailure corners inside cells cutoff K) := by
  let D := originalMarkedGapHit corners inside cells (K+1)
  let E := originalMarkedExteriorFailure (sites := sites) cutoff K
  let X (a : sites) := {z : FaceExperiment sites |
    z.1.1 ∈ idealFails cutoff (initialMarked a.val K) ∪ activeDisagrees cutoff (initialMarked a.val K)}
  let Y (a : sites) := {z : FaceExperiment sites |
    ¬Intact (sampleVolume sites z.2) (inspectionBox a.val ((K+1)*cutoff+1))}
  have hx : MeasurableSet {z : MarkedExperiment sites | z.1 ∈ X z.2} := by
    rw [show {z : MarkedExperiment sites | z.1 ∈ X z.2} = ⋃ a : sites, X a ×ˢ {a} by ext z; simp]
    exact MeasurableSet.iUnion fun a => ((measurable_fst.comp measurable_fst)
      ((measurableSet_idealFails cutoff _).union (measurableSet_activeDisagrees cutoff _))).prod
      (measurableSet_singleton a)
  have hy : MeasurableSet {z : MarkedExperiment sites | z.1 ∈ Y z.2} := by
    rw [show {z : MarkedExperiment sites | z.1 ∈ Y z.2} = ⋃ a : sites, Y a ×ˢ {a} by ext z; simp]
    exact MeasurableSet.iUnion fun a => (measurable_snd
      (Set.toFinite {c : CutSample sites |
        ¬Intact (sampleVolume sites c) (inspectionBox a.val ((K+1)*cutoff+1))}).measurableSet).prod
      (measurableSet_singleton a)
  exact hx.union (hy.union ((markedExperimentProject_measurable (Set.toFinite D).measurableSet).union
    (markedExperimentProject_measurable (Set.toFinite E).measurableSet)))

end
end LorentzMirror.Affine.Raw
