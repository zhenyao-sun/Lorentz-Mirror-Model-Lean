import LorentzMirror.Affine.IdealWaitingTape
import LorentzMirror.Affine.JointAffineLaw
import LorentzMirror.Affine.RawCoupling

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- Parsing the ideal adaptive answer tape in successful runs gives
independent geometric failure counts for the numbered searches. -/
theorem ideal_stage_lengths_law (cutoff : ℕ) (start : SearchState d) (p : I) (hp : p ≠ 0) (n : ℕ) :
    MeasurePreserving (fun f => waitingPrefix n (Adaptive.answer (query cutoff start) f))
      (Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p)))
      (Measure.pi (fun _ : Fin n => geometricMeasure p)) :=
  (waitingPrefix_law p hp n).comp
    ⟨Adaptive.measurable_answer_stream _,Adaptive.adaptive_answer_tape_law _ p⟩

/-- A complete stage on the ideal tape is exactly a sequence of blanks
and then one hit at the declared geometric offset. -/
theorem history_append_wait (q : Adaptive.Query (Site d)) (F : Site d ⊕ ℕ → Bool)
    (base : ℕ) {k : ℕ}
    (h : (fun j => Adaptive.answer q F (base+j)) ∈ successAt k) :
    Adaptive.history q F (base+k+1) =
      Adaptive.history q F base ++ List.replicate k false ++ [true] := by
  have hblank (j : ℕ) (hj : j ≤ k) :
      Adaptive.history q F (base+j) = Adaptive.history q F base ++ List.replicate j false := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc]
      change Adaptive.history q F (base+j) ++ [Adaptive.answer q F (base+j)] = _
      have hj : Adaptive.answer q F (base+j) = false := h.2 j (by omega)
      rw [ih (by omega),hj]
      rw [List.append_assoc,← (List.replicate_one (a := false)),← List.replicate_add]
  rw [Adaptive.history]
  change Adaptive.history q F (base+k) ++ [Adaptive.answer q F (base+k)] = _
  have hh : Adaptive.answer q F (base+k) = true := h.1
  rw [hblank k le_rfl,hh]

/-- The geometric wait at a successful raw stage reconstructs its
physical accepted hit and preserves all pending sibling searches. -/
theorem replay_accepted_geometric_stage (cutoff : ℕ) (start : SearchState d)
    (F : Site d ⊕ ℕ → Bool) (base : ℕ) (task : RayTask d) (rest : List (RayTask d))
    {k : ℕ}
    (hwait : (fun j => Adaptive.answer (query cutoff start) F (base+j)) ∈ successAt k)
    (hp : (replay cutoff start (Adaptive.history (query cutoff start) F base)).pending = task :: rest)
    (hk : task.distance+k < cutoff)
    (hnew : conflicts (task.advanceBy k) (replay cutoff start
      (Adaptive.history (query cutoff start) F base)) = false) :
    let s := replay cutoff start (Adaptive.history (query cutoff start) F base)
    replay cutoff start (Adaptive.history (query cutoff start) F (base+k+1)) =
      ⟨rest ++ (task.advanceBy k).children,s.discoveries ++ [(task.advanceBy k).site],s.failed⟩ := by
  rw [history_append_wait _ F base hwait,replay_append,replay_append,replay_blanks cutoff _ task rest hp k hk]
  let s := replay cutoff start (Adaptive.history (query cutoff start) F base)
  have hc : conflicts (task.advanceBy k) {s with pending := task.advanceBy k :: rest} = false := hnew
  change recordFlag cutoff {s with pending := task.advanceBy k :: rest} true = _
  simp [recordFlag,hc]
  exact ⟨rfl,rfl⟩

/-- The matching and sign stages can be coupled above the geometric
scheduler without changing the joint ideal law. Both windows use the
same adaptive answer tape and its independent numbered stage waits. -/
theorem joint_geometric_matching_sign_law {M L T : Type*} [Fintype M] [Fintype L]
    [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
    (cutoff : ℕ) (start : SearchState d) (p : I) (hp : p ≠ 0) (n : ℕ)
    (goodMatch : Set (Site d ⊕ ℕ → Bool)) (hgm : MeasurableSet goodMatch)
    (pickMatch : (Site d ⊕ ℕ → Bool) → M → Site d) (hpm : ∀ m, Measurable (fun x => pickMatch x m))
    (him : ∀ x ∈ goodMatch, Function.Injective (pickMatch x))
    (goodSign : Set ((Site d ⊕ ℕ → Bool) × MatchingDraw d (Site d) M)) (hgs : MeasurableSet goodSign)
    (pickSign : (Site d ⊕ ℕ → Bool) × MatchingDraw d (Site d) M → L → T)
    (hps : ∀ l, Measurable (fun x => pickSign x l))
    (his : ∀ x ∈ goodSign, Function.Injective (pickSign x))
    (flip : (Site d ⊕ ℕ → Bool) × MatchingDraw d (Site d) M → L → Bool)
    (hf : ∀ l, Measurable (fun x => flip x l)) :
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))
    let drawM := (Measure.infinitePi (fun _ : Site d => uniformMatching d)).prod (idealMatchingLaw d M)
    let drawS := (Measure.infinitePi (fun _ : T => fairCoin)).prod (localCoinLaw L)
    ((μ.prod drawM).prod drawS).map (fun z =>
      ((waitingPrefix n (Adaptive.answer (query cutoff start) z.1.1),
          shareSeeds goodMatch pickMatch z.1.1 z.1.2),
        selectedTrailCoins goodSign pickSign flip z)) =
      ((Measure.pi (fun _ : Fin n => geometricMeasure p)).prod (idealMatchingLaw d M)).prod
        (localCoinLaw L) :=
  joint_ideal_affine_law _ _ _ (ideal_stage_lengths_law cutoff start p hp n)
    goodMatch hgm pickMatch hpm him goodSign hgs pickSign hps his flip hf

end LorentzMirror.Affine.Raw
