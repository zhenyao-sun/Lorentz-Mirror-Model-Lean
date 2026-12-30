import LorentzMirror.Homogenization.SpatialVerifiedCycle
import Mathlib.Algebra.BigOperators.Intervals

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- An undirected finite itinerary with actual named outgoing slots and
their heads. Direction only records how the itinerary uses each arrow. -/
structure PhysicalItinerary (x y : Site d) where
  length : ℕ
  slot : ℕ → State d
  head : ℕ → State d
  vertex : ℕ → Site d
  backward : ℕ → Bool
  left : vertex 0 = x
  right : vertex length = y
  consecutive : ∀ i < length,
    if backward i then vertex i = (head i).1 ∧ vertex (i+1) = (slot i).1
    else vertex i = (slot i).1 ∧ vertex (i+1) = (head i).1

namespace PhysicalItinerary

variable {x y z : Site d}

def present (L M K h : ℝ) (v : RootedZeroSignedSample b d) (P : PhysicalItinerary x y) : Prop :=
  ∀ i < P.length, zeroOutgoing (B := B) L M K h (P.slot i) v ∧
    observedZeroEndpoint (B := B) L M K h (P.slot i) v = some (.inl (P.head i))

def weight (P : PhysicalItinerary x y) (w : State d → ℂ) (i : ℕ) : ℂ :=
  if P.backward i then -w (P.slot i) else w (P.slot i)

def lineIntegral (P : PhysicalItinerary x y) (w : State d → ℂ) : ℂ :=
  ∑ i ∈ Finset.range P.length, P.weight w i

def nil (x : Site d) (ref : Port d) : PhysicalItinerary x x where
  length := 0
  slot := fun _ => (x,ref)
  head := fun _ => (x,ref)
  vertex := fun _ => x
  backward := fun _ => false
  left := rfl
  right := rfl
  consecutive := fun _ hi => (Nat.not_lt_zero _ hi).elim

def one (s t : State d) : PhysicalItinerary s.1 t.1 where
  length := 1
  slot := fun _ => s
  head := fun _ => t
  vertex := fun i => if i = 0 then s.1 else t.1
  backward := fun _ => false
  left := rfl
  right := rfl
  consecutive := by
    intro i hi
    have hi' : i = 0 := by omega
    subst i
    simp

noncomputable def reverse (P : PhysicalItinerary x y) : PhysicalItinerary y x where
  length := P.length
  slot := fun i => P.slot (P.length - 1 - i)
  head := fun i => P.head (P.length - 1 - i)
  vertex := fun i => P.vertex (P.length-i)
  backward := fun i => !P.backward (P.length - 1 - i)
  left := by simpa using P.right
  right := by simpa using P.left
  consecutive := by
    intro i hi
    let l := P.length - 1 - i
    have hl : l < P.length := by dsimp [l]; omega
    have ha : P.length - i = l+1 := by dsimp [l]; omega
    have hb : P.length - (i+1) = l := by dsimp [l]; omega
    change (if !P.backward l then _ else _)
    rw [ha,hb]
    have hp := P.consecutive l hl
    cases he : P.backward l <;> simpa [he,and_comm] using hp

noncomputable def append (P : PhysicalItinerary x y) (Q : PhysicalItinerary y z) : PhysicalItinerary x z where
  length := P.length + Q.length
  slot := fun i => if i < P.length then P.slot i else Q.slot (i-P.length)
  head := fun i => if i < P.length then P.head i else Q.head (i-P.length)
  vertex := fun i => if i < P.length then P.vertex i else Q.vertex (i-P.length)
  backward := fun i => if i < P.length then P.backward i else Q.backward (i-P.length)
  left := by
    split
    · exact P.left
    · rename_i hp
      have he : P.length = 0 := by omega
      rw [Nat.zero_sub,Q.left,← P.right,he,P.left]
  right := by
    rw [if_neg (by omega),Nat.add_sub_cancel_left,Q.right]
  consecutive := by
    intro i hi
    by_cases hp : i < P.length
    · simp only [if_pos hp]
      have he : (if i+1 < P.length then P.vertex (i+1) else Q.vertex (i+1-P.length)) = P.vertex (i+1) := by
        split
        · rfl
        · rename_i hn
          have hl : i+1 = P.length := by omega
          rw [hl,Nat.sub_self,Q.left,P.right]
      rw [he]
      exact P.consecutive i hp
    · have hp' : ¬i+1 < P.length := by omega
      simp only [if_neg hp,if_neg hp']
      rw [show i+1-P.length = i-P.length+1 by omega]
      exact Q.consecutive (i-P.length) (by omega)

theorem present_reverse (L M K h : ℝ) (v : RootedZeroSignedSample b d)
    (P : PhysicalItinerary x y) (hp : P.present (B := B) L M K h v) :
    P.reverse.present (B := B) L M K h v := by
  intro i hi
  have hh : i < P.length := hi
  exact hp (P.length-1-i) (by omega)

theorem present_append (L M K h : ℝ) (v : RootedZeroSignedSample b d)
    (P : PhysicalItinerary x y) (Q : PhysicalItinerary y z)
    (hp : P.present (B := B) L M K h v) (hq : Q.present (B := B) L M K h v) :
    (P.append Q).present (B := B) L M K h v := by
  intro i hi
  have hi' : i < P.length + Q.length := hi
  dsimp only [append]
  by_cases ha : i < P.length
  · simpa only [if_pos ha] using hp i ha
  · simpa only [if_neg ha] using hq (i-P.length) (by omega)

theorem lineIntegral_reverse (P : PhysicalItinerary x y) (w : State d → ℂ) :
    P.reverse.lineIntegral w = -P.lineIntegral w := by
  unfold lineIntegral
  change (∑ i ∈ Finset.range P.length, P.reverse.weight w i) = _
  have hh (i : ℕ) : P.reverse.weight w i = -P.weight w (P.length-1-i) := by
    unfold weight reverse
    cases he : P.backward (P.length-1-i) <;> simp [he]
  simp_rw [hh,Finset.sum_neg_distrib]
  rw [Finset.sum_range_reflect]

theorem lineIntegral_append (P : PhysicalItinerary x y) (Q : PhysicalItinerary y z) (w : State d → ℂ) :
    (P.append Q).lineIntegral w = P.lineIntegral w + Q.lineIntegral w := by
  unfold lineIntegral
  change (∑ i ∈ Finset.range (P.length+Q.length), (P.append Q).weight w i) = _
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hh := Finset.mem_range.mp hi
    simp only [weight,append,if_pos hh]
  · apply Finset.sum_congr rfl
    intro i _
    have hh : ¬P.length+i < P.length := by omega
    simp only [weight,append,if_neg hh,Nat.add_sub_cancel_left]

/-- Turning a closed itinerary into the already audited named-cycle
test preserves both its actual geometry and its line integral. -/
theorem lineIntegral_eq_zero_of_cycles (L M K h : ℝ)
    (P : PhysicalItinerary x x) (w : State d → ℂ) (v : RootedZeroSignedSample b d)
    (hp : P.present (B := B) L M K h v)
    (hc : ∀ C : PhysicalCycle d, C.presentReadout (B := B) L M K h v.1
      (fun a => zeroObservedOutgoing (B := B) L M K h a v) →
      (∑ i ∈ Finset.range C.length, C.sign i * w (C.slot i)) = 0) :
    P.lineIntegral w = 0 := by
  let C : PhysicalCycle d := ⟨P.length,P.slot,P.head,P.vertex,P.backward,P.right.trans P.left.symm,P.consecutive⟩
  have hC : C.presentReadout (B := B) L M K h v.1 (fun a => zeroObservedOutgoing (B := B) L M K h a v) := by
    intro i hi
    obtain ⟨ha,hh⟩ := hp i hi
    refine ⟨decide_eq_true ha,(Finset.mem_filter.mp ha.1).2.2,?_⟩
    exact hh
  have he : P.lineIntegral w = ∑ i ∈ Finset.range C.length, C.sign i * w (C.slot i) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold weight PhysicalCycle.sign C
    split <;> simp
  rw [he,hc C hC]

end PhysicalItinerary

/-- Vanishing on every actual closed itinerary produces a physical
potential on each connected component of the same uncut graph. -/
theorem actualPotential_exists_of_physicalCycles (L M K h : ℝ)
    (v : RootedZeroSignedSample b d) (w : State d → ℂ) (ref : Port d)
    (hc : ∀ C : PhysicalCycle d, C.presentReadout (B := B) L M K h v.1
      (fun a => zeroObservedOutgoing (B := B) L M K h a v) →
      (∑ i ∈ Finset.range C.length, C.sign i * w (C.slot i)) = 0) :
    ∃ F : Site d → ℂ, ∀ s t, zeroOutgoing (B := B) L M K h s v →
      observedZeroEndpoint (B := B) L M K h s v = some (.inl t) →
      w s = F t.1 - F s.1 := by
  let R (x y : Site d) := ∃ P : PhysicalItinerary x y, P.present (B := B) L M K h v
  have hrefl (x : Site d) : R x x := ⟨PhysicalItinerary.nil x ref,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have hsymm {x y : Site d} : R x y → R y x := fun ⟨P,hp⟩ => ⟨P.reverse,P.present_reverse L M K h v hp⟩
  have htrans {x y z : Site d} : R x y → R y z → R x z := fun ⟨P,hp⟩ ⟨Q,hq⟩ =>
    ⟨P.append Q,P.present_append L M K h v Q hp hq⟩
  let cls (x : Site d) : Set (Site d) := {u | R u x}
  let base (s : Set (Site d)) : Site d := if h : s.Nonempty then h.choose else 0
  have hb (x : Site d) : R (base (cls x)) x := by
    have hn : (cls x).Nonempty := ⟨x,hrefl x⟩
    rw [show base (cls x) = hn.choose from dif_pos hn]
    exact hn.choose_spec
  let P (x : Site d) : PhysicalItinerary (base (cls x)) x := (hb x).choose
  have hP (x : Site d) : (P x).present (B := B) L M K h v := (hb x).choose_spec
  let F (x : Site d) := (P x).lineIntegral w
  refine ⟨F,fun s t hs ht => ?_⟩
  let Q := PhysicalItinerary.one s t
  have hQ : Q.present (B := B) L M K h v := by
    intro i hi
    have hi' : i = 0 := by change i < 1 at hi; omega
    subst i
    exact ⟨hs,ht⟩
  have hst : R s.1 t.1 := ⟨Q,hQ⟩
  have hcls : cls s.1 = cls t.1 := by
    ext x
    exact ⟨fun h => htrans h hst,fun h => htrans h (hsymm hst)⟩
  have hbase : base (cls s.1) = base (cls t.1) := congrArg base hcls
  let T : PhysicalItinerary (base (cls s.1)) t.1 := hbase.symm ▸ P t.1
  have hcast {u u' y : Site d} (he : u = u') (G : PhysicalItinerary u' y) :
      (he.symm ▸ G : PhysicalItinerary u y).present (B := B) L M K h v = G.present (B := B) L M K h v ∧
      (he.symm ▸ G : PhysicalItinerary u y).lineIntegral w = G.lineIntegral w := by subst u; exact ⟨rfl,rfl⟩
  have hT : T.present (B := B) L M K h v := (hcast hbase (P t.1)).1.mpr (hP _)
  have hTw : T.lineIntegral w = F t.1 := (hcast hbase (P t.1)).2
  have hzero := ((P s.1).append Q |>.append T.reverse).lineIntegral_eq_zero_of_cycles (B := B)
    L M K h w v (((P s.1).present_append L M K h v Q (hP _) hQ) |> fun hR =>
      ((P s.1).append Q).present_append L M K h v T.reverse hR (T.present_reverse L M K h v hT)) hc
  rw [PhysicalItinerary.lineIntegral_append,PhysicalItinerary.lineIntegral_append,
    PhysicalItinerary.lineIntegral_reverse,hTw] at hzero
  have hQw : Q.lineIntegral w = w s := by simp [Q,PhysicalItinerary.lineIntegral,PhysicalItinerary.weight,PhysicalItinerary.one]
  rw [hQw] at hzero
  change F s.1 + w s + -F t.1 = 0 at hzero
  linear_combination hzero

end LorentzMirror.Homogenization
