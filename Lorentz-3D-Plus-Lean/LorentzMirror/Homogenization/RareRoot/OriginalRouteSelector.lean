import LorentzMirror.Homogenization.RareRoot.AnchorAxialRoutes
import LorentzMirror.Homogenization.RareRoot.AnchorRouteTail

open LorentzMirror.Retention LorentzMirror.Moments
open MeasureTheory Set
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero B]

/-- A route letter stores the original positive port as an offset
from the home cell, the length of the blank interval, and the
traversal direction. -/
abbrev OriginalRouteLetter (d : ℕ) := Site d × Fin d × ℕ × Bool

abbrev OriginalRouteWord (d : ℕ) := List (OriginalRouteLetter d)

namespace OriginalRouteLetter

def site (home : Site d) (a : OriginalRouteLetter d) (n : ℕ) : Site d :=
  (home + a.1) + (n : ℤ) • Port.displacement (a.2.1,true)

def entry (home : Site d) (a : OriginalRouteLetter d) : Site d :=
  a.site home (if a.2.2.2 then 0 else a.2.2.1)

def exit (home : Site d) (a : OriginalRouteLetter d) : Site d :=
  a.site home (if a.2.2.2 then a.2.2.1 else 0)

def firstPort (home : Site d) (a : OriginalRouteLetter d) : State d :=
  (a.site home 0,a.2.1,true)

def lastPort (home : Site d) (a : OriginalRouteLetter d) : State d :=
  (a.site home a.2.2.1,a.2.1,false)

end OriginalRouteLetter

/-- A route letter stays in the indicated coarse cell window and
connects original infinite core marks along one blank axial line. -/
def originalRouteLetterValid (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (q : Site d) (R : ℕ) (a : OriginalRouteLetter d) : Prop :=
  let home := gridCellCorner B q
  let core := zeroCutMarkedGridCore (B := B) L M K h (fun y => (z.2 y).1)
    (fun y => (z.2 y).2) (anchorGeometryDigits z)
  0 < a.2.2.1 ∧
    a.entry home ∈ core ∧ a.exit home ∈ core ∧
    (∀ n ≤ a.2.2.1, cellWithin R (gridCellIndex B (a.site home n)) q) ∧
    (∀ n : ℕ, 0 < n → n < a.2.2.1 → (z.2 (a.site home n)).1 = false) ∧
    Nonreturning (fun y => (z.2 y).2) (a.firstPort home) ∧
      Nonreturning (fun y => (z.2 y).2) (a.lastPort home)

def originalRouteJoins (home : Site d) : Site d → OriginalRouteWord d → Site d → Prop
  | x, [], y => x = y
  | x, a :: p, y => a.entry home = x ∧ originalRouteJoins home (a.exit home) p y

/-- A route comparison word is simple in physical site names and
contains only admissible original comparison intervals. -/
def originalRouteEligible (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (q : Site d) (R : ℕ) (x y : Site d) (word : OriginalRouteWord d) : Prop :=
  let home := gridCellCorner B q
  originalRouteJoins home x word y ∧
    ((word.map (OriginalRouteLetter.entry home)) ++ [y]).Nodup ∧
    ∀ a ∈ word, originalRouteLetterValid (B := B) L M K h z q R a

theorem measurableSet_originalRouteLetterValid (L M K h : ℝ) (q : Site d) (R : ℕ)
    (a : OriginalRouteLetter d) :
    MeasurableSet {z : AnchorGeometrySample b d | originalRouteLetterValid (B := B) L M K h z q R a} := by
  let Ω := AnchorGeometrySample b d
  let home := gridCellCorner B q
  let core (z : Ω) := zeroCutMarkedGridCore (B := B) L M K h (fun y => (z.2 y).1)
    (fun y => (z.2 y).2) (anchorGeometryDigits z)
  have hmark (x : Site d) : Measurable (fun z : Ω => (z.2 x).1) :=
    measurable_fst.comp ((measurable_pi_apply x).comp measurable_snd)
  have hblank : MeasurableSet {z : Ω | ∀ n : ℕ, 0 < n → n < a.2.2.1 → (z.2 (a.site home n)).1 = false} := by
    rw [show {z : Ω | ∀ n : ℕ, 0 < n → n < a.2.2.1 → (z.2 (a.site home n)).1 = false} =
      ⋂ n : ℕ, ⋂ (_ : 0 < n), ⋂ (_ : n < a.2.2.1), {z | (z.2 (a.site home n)).1 = false} by
        ext z; simp]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => hmark _ (measurableSet_singleton false)
  let ω (z : Ω) : Environment d := fun y => (z.2 y).2
  have hω : Measurable ω := measurable_pi_iff.mpr fun y =>
    measurable_snd.comp ((measurable_pi_apply y).comp measurable_snd)
  let Present (u : Site d) : Set Ω := {z | u ∈ core z}
  let PortOpen (s : State d) : Set Ω := {z | Nonreturning (ω z) s}
  let G : Set Ω := {z | 0 < a.2.2.1}
  let R' : Set Ω := {z | ∀ n ≤ a.2.2.1, cellWithin R (gridCellIndex B (a.site home n)) q}
  let Blank : Set Ω := {z | ∀ n : ℕ, 0 < n → n < a.2.2.1 → (z.2 (a.site home n)).1 = false}
  have he : {z : Ω | originalRouteLetterValid (B := B) L M K h z q R a} =
      G ∩ (Present (a.entry home) ∩ (Present (a.exit home) ∩ (R' ∩ (Blank ∩
        (PortOpen (a.firstPort home) ∩ PortOpen (a.lastPort home)))))) := rfl
  rw [he]
  have hp (s : State d) : MeasurableSet (PortOpen s) := hω (measurableSet_nonreturning s)
  have hP (u : Site d) : MeasurableSet (Present u) := measurableSet_originalAnchorCore (B := B) L M K h u
  exact (MeasurableSet.const _).inter ((hP _).inter ((hP _).inter
    ((MeasurableSet.const _).inter (hblank.inter ((hp _).inter (hp _))))))


theorem measurableSet_originalRouteEligible (L M K h : ℝ) (q : Site d) (R : ℕ)
    (x y : Site d) (w : OriginalRouteWord d) :
    MeasurableSet {z : AnchorGeometrySample b d | originalRouteEligible (B := B) L M K h z q R x y w} := by
  let Ω := AnchorGeometrySample b d
  let home := gridCellCorner B q
  let T := {z : Ω | ∀ a ∈ w, originalRouteLetterValid (B := B) L M K h z q R a}
  have hT : MeasurableSet T := by
    rw [show T = ⋂ a : OriginalRouteLetter d, ⋂ (_ : a ∈ w),
        {z : Ω | originalRouteLetterValid (B := B) L M K h z q R a} by ext z; simp [T]]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      measurableSet_originalRouteLetterValid L M K h q R a
  by_cases hp : originalRouteJoins home x w y ∧ ((w.map (OriginalRouteLetter.entry home)) ++ [y]).Nodup
  · simpa [originalRouteEligible,home,hp,T] using hT
  · have he : {z : Ω | originalRouteEligible (B := B) L M K h z q R x y w} = ∅ := by
      ext z
      exact ⟨fun hz => hp ⟨hz.1,hz.2.1⟩,False.elim⟩
    rw [he]
    exact MeasurableSet.empty

/-- Candidate words join the two actual lexicographic original
anchors through a window of radius twice the common ancestor side. -/
def originalAnchorRouteWordEligible (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (q : Site d) (i : Fin d) (word : OriginalRouteWord d) : Prop :=
  let anchor := zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1)
    (fun y => (z.2 y).2) (anchorGeometryDigits z)
  ∃ m₁ m₂ x y, anchor q = some (m₁,x) ∧ anchor (q + Port.displacement (i,true)) = some (m₂,y) ∧
    originalRouteEligible (B := B) L M K h z q (2 * b^(max m₁ m₂)) x y word

theorem measurableSet_originalAnchorRouteWordEligible (hb : 0 < b) (L M K h : ℝ)
    (q : Site d) (i : Fin d) (word : OriginalRouteWord d) :
    MeasurableSet {z : AnchorGeometrySample b d |
      originalAnchorRouteWordEligible (B := B) L M K h z q i word} := by
  let Ω := AnchorGeometrySample b d
  let anchor (z : Ω) := zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1)
    (fun y => (z.2 y).2) (anchorGeometryDigits z)
  rw [show {z : Ω | originalAnchorRouteWordEligible (B := B) L M K h z q i word} =
      ⋃ m₁ : ℕ, ⋃ m₂ : ℕ, ⋃ x : Site d, ⋃ y : Site d,
        {z | anchor z q = some (m₁,x)} ∩
        ({z | anchor z (q + Port.displacement (i,true)) = some (m₂,y)} ∩
          {z | originalRouteEligible (B := B) L M K h z q (2 * b^(max m₁ m₂)) x y word}) by
    ext z
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,originalAnchorRouteWordEligible]
    rfl]
  exact MeasurableSet.iUnion fun m₁ => MeasurableSet.iUnion fun m₂ => MeasurableSet.iUnion fun x =>
    MeasurableSet.iUnion fun y => (measurableSet_zeroCutAnchor_some hb L M K h q x m₁).inter
      ((measurableSet_zeroCutAnchor_some hb L M K h (q+Port.displacement (i,true)) y m₂).inter
        (measurableSet_originalRouteEligible L M K h q _ x y word))

/-- Fix a countable order once on the relative route words. The
order is independent of the matching, marks, cuts and grid phase. -/
noncomputable instance originalRouteWordEncodable : Encodable (OriginalRouteWord d) :=
  Encodable.ofCountable _

/-- The measurable relative-order route selector reads the least
admissible word when the actual anchor endpoints admit one. -/
noncomputable def selectOriginalAnchorRoute (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (q : Site d) (i : Fin d) : Option (OriginalRouteWord d) :=
  if hx : ∃ n, ∃ w, Encodable.encode w = n ∧ originalAnchorRouteWordEligible (B := B) L M K h z q i w
  then Encodable.decode (Nat.find hx)
  else none

theorem selectOriginalAnchorRoute_some_iff (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (q : Site d) (i : Fin d) (w : OriginalRouteWord d) :
    selectOriginalAnchorRoute (B := B) L M K h z q i = some w ↔
      originalAnchorRouteWordEligible (B := B) L M K h z q i w ∧
      ∀ w', Encodable.encode w' < Encodable.encode w →
        ¬ originalAnchorRouteWordEligible (B := B) L M K h z q i w' := by
  let eligible := originalAnchorRouteWordEligible (B := B) L M K h z q i
  unfold selectOriginalAnchorRoute
  constructor
  · intro he
    by_cases hx : ∃ n, ∃ w, Encodable.encode w = n ∧ eligible w
    · rw [dif_pos hx] at he
      obtain ⟨u,hu,hgu⟩ := Nat.find_spec hx
      have hw : u = w := by
        rw [← hu,Encodable.encodek] at he
        exact Option.some.inj he
      subst u
      exact ⟨hgu,fun w' hw' h => Nat.find_min hx (hu ▸ hw') ⟨w',rfl,h⟩⟩
    · rw [dite_eq_right hx] at he
      cases he
  · rintro ⟨hw,hm⟩
    have hx : ∃ n, ∃ w, Encodable.encode w = n ∧ eligible w :=
      ⟨_,w,rfl,hw⟩
    rw [dif_pos hx]
    have he : Nat.find hx = Encodable.encode w := by
      apply le_antisymm (Nat.find_min' hx ⟨w,rfl,hw⟩)
      by_contra! hlt
      obtain ⟨u,hu,hgu⟩ := Nat.find_spec hx
      exact hm u (hu.symm ▸ hlt) hgu
    rw [he,Encodable.encodek]

theorem measurableSet_selectOriginalAnchorRoute_some (hb : 0 < b) (L M K h : ℝ)
    (q : Site d) (i : Fin d) (word : OriginalRouteWord d) :
    MeasurableSet {z : AnchorGeometrySample b d |
      selectOriginalAnchorRoute (B := B) L M K h z q i = some word} := by
  let Ω := AnchorGeometrySample b d
  let E (w : OriginalRouteWord d) : Set Ω := {z |
    originalAnchorRouteWordEligible (B := B) L M K h z q i w}
  rw [show {z : Ω | selectOriginalAnchorRoute (B := B) L M K h z q i = some word} =
      E word ∩ ⋂ w : OriginalRouteWord d, ⋂ (_ : Encodable.encode w < Encodable.encode word), (E w)ᶜ by
    ext z
    simp only [mem_ofPred_eq,selectOriginalAnchorRoute_some_iff,mem_inter_iff,mem_iInter,
      mem_compl_iff,E]]
  exact (measurableSet_originalAnchorRouteWordEligible hb L M K h q i word).inter
    (MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
      (measurableSet_originalAnchorRouteWordEligible hb L M K h q i w).compl)

end LorentzMirror.Homogenization
