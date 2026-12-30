import LorentzMirror.Homogenization.RareRoot.OriginalSplitCharge
import LorentzMirror.Homogenization.RareRoot.CubeExclusion
import LorentzMirror.Homogenization.RareRoot.SplitIncidenceExclusion

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention
open Filter
open scoped Classical

namespace LorentzMirror.Homogenization

/-- Forget the orientation of a physical named return, retaining its
two actual port names and its original environment. -/
def OriginalNamedAdj {d : ℕ} (ω : Environment d) (K : Set (Site d)) (x y : Site d) : Prop :=
  ∃ (a a' : State d) (j : ℕ), a.1 ∈ K ∧ a'.1 ∈ K ∧ Nonreturning ω a ∧
    namedReturn ω (fun _ => false) K (.inl a) = some (j,.inl a') ∧
    ((x = a.1 ∧ y = a'.1) ∨ (y = a.1 ∧ x = a'.1))

theorem originalRoute_named_reachable {B b d : ℕ} [NeZero B]
    (L M K h : ℝ) (z : AnchorGeometrySample b d) (q x y : Site d)
    (r : ℕ) (w : OriginalRouteWord d)
    (hstraight : ∀ a, (z.2 a).1 = false → (z.2 a).2 = Matching.straight d)
    (hw : originalRouteEligible (B := B) L M K h z q r x y w) :
    Relation.ReflTransGen
      (OriginalNamedAdj (fun a => (z.2 a).2)
        (zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1)
          (fun a => (z.2 a).2) (anchorGeometryDigits z))) x y := by
  let home := gridCellCorner B q
  let ω : Environment d := fun a => (z.2 a).2
  let core := zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1)
    ω (anchorGeometryDigits z)
  have hpath := hw.1
  have hvalid := hw.2.2
  clear hw
  induction w generalizing x with
  | nil => cases hpath; exact .refl
  | cons a w ih =>
      obtain ⟨hentry, hrest⟩ := hpath
      have ha := hvalid a List.mem_cons_self
      have hret := originalRouteLetter_uncut_namedReturn L M K h ha hstraight
      have htail := ih (a.exit home) hrest (fun e he => hvalid e (List.mem_cons_of_mem _ he))
      suffices OriginalNamedAdj ω core x (a.exit home) from htail.head this
      refine ⟨a.firstPort home, a.lastPort home, a.2.2.1, ?_, ?_, ha.2.2.2.2.2.1, hret, ?_⟩
      · cases hb : a.2.2.2
        · simpa [OriginalRouteLetter.exit, OriginalRouteLetter.firstPort, hb] using ha.2.2.1
        · simpa [OriginalRouteLetter.entry, OriginalRouteLetter.firstPort, hb] using ha.2.1
      · cases hb : a.2.2.2
        · simpa [OriginalRouteLetter.entry, OriginalRouteLetter.lastPort, hb] using ha.2.1
        · simpa [OriginalRouteLetter.exit, OriginalRouteLetter.lastPort, hb] using ha.2.2.1
      · cases hb : a.2.2.2
        · exact Or.inr ⟨by simp [OriginalRouteLetter.exit, OriginalRouteLetter.firstPort, hb],
            by simpa [OriginalRouteLetter.entry, OriginalRouteLetter.lastPort, hb] using hentry.symm⟩
        · exact Or.inl ⟨by simpa [OriginalRouteLetter.entry, OriginalRouteLetter.firstPort, hb] using hentry.symm,
            by simp [OriginalRouteLetter.exit, OriginalRouteLetter.lastPort, hb]⟩

/-- A physical site in an actual root box lies in the level-m root
ancestor of its base cell. -/
theorem alignedAncestor_gridCellIndex_eq_zero_of_mem_rootBox {B b d : ℕ} [NeZero B]
    (hb : 0 < b) (digits : Fin d → ℕ → Fin b) (m : ℕ) (x : Site d)
    (hx : x ∈ digitRootBox B digits m) :
    alignedAncestor digits (gridCellIndex B x) m = 0 := by
  funext i
  rw [alignedAncestor_eq_offset_div hb]
  have hB : (0:ℤ) < B := by exact_mod_cast NeZero.pos B
  have h₁ := ((mem_digitRootBox B digits m x).mp hx i).1
  have h₂ := ((mem_digitRootBox B digits m x).mp hx i).2
  have hl : -((digitAmbientRoot digits m i).val : ℤ) ≤ x i / B := by
    rw [Int.le_ediv_iff_mul_le hB]
    convert h₁ using 1 <;> ring
  have hu : x i / (B:ℤ) < ((b^m : ℕ) : ℤ) - (digitAmbientRoot digits m i).val := by
    rw [Int.ediv_lt_iff_lt_mul hB, mul_comm]
    exact h₂
  apply Int.ediv_eq_zero_of_lt
  · change 0 ≤ x i / (B:ℤ) + _
    omega
  · change x i / (B:ℤ) + _ < _
    push_cast at hu
    omega

/-- The actual original uncut core is connected in its named undirected
return graph. Join two occupied slots through any retained common
ancestor once both sites belong to the same exhausting root box. -/
theorem originalNamedCore_connected {B b n : ℕ} [NeZero B] (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : AnchorGeometrySample b (n+3))
    (hex : ∀ a, ∀ᶠ m in atTop, a ∈ digitRootBox B (anchorGeometryDigits z) m)
    (hstraight : ∀ a, (z.2 a).1 = false → (z.2 a).2 = Matching.straight (n+3)) :
    let ω : Environment (n+3) := fun a => (z.2 a).2
    let core := zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1) ω
      (anchorGeometryDigits z)
    ∀ x ∈ core, ∀ y ∈ core, Relation.ReflTransGen (OriginalNamedAdj ω core) x y := by
  intro ω core x hx y hy
  obtain ⟨m, hxm, hym⟩ := ((hex x).and (hex y)).exists
  let digits := anchorGeometryDigits z
  let qx := gridCellIndex B x
  let qy := gridCellIndex B y
  have he : alignedAncestor digits qx m = alignedAncestor digits qy m :=
    (alignedAncestor_gridCellIndex_eq_zero_of_mem_rootBox (by omega) digits m x hxm).trans
      (alignedAncestor_gridCellIndex_eq_zero_of_mem_rootBox (by omega) digits m y hym).symm
  have hcell (v : Site (n+3)) : v ∈ cellSites (gridCellCorner B (gridCellIndex B v)) B := by
    change v ∈ cellSites (fun i => (B:ℤ)*(gridCellIndex B v i)) B
    simpa using
      gridCellIndex_mem_physicalWindow (B := B) (gridCellIndex B v) v 0 (fun i => by simp)
  have hcx := zeroCutAnchorCandidates_of_core (by omega : 0 < b) L M K h (fun a => (z.2 a).1)
    ω digits qx x m rfl (hcell x) hx
  have hcy := zeroCutAnchorCandidates_of_core (by omega : 0 < b) L M K h (fun a => (z.2 a).1)
    ω digits qy y m rfl (hcell y) hy
  obtain ⟨word, hw⟩ := originalSameAncestorRoute_exists hb L M K h hcap hsize hpos
    z qx x y m hex hstraight (fun j _ => hx.2.1 j) hcx (he.symm ▸ hcy)
  exact originalRoute_named_reachable L M K h z qx x y (b^m) word hstraight hw

/-- Locate a core vertex at its actual coarse cell. The two distinguished
source vertices can share the center because they carry separate names. -/
def splitRootCell (B : ℕ) {d : ℕ} (K : Set (Site d)) : (K ⊕ Bool) → Site d :=
  Sum.elim (fun x => gridCellIndex B x.val) (fun _ => 0)

theorem splitRootCell_radius_proper {B d : ℕ} [NeZero B] (K : Set (Site d)) (r : ℕ) :
    {v | exclusionCellRadius (splitRootCell B K v) < r}.Finite := by
  apply Set.finite_preimage_inl_and_inr.mp
  constructor
  · let S := cellSites (fun _ : Fin d => -(B:ℤ)*r) (B*(2*r+1))
    have hs : (↑S : Set (Site d)).Finite := S.finite_toSet
    refine (hs.preimage Subtype.val_injective.injOn).subset ?_
    intro x hx
    have hh : exclusionCellRadius (gridCellIndex B x.val) < r := hx
    have hnear : cellWithin r (gridCellIndex B x.val) 0 := by
      intro i
      have hi : ((gridCellIndex B x.val) i).natAbs ≤ exclusionCellRadius (gridCellIndex B x.val) :=
        Finset.le_sup (f := fun j => ((gridCellIndex B x.val) j).natAbs) (Finset.mem_univ i)
      simpa using (show (((gridCellIndex B x.val i).natAbs : ℕ) : ℤ) ≤ (r:ℤ) by
        exact_mod_cast hi.trans hh.le)
    exact (by simpa [S] using gridCellIndex_mem_physicalWindow 0 x.val r hnear)
  · exact Set.toFinite _

/-- Source reachability uses the actual connected original named core
and the two genuine split incidences. Reorientation of uncut jumps
has no effect on this undirected comparison. -/
theorem originalNamedCore_split_reachesSource {d : ℕ} {E : Type*}
    (ω : Environment d) (K : Set (Site d)) (G : LocallyFiniteArrows (K ⊕ Bool) E)
    (rootStart rootEnd : K)
    (hconn : ∀ x ∈ K, Relation.ReflTransGen (OriginalNamedAdj ω K) rootStart.val x)
    (hkeep : ∀ x y : K, OriginalNamedAdj ω K x.val y.val →
      G.Undirected (.inl x) (.inl y) ∨
        (x = rootStart ∧ y = rootEnd) ∨ (x = rootEnd ∧ y = rootStart))
    (hstart : G.Undirected (.inl rootStart) (.inr false))
    (hend : G.Undirected (.inl rootEnd) (.inr true))
    (hsrc : ∀ s, G.source (.inr s)) :
    ∀ v, ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected v s := by
  have hs : ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected (.inl rootStart) s :=
    ⟨.inr false, hsrc false, .single hstart⟩
  have ht : ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected (.inl rootEnd) s :=
    ⟨.inr true, hsrc true, .single hend⟩
  have hrev {v w} (h : G.Undirected v w) : G.Undirected w v := by
    obtain ⟨a, ha | ha⟩ := h
    · exact ⟨a, Or.inr ha⟩
    · exact ⟨a, Or.inl ha⟩
  have hp {x : Site d} (hpath : Relation.ReflTransGen (OriginalNamedAdj ω K) rootStart.val x)
      (hx : x ∈ K) : ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected (.inl ⟨x,hx⟩) s := by
    induction hpath with
    | refl => exact hs
    | @tail x y _ h ih =>
        have hx : x ∈ K := by
          rcases h with ⟨a, a', _, ha, ha', _, _, he | he⟩
          · exact he.1.symm ▸ ha
          · exact he.2.symm ▸ ha'
        rcases hkeep ⟨x,hx⟩ ⟨y,‹y ∈ K›⟩ h with hadj | hsrc' | hsrc'
        · obtain ⟨s, hS, hs⟩ := ih hx
          exact ⟨s, hS, hs.head (hrev hadj)⟩
        · exact hsrc'.2 ▸ ht
        · exact hsrc'.2 ▸ hs
  intro v
  cases v with
  | inl x => exact hp (hconn x.val x.property) x.property
  | inr s => exact ⟨.inr s, hsrc s, .refl⟩

/-- Once the physical degree excess is nonnegative and every component
has a source, a sink would already be a finite outgoing-closed set. -/
theorem splitRoot_no_sinks {V E : Type*} (G : LocallyFiniteArrows V E)
    (hbalance : ∀ v, (G.inArrows v).card ≤ (G.outArrows v).card)
    (hreach : ∀ v, ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected v s) :
    ∀ v, (G.outArrows v).Nonempty := by
  intro v
  by_contra h
  apply G.no_finite_outgoing_closed hbalance hreach {v} ⟨v, Finset.mem_singleton_self _⟩
  intro a ha
  have he := Finset.mem_singleton.mp ha
  exact (h ⟨a, (G.mem_outArrows a v).mpr he⟩).elim

end LorentzMirror.Homogenization
