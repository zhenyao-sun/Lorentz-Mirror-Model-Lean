import LorentzMirror.Escape.RootLate.FairInactiveReportTransfer
import LorentzMirror.Escape.RootLate.InactiveSlicePathCount

open scoped Classical

namespace LorentzMirror.Retention

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}

/-- The actual orientation read from the augmenting fair path coins. -/
noncomputable def actualFairOrientation (u : FairProfile region cuts) : BoxOrientation region cuts where
  active := Active (profileEnvironment region u.1) (keptBonds region cuts)
  outward a := ∃ h : a.1 ∈ region ∧ Active (profileEnvironment region u.1) (keptBonds region cuts) a,
    u.2.sign ⟨a,h⟩ = true
  terminal a _ h := Or.inl ⟨0,by simpa only [stateAt_zero] using h⟩
  active_bond a _ := active_reverseState _ _ a
  flip a h ha := by
    let ω := profileEnvironment region u.1
    have haz := (physicalBond_mem_keptBonds.mp h).2.1
    let z : ActiveHalf ω region cuts := ⟨a,haz,ha⟩
    let z' := ActiveHalf.reverseKept ω region cuts z h
    have hn := u.2.reverse_sign z h
    change (∃ h', u.2.sign ⟨reverseState a,h'⟩ = true) ↔
        ¬ (∃ h', u.2.sign ⟨a,h'⟩ = true)
    constructor
    · rintro ⟨hr,htrue⟩ ⟨hl,ht⟩
      change u.2.sign z' = true at htrue
      change u.2.sign z = true at ht
      rw [ht] at hn
      have he : (true : Bool) = false := htrue.symm.trans hn
      cases he
    · intro hneg
      refine ⟨z'.property,?_⟩
      change u.2.sign z' = true
      rw [hn]
      have hz : u.2.sign z = false := Bool.eq_false_of_not_eq_true (fun ht => hneg ⟨z.property,ht⟩)
      simp [hz]

theorem actualFairOrientation_signsAgree (u : FairProfile region cuts) :
    (actualFairOrientation u).SignsAgree u := by
  intro a
  have h : (actualFairOrientation u).outward a.val ↔ u.2.sign a = true := by
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨a.property,h⟩⟩
  by_cases ho : (actualFairOrientation u).outward a.val
  · rw [decide_eq_true ho]
    exact h.mp ho
  · rw [decide_eq_false ho]
    exact Bool.eq_false_of_not_eq_true (fun ht => ho (h.mpr ht))

/-- Actual profiles belong to the physical compressed fair exposure
formed by any honest finite report of their matchings. Inactive
pairs may all be disclosed in this report. -/
theorem actualFairOrientation_observed (u : FairProfile region cuts)
    (flags : ↥region → Bool) (known : ↥region → Port d → Option (Port d))
    (hflags : RespectsMarks flags u.1)
    (hknown : ∀ i v w, known i v = some w → (u.1 i).2 v = w) :
    (actualFairOrientation u).ObservedProfile flags known u.1 := by
  let B := actualFairOrientation u
  let ω := profileEnvironment region u.1
  have hω (i : ↥region) : ω i.val = (u.1 i).2 := by simp [ω,profileEnvironment,i.property]
  have hscatter (i : ↥region) (v : Port d) :
      Active ω (keptBonds region cuts) (i.val,(u.1 i).2 v) ↔
        Active ω (keptBonds region cuts) (i.val,v) := by
    have he : localMate ω (i.val,v) = (i.val,(u.1 i).2 v) :=
      Prod.ext rfl (congrArg (fun m : Matching d => m v) (hω i))
    rw [← he,← step_reverseState_eq_localMate,active_step_iff _ (keptBonds_finite region cuts),
      active_reverseState]
  let m (i : ↥region) : CompatibleMatching (B.portMask i) := ⟨(u.1 i).2,hscatter i⟩
  have hm : B.extendField m = ω := by
    funext x
    rfl
  refine ⟨hflags,hknown,m,fun _ => rfl,?_,?_⟩
  · intro a ha hu
    rw [hm]
    let x : ActiveHalf ω region cuts := ⟨a,ha,hu⟩
    let y := ActiveHalf.scatter ω region cuts x
    change (∃ h, u.2.sign ⟨y.val,h⟩ = true) ↔ ¬(∃ h, u.2.sign ⟨x.val,h⟩ = true)
    have hx : (∃ h, u.2.sign ⟨x.val,h⟩ = true) ↔ u.2.sign x = true :=
      ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.property,h⟩⟩
    have hy : (∃ h, u.2.sign ⟨y.val,h⟩ = true) ↔ u.2.sign y = true :=
      ⟨fun ⟨_,h⟩ => h,fun h => ⟨y.property,h⟩⟩
    rw [hx,hy,u.2.scatter_sign x]
    cases u.2.sign x <;> decide
  · intro a _
    rw [hm]
    rfl

theorem actualFairOrientation_mem_compressed (u : FairProfile region cuts)
    (flags : ↥region → Bool) (known : ↥region → Port d → Option (Port d))
    (hflags : RespectsMarks flags u.1)
    (hknown : ∀ i v w, known i v = some w → (u.1 i).2 v = w) :
    ∃ hW : Nonempty ((actualFairOrientation u).ActiveCompletions flags known),
      u ∈ Finset.univ.map ((actualFairOrientation u).compressedFairProfile flags known hW) := by
  let B := actualFairOrientation u
  have ho := actualFairOrientation_observed u flags known hflags hknown
  obtain ⟨PI,_,_⟩ := Finset.mem_map.mp ((B.mem_physicalProfile_iff flags known u.1).mpr ho)
  let hW : Nonempty (B.ActiveCompletions flags known) := ⟨PI.1⟩
  exact ⟨hW,(B.mem_compressedFairProfile_iff flags known hW u).mpr
    ⟨ho,actualFairOrientation_signsAgree u⟩⟩

end LorentzMirror.Retention
