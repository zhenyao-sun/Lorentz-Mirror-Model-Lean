module

public import Lorentz.Transport.ContactScoreMarks
public import Lorentz.Transport.ContactOutputBudget

@[expose] public section

namespace Lorentz.Transport.ContactSourceLane

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Surgery
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

local notation "I" => Center q hq n j
local notation "Lane" => ContactSourceLane input code v hanchor
local notation "cut" => square input.anchor (energyRadius n j)
local notation "Atom" => InsertionLawAtom input.tile input.sites
local notation "geo" => energyGeometry q hq n input.anchor j

/-- Each marked depth is a member of the actual rounded slab
catalogue, with its original-coordinate inward stub. -/
abbrev ContactDepthMark (r v : ℕ) := Σ turn : Fin 4, Σ unit : Fin 256,
  Σ row : physicalContactRows r v unit, CutStub (orientedDepthSlab r v turn unit row.val)

abbrev ContactMark (inside : Finset Vertex) (r v : ℕ) :=
  (Fin 256 × inside) ⊕ (Bool × ContactDepthMark r v)

local notation "Mark" => ContactMark cut (energyRadius n j) v

noncomputable def contactDepthMark (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites) (rev : Bool) :
    ContactDepthMark (energyRadius n j) v :=
  let C := x.1.chart hanchor
  ⟨C.turn,x.2.1,⟨C.row x.2.1,C.row_mem_physicalContactRows x.2.1⟩,x.depthMark hv hin rev⟩

/-- Only the two inward stubs of this lane are marked. Its static
circuit heads are marked at its own rounded unit. -/
def ReadsContactMark (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites) (mark : Mark) : Prop :=
  match mark with
  | .inl (unit,y) => x.2.1 = unit ∧ x.HasHeadMark hv y.val
  | .inr (rev,z) => x.contactDepthMark hv hin rev = z

noncomputable def contactMarkScore (b : Atom) (s : ℝ) (B : Bool → ℕ) (hweak : 0 < (geo).weak)
    (mark : Mark) (t : I ⊕ I → ℝ) : ℝ≥0∞ :=
  match mark with
  | .inl (_,y) => ENNReal.ofReal (completedHeadCharge b s B hweak y.val t)
  | .inr (_,z) => ENNReal.ofReal (completedMarkedDepthCharge b s z.1 z.2.1 z.2.2.1.val z.2.2.2 t)

theorem measurable_contactMarkScore (b : Atom) (s : ℝ) (hs : startTime q hq n j ≤ s)
    (hM : 0 < moderate q hq n j) (B : Bool → ℕ) (hweak : 0 < (geo).weak) (mark : Mark) :
    Measurable (contactMarkScore b s B hweak mark) := by
  rcases mark with ⟨_,y⟩ | ⟨_,z⟩
  · exact (measurable_completedHeadCharge b s hs hM B hweak y.val).ennreal_ofReal
  · exact (measurable_completedMarkedDepthCharge b s hs hM z.1 z.2.1 z.2.2.1.val z.2.2.2).ennreal_ofReal

set_option maxHeartbeats 750000 in
/-- After the actual active mask is read, the lane score reindexes
exactly into this finite catalogue of marked completed scores. -/
theorem completedLaneCharge_eq_sum_contactMarks (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (B : Bool → ℕ) (hweak : 0 < (geo).weak) (t : I ⊕ I → ℝ)
    (hSite : (x.contact hv).physicalSite ∉ (chosenInsertionAtomSample input s (x.outputAtom hv hin) t).active) :
    x.completedLaneCharge hv hin s B hweak t = ∑ mark : Mark,
      if x.ReadsContactMark hv hin mark then contactMarkScore (x.outputAtom hv hin) s B hweak mark t else 0 := by
  classical
  let b := x.outputAtom hv hin
  rw [completedLaneCharge_eq_marks x hv hin s B hweak t hSite,Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x.2.1]
    · simp only [ReadsContactMark,contactMarkScore,true_and]
      rw [Finset.sum_filter]
      have hAttach : (cut).attach = Finset.univ := Finset.ext fun y ↦ by simp
      rw [← Finset.sum_attach,hAttach]
    · intro unit _ hu
      simp only [ReadsContactMark,Ne.symm hu,false_and,if_false,Finset.sum_const_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro rev _
    rw [Finset.sum_eq_single (x.contactDepthMark hv hin rev)]
    · simp only [ReadsContactMark,contactMarkScore,contactDepthMark,ite_true]
    · intro z _ hz
      unfold ReadsContactMark
      rw [if_neg (Ne.symm hz)]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim

end Lorentz.Transport.ContactSourceLane
