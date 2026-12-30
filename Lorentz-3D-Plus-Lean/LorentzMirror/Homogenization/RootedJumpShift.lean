import LorentzMirror.Homogenization.FiniteBoxShift
import LorentzMirror.Moments.ActualJumpTail

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments Function

variable {d : ℕ}

/-- Recentring an elementary dart translates its site in both the
physical half-port and the labeled terminal cases. -/
theorem dartSite_rebaseDartEquiv (V : CutVolume d) (x : Site d)
    (a : (rebaseVolume V x).Dart) :
    V.dartSite (rebaseDartEquiv V x a) = x + (rebaseVolume V x).dartSite a := by
  cases a <;> rfl

/-- The physical route through a jump is transported index by index,
including the first dart of a terminal-starting route. -/
theorem rebaseDartEquiv_route (V : CutVolume d) (x : Site d) (ω : Environment d)
    (K : Finset (Site d)) (e : (rebaseVolume V x).Jump (translate x ω) (rebaseBox K x))
    (i : Fin (((rebaseVolume V x).alternating (translate x ω) (rebaseBox K x)).length e)) :
    rebaseDartEquiv V x ((rebaseVolume V x).route (translate x ω) (rebaseBox K x) e i) =
      V.route ω K (rebaseJumpEquiv V x ω K e) ⟨i,by rw [rebaseJumpEquiv_length]; exact i.isLt⟩ := by
  exact congrArg Subtype.val ((rebaseActiveDartEquiv_step V x ω K).iterate_right i.val e.val)

/-- The physical diameter tail through a labeled crossing has exactly
the same value in the rooted chart and the original box. -/
theorem longJumpThrough_rebase_iff (V : CutVolume d) (x : Site d) (ω : Environment d)
    (K : Finset (Site d)) (a : (rebaseVolume V x).Dart) (R : ℝ) :
    (rebaseVolume V x).LongJumpThrough (translate x ω) (rebaseBox K x) a R ↔
      V.LongJumpThrough ω K (rebaseDartEquiv V x a) R := by
  let U := rebaseVolume V x
  let D := rebaseDartEquiv V x
  let J := rebaseJumpEquiv V x ω K
  have hroute (e : U.Jump (translate x ω) (rebaseBox K x))
      (i : Fin ((U.alternating (translate x ω) (rebaseBox K x)).length e)) :
      D (U.route (translate x ω) (rebaseBox K x) e i) =
        V.route ω K (J e) ⟨i,by
          change i.val < (V.alternating ω K).length (rebaseJumpEquiv V x ω K e)
          rw [rebaseJumpEquiv_length]
          exact i.isLt⟩ := rebaseDartEquiv_route V x ω K e i
  have hlen (e : U.Jump (translate x ω) (rebaseBox K x)) :
      (V.alternating ω K).length (J e) =
        (U.alternating (translate x ω) (rebaseBox K x)).length e :=
    rebaseJumpEquiv_length V x ω K e
  have hdiam (e : U.Jump (translate x ω) (rebaseBox K x))
      (j k : Fin ((U.alternating (translate x ω) (rebaseBox K x)).length e)) (axis : Fin d) :
      ((V.dartSite (V.route ω K (J e) ⟨k,(hlen e).symm ▸ k.isLt⟩) axis : ℤ) : ℝ) -
        (V.dartSite (V.route ω K (J e) ⟨j,(hlen e).symm ▸ j.isLt⟩) axis : ℝ) =
      (U.dartSite (U.route (translate x ω) (rebaseBox K x) e k) axis : ℝ) -
        (U.dartSite (U.route (translate x ω) (rebaseBox K x) e j) axis : ℝ) := by
    rw [← hroute e k,← hroute e j]
    change ((V.dartSite (rebaseDartEquiv V x _) axis : ℤ) : ℝ) -
      (V.dartSite (rebaseDartEquiv V x _) axis : ℝ) = _
    rw [dartSite_rebaseDartEquiv,dartSite_rebaseDartEquiv]
    simp only [Pi.add_apply,Int.cast_add,add_sub_add_left_eq_sub]
    rfl
  constructor
  · rintro ⟨e,i,hi,j,k,axis,h⟩
    exact ⟨J e,⟨i,(hlen e).symm ▸ i.isLt⟩,(hroute e i).symm.trans (congrArg D hi),
      ⟨j,(hlen e).symm ▸ j.isLt⟩,⟨k,(hlen e).symm ▸ k.isLt⟩,axis,(hdiam e j k axis).symm ▸ h⟩
  · rintro ⟨f,i,hi,j,k,axis,h⟩
    obtain ⟨e,rfl⟩ := J.surjective f
    let i' : Fin ((U.alternating (translate x ω) (rebaseBox K x)).length e) := ⟨i,hlen e ▸ i.isLt⟩
    let j' : Fin ((U.alternating (translate x ω) (rebaseBox K x)).length e) := ⟨j,hlen e ▸ j.isLt⟩
    let k' : Fin ((U.alternating (translate x ω) (rebaseBox K x)).length e) := ⟨k,hlen e ▸ k.isLt⟩
    exact ⟨e,i',D.injective ((hroute e i').trans hi),j',k',axis,hdiam e j' k' axis ▸ h⟩

end LorentzMirror.Homogenization
