import LorentzMirror.Homogenization.SignedErgodicity.FiniteCircuitWindow
import LorentzMirror.Homogenization.RootedCoreCellTranslation

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Two windows share a circuit whose return period is within the
truncation horizon, witnessed from the left window. -/
def ShortCircuitWindowCollision (ω : Environment d) (B R : ℕ)
    (win : Finset (State d)) (q r : Site d) : Prop :=
  ∃ a ∈ win, ∃ b ∈ win, ∃ m, 0 < m ∧ m ≤ R ∧
    stateAt ω (shiftState (cellOffset B q) a) m = shiftState (cellOffset B q) a ∧
    trajectoryBonds ω (shiftState (cellOffset B q) a) =
      trajectoryBonds ω (shiftState (cellOffset B r) b)

/-- The number of colliding pairs of windows attributable to a
bounded returning circuit is linear in the number of observation
cells. A departure offset, arrival offset, direction and time
determine the second cell uniquely. -/
theorem shortCircuitWindowCollision_card_le (ω : Environment d) {B : ℕ} (hB : 0 < B)
    (R : ℕ) (win : Finset (State d)) (I : Finset (Site d)) :
    ((I ×ˢ I).filter (fun qr => ShortCircuitWindowCollision ω B R win qr.1 qr.2)).card ≤
      I.card*(win.card^2*R*2) := by
  let E := (I ×ˢ I).filter (fun qr => ShortCircuitWindowCollision ω B R win qr.1 qr.2)
  let F (q : Site d) := I.filter (fun r => ShortCircuitWindowCollision ω B R win q r)
  let S := ((win ×ˢ win) ×ˢ Finset.range R) ×ˢ (Finset.univ : Finset Bool)
  have hcard (q : Site d) : (F q).card ≤ S.card := by
    by_cases hq : (F q).Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hq]
    obtain ⟨r₀,h₀⟩ := hq
    let read (code : ((State d × State d) × ℕ) × Bool) : State d :=
      let t := stateAt ω (shiftState (cellOffset B q) code.1.1.1) code.1.2
      if code.2 then reverseState t else t
    have he (r) (hr : r ∈ F q) : ∃ code ∈ S,
        shiftState (cellOffset B r) code.1.1.2 = read code := by
      have hh := (Finset.mem_filter.mp hr).2
      obtain ⟨a,ha,b,hb,m,hm,hR,hret,htraj⟩ := hh
      obtain ⟨k,hk,he | he⟩ := returning_trajectory_state_within ω _ _ hm hret htraj
      · exact ⟨(((a,b),k),false),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨ha,hb⟩,Finset.mem_range.mpr (hk.trans_le hR)⟩,Finset.mem_univ _⟩,he⟩
      · exact ⟨(((a,b),k),true),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨ha,hb⟩,Finset.mem_range.mpr (hk.trans_le hR)⟩,Finset.mem_univ _⟩,he⟩
    choose code hcode hread using he
    let g (r : Site d) := if h : r ∈ F q then code r h else code r₀ h₀
    apply Finset.card_le_card_of_injOn g
    · intro r hr
      rw [show g r = code r hr from dif_pos hr]
      exact hcode r hr
    · intro r hr t ht hg
      change r ∈ F q at hr
      change t ∈ F q at ht
      have hc : code r hr = code t ht := (dif_pos hr).symm.trans (hg.trans (dif_pos ht))
      have heq := (hread r hr).trans ((congrArg read hc).trans (hread t ht).symm)
      have ho : (code r hr).1.1.2 = (code t ht).1.1.2 :=
        congrArg (fun c => c.1.1.2) hc
      rw [ho] at heq
      funext i
      have hs := congrFun (congrArg Prod.fst heq) i
      change (B : ℤ)*r i+_ = (B : ℤ)*t i+_ at hs
      exact mul_left_cancel₀ (by exact_mod_cast hB.ne' : (B : ℤ) ≠ 0) (add_right_cancel hs)
  change E.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := I) (fun qr hqr => (Finset.mem_product.mp (Finset.mem_filter.mp hqr).1).1)]
  have hrow (q : Site d) (hq : q ∈ I) :
      (E.filter (fun qr => qr.1 = q)).card ≤ (F q).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro qr hqr
      obtain ⟨hh,he⟩ := Finset.mem_filter.mp hqr
      obtain ⟨hh',hcol⟩ := Finset.mem_filter.mp hh
      rw [he] at hcol
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hh').2,hcol⟩
    · intro s hs t ht h
      exact Prod.ext ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm) h
  calc
    _ ≤ ∑ _q ∈ I, S.card := Finset.sum_le_sum fun q hq => (hrow q hq).trans (hcard q)
    _ = _ := by simp [S,pow_two,mul_assoc]

end LorentzMirror.Homogenization
