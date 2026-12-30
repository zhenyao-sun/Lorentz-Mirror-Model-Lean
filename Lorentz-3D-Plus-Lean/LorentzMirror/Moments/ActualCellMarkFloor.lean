import LorentzMirror.Moments.ActualCellContactBridge

namespace LorentzMirror.Moments.CutVolume
open scoped Classical BigOperators

variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
  {corner : Site d} {inside : cellSites corner B ⊆ V.sites} {L K M : ℕ} {h : ℝ}

/-- A slice with fewer than B omissions contains a complete transverse
line, whether or not the line indexing the slice is complete. -/
theorem MomentCellGood.exists_complete_transverse
    (good : MomentCellGood V ω mark corner inside L K M h) (hK : K < B)
    (line : CellLine d B) (axis : Fin d) (ha : axis ≠ line.axis) :
    ∃ k : Fin B, V.CompleteLine ω inside
      (CellLine.atOffset axis (Function.update line.base line.axis k)) := by
  by_contra! hn
  have he : (Finset.univ.filter fun k : Fin B =>
      CellLine.atOffset axis (Function.update line.base line.axis k) ∉
        V.actualCompleteLines corner inside ω) = Finset.univ := by
    ext k
    simp [actualCompleteLines, hn k]
  have hp := good.slices line axis ha
  rw [he, Finset.card_univ, Fintype.card_fin] at hp
  omega

/-- The source superset expansion forces two marks on each complete
line as soon as its single-line slope exceeds the maximum contact
degree of one mark. -/
theorem MomentCellGood.twoMarks_of_slope
    (good : MomentCellGood V ω mark corner inside L K M h) (hK : K < B)
    (transverse : Fin d → Fin d) (ht : ∀ i, transverse i ≠ i)
    (hh : (2 * (d : ℝ)) < h)
    (l : CellLine d B) (hl : V.CompleteLine ω inside l) :
    2 ≤ (lineMarks (c := corner) l mark).card := by
  classical
  let complete := V.actualCompleteLines corner inside ω
  obtain ⟨k,hk⟩ := good.exists_complete_transverse hK l (transverse l.axis) (ht _)
  let other := CellLine.atOffset (transverse l.axis) (Function.update l.base l.axis k)
  have hne : l ≠ other := fun he => ht _ (congrArg CellLine.axis he).symm
  have hpair : ({l,other} : Finset (CellLine d B)) ⊆ complete := by
    intro line hline
    rcases Finset.mem_insert.mp hline with he | he
    · subst line
      simp [complete,actualCompleteLines,hl]
    · rw [Finset.mem_singleton] at he
      subst line
      simp [complete,actualCompleteLines,other,hk]
  have hc : 2 ≤ complete.card := by
    have he := Finset.card_le_card hpair
    simpa [hne] using he
  let edges := (CellLine.completeContactBoundary complete {l}).filter
    (fun e => mark (fun i => corner i + (e.2 i : ℤ)) = true)
  have hbound : h ≤ (edges.card : ℝ) := by
    have hs : ({l} : Finset (CellLine d B)) ⊆ complete := fun x hx => hpair (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hx)))
    simpa [edges] using good.expand complete {l} (by exact Finset.Subset.rfl) hs (by simpa using hc)
  by_contra! hsmall
  have hm (e : edges) :
      (CellLine.fullContactTail e.val = l ∧ CellLine.fullContactHead e.val ≠ l) ∨
        (CellLine.fullContactHead e.val = l ∧ CellLine.fullContactTail e.val ≠ l) := by
    have he := e.property
    simp only [edges,CellLine.completeContactBoundary,contactBoundary,
      Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] at he
    tauto
  have hmark (e : edges) : e.val.2 l.axis ∈ lineMarks (c := corner) l mark := by
    have hi : CellLine.atOffset l.axis e.val.2 = l := by
      rcases hm e with ⟨he,_⟩ | ⟨he,_⟩
      · have ha : e.val.1.1 = l.axis := congrArg CellLine.axis he
        rw [← ha]
        exact he
      · have ha : e.val.1.2 = l.axis := congrArg CellLine.axis he
        rw [← ha]
        exact he
    apply (mem_lineMarks _ _ _).mpr
    have hsite := cellLine_atOffset_site corner l.axis e.val.2
    rw [hi] at hsite
    rw [hsite]
    exact (Finset.mem_filter.mp e.property).2
  let tag (e : edges) : Bool × Fin d :=
    if CellLine.fullContactTail e.val = l then (true,e.val.1.2) else (false,e.val.1.1)
  have htag : Function.Injective tag := by
    intro e f he
    have heq : e.val.2 l.axis = f.val.2 l.axis := by
      by_contra hn
      exact (not_le_of_gt hsmall) (by
        have hh := Finset.card_le_card (s := ({e.val.2 l.axis, f.val.2 l.axis} : Finset (Fin B)))
          (t := lineMarks (c := corner) l mark) (by
            intro j hj
            simp only [Finset.mem_insert,Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact hmark e
            · exact hmark f)
        simpa [hn] using hh)
    have hoff (x : edges) : Function.update l.base l.axis (x.val.2 l.axis) = x.val.2 := by
      have hx : CellLine.atOffset l.axis x.val.2 = l := by
        rcases hm x with ⟨hx,_⟩ | ⟨hx,_⟩
        · rw [← show x.val.1.1 = l.axis from congrArg CellLine.axis hx]
          exact hx
        · rw [← show x.val.1.2 = l.axis from congrArg CellLine.axis hx]
          exact hx
      rw [← hx]
      simp [CellLine.atOffset,Function.update_idem]
    have hoff' : e.val.2 = f.val.2 := by rw [← hoff e, ← hoff f, heq]
    apply Subtype.ext
    apply Prod.ext _ hoff'
    rcases hm e with ⟨he₁,he₂⟩ | ⟨he₂,he₁⟩ <;>
      rcases hm f with ⟨hf₁,hf₂⟩ | ⟨hf₂,hf₁⟩
    · simp only [tag,he₁,hf₁,ite_true,Prod.mk.injEq,true_and] at he
      exact Prod.ext ((congrArg CellLine.axis he₁).trans (congrArg CellLine.axis hf₁).symm) he
    · simp [tag,he₁,hf₁] at he
    · simp [tag,he₁,hf₁] at he
    · simp only [tag,he₁,hf₁,ite_false,Prod.mk.injEq,true_and] at he
      exact Prod.ext he ((congrArg CellLine.axis he₂).trans (congrArg CellLine.axis hf₂).symm)
  have hle : edges.card ≤ 2*d := by
    have he := Fintype.card_le_of_injective tag htag
    simpa using he
  exact (not_le_of_gt hh) (hbound.trans (by exact_mod_cast hle))

end LorentzMirror.Moments.CutVolume
