import LorentzMirror.Moments.FullBoxLocalProbabilities
import LorentzMirror.Moments.PhysicalBoxLowModes

namespace LorentzMirror.Moments.CutVolume
open scoped Classical BigOperators

variable {d B : ℕ} [NeZero B]

theorem cellLine_atOffset_site (corner : Site d) (i : Fin d) (x : Fin d → Fin B) :
    (CellLine.atOffset i x).site corner (x i) = fun j => corner j + (x j : ℤ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [CellLine.site,CellLine.atOffset]
  · simp [CellLine.site,CellLine.atOffset,Function.update_of_ne hj]

/-- The local expansion on physical offset labels gives exactly the
contact-boundary lower bound used by the energy comparison. -/
theorem PhysicalCellMeans.expands_of_localTests
    {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool} {real : Finset (Site d)}
    (X : PhysicalCellMeans V ω mark B real) (L K M : ℕ) (h : ℝ)
    (good : ∀ i : real, MomentCellGood V ω mark (X.corner i) (X.inside i) L K M h) :
    X.Expands h := by
  classical
  intro i S half
  let complete := V.actualCompleteLines (X.corner i) (X.inside i) ω
  let line : X.Lines i ↪ CellLine d B := ⟨Subtype.val,Subtype.val_injective⟩
  let S' := S.map line
  let labels := (CellLine.completeContactBoundary complete S').filter
    (fun e => mark (fun j => X.corner i j + (e.2 j : ℤ)) = true)
  let target := contactBoundary (fun e : X.Contacts i => e.val.1.1) (fun e => e.val.2.1) S
  have hc (l : CellLine d B) : l ∈ complete ↔ V.CompleteLine ω (X.inside i) l := by
    simp [complete,actualCompleteLines]
  have hcard : complete.card = Fintype.card (X.Lines i) := by
    let e : complete ≃ X.Lines i := Equiv.subtypeEquivRight hc
    exact (Fintype.card_coe _).symm.trans (Fintype.card_congr e)
  have hS : S' ⊆ complete := by
    intro l hl
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hl
    exact (hc _).mpr l.property
  have hbound := (good i).expand complete S' (by exact Finset.Subset.rfl) hS
    (by simpa [S',hcard] using half)
  have properties (e : labels) :
      CellLine.fullContactTail e.val ∈ complete ∧ CellLine.fullContactHead e.val ∈ complete ∧
      ¬ (CellLine.fullContactTail e.val ∈ S' ↔ CellLine.fullContactHead e.val ∈ S') ∧
      mark (fun j => X.corner i j + (e.val.2 j : ℤ)) = true := by
    have he := e.property
    simp only [labels, CellLine.completeContactBoundary, contactBoundary,
      Finset.mem_filter,Finset.mem_univ,true_and] at he
    tauto
  let sideLine (e : labels) (s : Bool) : X.Lines i :=
    if s then ⟨CellLine.fullContactTail e.val,(hc _).mp (properties e).1⟩
    else ⟨CellLine.fullContactHead e.val,(hc _).mp (properties e).2.1⟩
  let eAxis (e : labels) (s : Bool) := if s then e.val.1.1 else e.val.1.2
  have hline (e : labels) (s : Bool) :
      (sideLine e s).val = CellLine.atOffset (eAxis e s) e.val.2 := by
    cases s <;> rfl
  have hsite (e : labels) (s : Bool) :
      (sideLine e s).val.site (X.corner i) (e.val.2 (eAxis e s)) =
        fun j => X.corner i j + (e.val.2 j : ℤ) := by
    rw [hline]
    exact cellLine_atOffset_site _ _ _
  have hpoint (e : labels) (s : Bool) :
      ∃ k, X.point (sideLine e s) k = e.val.2 (eAxis e s) := by
    change e.val.2 (eAxis e s) ∈ Set.range (X.point (sideLine e s))
    rw [PhysicalCellMeans.point, Finset.range_orderEmbOfFin]
    exact (mem_lineMarks _ _ _).mpr (by rw [hsite]; exact (properties e).2.2.2)
  let k (e : labels) (s : Bool) := (hpoint e s).choose
  have hk (e : labels) (s : Bool) : X.point (sideLine e s) (k e s) = e.val.2 (eAxis e s) :=
    (hpoint e s).choose_spec
  have hne (e : labels) : eAxis e true ≠ eAxis e false := by
    intro hh
    have he : CellLine.fullContactTail e.val = CellLine.fullContactHead e.val := by
      change CellLine.atOffset (eAxis e true) e.val.2 = CellLine.atOffset (eAxis e false) e.val.2
      rw [hh]
    exact (properties e).2.2.1 (by rw [he])
  let contact (e : labels) : X.Contacts i :=
    ⟨(⟨sideLine e true,k e true⟩,⟨sideLine e false,k e false⟩), by
      refine ⟨rfl,?_,?_⟩
      · change (sideLine e true).val.site _ (X.point _ (k e true)) =
          (sideLine e false).val.site _ (X.point _ (k e false))
        rw [hk,hk,hsite,hsite]
      · change (sideLine e true).val.axis ≠ (sideLine e false).val.axis
        rw [hline,hline]
        exact hne e⟩
  have hmem (e : labels) (s : Bool) : sideLine e s ∈ S ↔ (sideLine e s).val ∈ S' := by
    simp only [S', Finset.mem_map, line, Function.Embedding.coeFn_mk]
    constructor
    · intro hs
      exact ⟨_,hs,rfl⟩
    · rintro ⟨l,hl,he⟩
      exact Subtype.ext he ▸ hl
  let f (e : labels) : target := ⟨contact e, by
    simp only [target,contactBoundary,Finset.mem_filter,Finset.mem_univ,true_and,contact]
    rw [hmem,hmem]
    exact (properties e).2.2.1⟩
  have hf : Function.Injective f := by
    intro x y he
    have ht := congrArg (fun z : target => z.val.val.1.1) he
    have hh := congrArg (fun z : target => z.val.val.2.1) he
    have hx := congrArg (fun z : target => z.val.val.1) he
    have hax : x.val.1 = y.val.1 := by
      apply Prod.ext
      · simpa [f,contact,sideLine,CellLine.fullContactTail,CellLine.atOffset] using
          congrArg (fun l : X.Lines i => l.val.axis) ht
      · simpa [f,contact,sideLine,CellLine.fullContactHead,CellLine.atOffset] using
          congrArg (fun l : X.Lines i => l.val.axis) hh
    have hs := congrArg (fun p : MarkOccurrence (fun l : X.Lines i => X.markCount i l.val l.property) =>
      p.1.val.site (X.corner i) (X.point p.1 p.2)) hx
    change (sideLine x true).val.site _ (X.point _ (k x true)) =
      (sideLine y true).val.site _ (X.point _ (k y true)) at hs
    rw [hk,hk,hsite,hsite] at hs
    have hoff : x.val.2 = y.val.2 := by
      funext j
      have hj := congrFun hs j
      apply Fin.ext
      exact_mod_cast add_left_cancel hj
    exact Subtype.ext (Prod.ext hax hoff)
  have hm := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe] at hm
  have hm' : (labels.card : ℝ) ≤ target.card := by exact_mod_cast hm
  exact (show h * (S.card : ℝ) ≤ labels.card from by simpa [S',labels] using hbound).trans hm'

end LorentzMirror.Moments.CutVolume
