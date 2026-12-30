import LorentzMirror.Affine.GeometricFaceSampling
import LorentzMirror.Affine.MarkedBoundaryShell

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments Retention DirectedNetwork

noncomputable section

variable {d S B : ℕ}

/-- A row specifies its positive coordinate direction and the
transverse coordinates of an actual elementary cell in the box. -/
abbrev BoxFaceRow (d S : ℕ) := Σ a : Fin d, Moments.CutVolume.FacePort a S

abbrev BoxFaceIndex (d S : ℕ) := BoxFaceRow d S × Fin (S+1)

def boxRowSite (r : BoxFaceRow d S) (j : ℕ) : Site d :=
  fun i => if i = r.1 then (j : ℤ)-1 else (r.2.val.base i : ℤ)

theorem boxRowSite_succ (r : BoxFaceRow d S) (j : ℕ) :
    boxRowSite r (j+1) = boxRowSite r j + Port.displacement (r.1,true) := by
  funext i
  by_cases h : i = r.1 <;> simp [boxRowSite,Port.displacement,h] <;> ring

theorem boxRowSite_outside_lower (r : BoxFaceRow d S) :
    boxRowSite r 0 ∉ Moments.CutVolume.cellSites (0 : Site d) S := by
  intro h
  have hh := (mem_cellSites_iff_coordinates.mp h) r.1
  simp [boxRowSite] at hh

theorem boxRowSite_outside_upper (r : BoxFaceRow d S) :
    boxRowSite r (S+1) ∉ Moments.CutVolume.cellSites (0 : Site d) S := by
  intro h
  have hh := (mem_cellSites_iff_coordinates.mp h) r.1
  simp [boxRowSite] at hh

theorem boxRowSite_inside (r : BoxFaceRow d S) {j : ℕ} (h₀ : 0 < j) (hS : j ≤ S) :
    boxRowSite r j ∈ Moments.CutVolume.cellSites (0 : Site d) S := by
  apply mem_cellSites_iff_coordinates.mpr
  intro i
  have hi := (r.2.val.base i).isLt
  by_cases h : i = r.1 <;> simp [boxRowSite,h] <;> omega

private theorem boxFaceIndex_injective :
    Function.Injective (fun x : BoxFaceIndex d S => (boxRowSite x.1 x.2.val,x.1.1)) := by
  rintro ⟨⟨a,L⟩,j⟩ ⟨⟨a',L'⟩,j'⟩ h
  have ha : a = a' := congrArg Prod.snd h
  subst a'
  have hx := congrArg Prod.fst h
  have hj : j = j' := by
    have he := congrFun hx a
    simp [boxRowSite] at he
    exact Fin.ext he
  have hL : L = L' := by
    rcases L with ⟨⟨a₁,q,hq⟩,ha₁⟩
    rcases L' with ⟨⟨a₂,q',hq'⟩,ha₂⟩
    change a₁ = a at ha₁
    change a₂ = a at ha₂
    subst a₁ a₂
    have hbase : q = q' := by
      funext i
      apply Fin.ext
      by_cases hi : i = a
      · subst i
        exact hq.trans hq'.symm
      · have he := congrFun hx i
        simp [boxRowSite,hi] at he
        exact he
    subst q'
    rfl
  subst j' L'
  rfl

/-- Positive faces with both lower and upper outer links, each
represented once even if no physical path crosses it. -/
def boxFaceIndex (d S : ℕ) : BoxFaceIndex d S ↪ GridFace d :=
  ⟨fun x => (boxRowSite x.1 x.2.val,x.1.1),boxFaceIndex_injective⟩

theorem boxFaceIndex_mem (f : GridFace d)
    (haxis : (-1 : ℤ) ≤ f.1 f.2 ∧ f.1 f.2 < S)
    (htan : ∀ i, i ≠ f.2 → 0 ≤ f.1 i ∧ f.1 i < S) [NeZero S] :
    f ∈ (Finset.univ : Finset (BoxFaceIndex d S)).map (boxFaceIndex d S) := by
  let a := f.2
  let q (i : Fin d) : Fin S := if hi : i = a then 0 else
    ⟨(f.1 i).toNat, by have ht := htan i hi; omega⟩
  let L : Moments.CutVolume.FacePort a S := ⟨⟨a,q,by simp [q]⟩,rfl⟩
  let j : Fin (S+1) := ⟨(f.1 a+1).toNat,by dsimp [a]; omega⟩
  refine Finset.mem_map.mpr ⟨(⟨a,L⟩,j),Finset.mem_univ _,?_⟩
  apply Prod.ext
  · funext i
    change (if i = a then (j.val : ℤ)-1 else (q i : ℤ)) = f.1 i
    by_cases hi : i = a
    · subst i
      simp only [ite_true,j,a]
      omega
    · simp only [hi,ite_false,q,dif_neg]
      exact Int.toNat_of_nonneg (htan i hi).1
  · rfl

/-- The exact row count is a surface count. The full row edge count
has the extra edge for the incoming outer face. -/
theorem card_boxFaceIndex [NeZero S] :
    Fintype.card (BoxFaceIndex d S) = d*S^(d-1)*(S+1) := by
  rw [Fintype.card_prod,Fintype.card_sigma]
  simp only [Moments.CutVolume.card_facePort,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_cast

private theorem gridCell_mem_box (origin x : Site d) (hB : 0 < B)
    (hx : x ∈ Moments.CutVolume.cellSites origin (B*S)) :
    gridCell origin (B : ℤ) x ∈ Moments.CutVolume.cellSites (0 : Site d) S := by
  apply mem_cellSites_iff_coordinates.mpr
  intro i
  have hi := (mem_cellSites_iff_coordinates.mp hx) i
  have hB' : (0 : ℤ) < B := by exact_mod_cast hB
  have hlo : 0 ≤ x i-origin i := by omega
  have hhi : x i-origin i < (B : ℤ)*S := by push_cast at hi; omega
  simp only [Pi.zero_apply,zero_add,gridCell]
  refine ⟨Int.ediv_nonneg hlo hB'.le,(Int.ediv_lt_iff_lt_mul hB').mpr ?_⟩
  simpa only [mul_comm (B : ℤ) (S : ℤ)] using hhi

/-- A regular route never crosses an exterior face. Both of the
elementary sites of an actual crossing belong to the observation box. -/
theorem boxRouteFace_endpoints
    (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (O : V.Orientation ω core) (origin : Site d) (hB : 0 < B)
    (hbox : V.sites = Moments.CutVolume.cellSites origin (B*S))
    (e : V.Arrow ω core O) (he : e ∈ (V.directed ω core O).regularEdges)
    (i : Fin ((V.alternating ω core).length e.val)) (f : GridFace d) (σ : ℝ)
    (h : routeFace V ω core O origin (B : ℤ) e i = some (f,σ)) :
    f.1 ∈ Moments.CutVolume.cellSites (0 : Site d) S ∧
      f.1 + Port.displacement (f.2,true) ∈ Moments.CutVolume.cellSites (0 : Site d) S := by
  have hreg : ¬ (V.directed ω core O).HasTerminal e := by
    simpa only [DirectedNetwork.regularEdges,Finset.mem_filter,Finset.mem_univ,true_and] using he
  obtain ⟨x,y,hx,hy⟩ := regularRoute_cross_sites V ω core O e hreg i
  unfold routeFace at h
  dsimp only at h
  rw [hx] at hy h
  rw [hy] at h
  have hX := gridCell_mem_box origin x.1.val hB (hbox ▸ x.1.property) (S := S)
  have hY := gridCell_mem_box origin y.1.val hB (hbox ▸ y.1.property) (S := S)
  have hB' : (0 : ℤ) < B := by exact_mod_cast hB
  have heq := gridCell_actual_cross V origin (B : ℤ) hB' hy
  unfold crossingFace at h
  dsimp only at h
  split at h
  · contradiction
  · next hne =>
    have hyx := heq.resolve_left (Ne.symm hne)
    rcases hxdir : x.2 with ⟨a,b⟩
    cases b
    · simp only [hxdir, Bool.false_eq_true,ite_false] at h
      have hf : f = (gridCell origin B y.1.val,a) := (congrArg Prod.fst (Option.some.inj h)).symm
      rw [hf]
      refine ⟨hY,?_⟩
      change gridCell origin B y.1.val + Port.displacement (a,true) ∈ _
      rw [hyx,hxdir,show Port.displacement (a,false) = -Port.displacement (a,true)
        from Port.displacement_opposite (a,true),neg_add_cancel_right]
      exact hX
    · simp only [hxdir,ite_true] at h
      have hf : f = (gridCell origin B x.1.val,a) := (congrArg Prod.fst (Option.some.inj h)).symm
      rw [hf]
      refine ⟨hX,?_⟩
      change gridCell origin B x.1.val + Port.displacement (a,true) ∈ _
      rw [← hxdir,← hyx]
      exact hY

theorem boxRows_cover_actualGridFlux [NeZero S]
    (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (O : V.Orientation ω core) (origin : Site d) (hB : 0 < B)
    (hbox : V.sites = Moments.CutVolume.cellSites origin (B*S)) :
    CoversGridFlux V ω core O origin (B : ℤ)
      (Finset.univ.map (boxFaceIndex d S)) := by
  intro e he i f σ h
  have hmem := (boxRouteFace_endpoints V ω core O origin hB hbox e he i f σ h).1
  have hc := mem_cellSites_iff_coordinates.mp hmem
  apply boxFaceIndex_mem
  · have ht := hc f.2
    simp only [Pi.zero_apply,zero_add] at ht
    omega
  · intro j _
    simpa only [Pi.zero_apply,zero_add] using hc j

theorem actualGridFlux_eq_zero_outside_box
    (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (O : V.Orientation ω core) (origin : Site d) (hB : 0 < B)
    (hbox : V.sites = Moments.CutVolume.cellSites origin (B*S))
    (w : V.Arrow ω core O → ℝ) (f : GridFace d)
    (hf : f.1 ∉ Moments.CutVolume.cellSites (0 : Site d) S ∨
      f.1 + Port.displacement (f.2,true) ∉ Moments.CutVolume.cellSites (0 : Site d) S) :
    actualGridFlux V ω core O origin (B : ℤ) w f = 0 := by
  unfold actualGridFlux
  apply Finset.sum_eq_zero
  intro e he
  apply Finset.sum_eq_zero
  intro i _
  cases h : routeFace V ω core O origin (B : ℤ) e i with
  | none => rfl
  | some z =>
    rcases z with ⟨f',σ⟩
    by_cases hz : f' = f
    · subst f'
      exact (hf.elim (fun h' => h' (boxRouteFace_endpoints V ω core O origin hB hbox e he i f σ h).1)
        (fun h' => h' (boxRouteFace_endpoints V ω core O origin hB hbox e he i f σ h).2)).elim
    · simp [hz]

end
end LorentzMirror.Affine.CutVolume
