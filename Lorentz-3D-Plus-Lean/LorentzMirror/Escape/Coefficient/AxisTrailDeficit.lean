import LorentzMirror.Escape.Coefficient.TrailEars
import LorentzMirror.Escape.Coefficient.EarDeficit

open SimpleGraph

namespace LorentzMirror.Escape.Coefficient

noncomputable section

def AxisAligned (G : SimpleGraph (Site d)) : Prop :=
  ∀ u v, G.Adj u v → ∃ i : Fin d, ∀ k ≠ i, v k = u k

def walkAxis {G : SimpleGraph (Site d)} {u v : Site d} (w : G.Walk u v)
    (hG : AxisAligned G) (hd : 0 < d) (j : ℕ) : Fin d :=
  if hj : j < w.length then Classical.choose (hG _ _ (w.adj_getVert_succ hj)) else ⟨0,hd⟩

theorem walkAxis_off {G : SimpleGraph (Site d)} {u v : Site d} (w : G.Walk u v)
    (hG : AxisAligned G) (hd : 0 < d) {j : ℕ} (hj : j < w.length)
    (i : Fin d) (hi : i ≠ walkAxis w hG hd j) : w.getVert (j+1) i = w.getVert j i := by
  rw [walkAxis, dite_eq_left hj] at hi
  exact (Classical.choose_spec (hG _ _ (w.adj_getVert_succ hj))) i hi

def axesOf {G : SimpleGraph (Site d)} {u v : Site d} (w : G.Walk u v)
    (hG : AxisAligned G) (hd : 0 < d) : Finset (Fin d) :=
  (Finset.range w.length).image (walkAxis w hG hd)

def deficit (A : Finset (Site d)) : ℤ := (A.card : ℤ) + d - (coordinates A).card

theorem walk_support_visited {G : SimpleGraph (Site d)} {u v : Site d}
    (w : G.Walk u v) : w.support.toFinset = visited w.getVert w.length := by
  ext x
  rw [List.mem_toFinset, mem_visited]
  simp only [Walk.mem_support_iff_exists_getVert, and_comm]

theorem cycle_deficit_ge {G : SimpleGraph (Site d)} {u : Site d} (w : G.Walk u u)
    (hw : w.IsCycle) (hG : AxisAligned G) (hd : 0 < d) :
    ((axesOf w hG hd).card : ℤ) ≤ deficit w.support.toFinset := by
  have hn : 0 < w.length := by have := hw.three_le_length; omega
  have hi : Set.InjOn w.getVert (Finset.range w.length : Set ℕ) := by
    intro i hi j hj he
    exact hw.getVert_injOn' (show i ≤ w.length-1 by have := Finset.mem_range.mp hi; omega)
      (show j ≤ w.length-1 by have := Finset.mem_range.mp hj; omega) he
  have ha := cycle_axes_le_coincidences_add_one w.getVert (walkAxis w hG hd) w.length
    hn (by simp) hi (fun _ h => walkAxis_off w hG hd h)
  have hb := coincidence_count w.getVert (walkAxis w hG hd) w.length
    (fun _ h => walkAxis_off w hG hd h)
  rw [walk_support_visited, deficit]
  change (↑((Finset.range w.length).image (walkAxis w hG hd)).card : ℤ) ≤ _
  omega

private theorem ear_interior_eq {G : SimpleGraph (Site d)} (e : EarWalk G)
    (A : Finset (Site d)) (h₁ : e.1 ∈ A) (h₂ : e.2.1 ∈ A) :
    A ∪ e.2.2.val.support.toFinset = A ∪ earInterior e.2.2.val.getVert e.2.2.val.length := by
  classical
  let w := e.2.2.val
  ext x
  simp only [Finset.mem_union, List.mem_toFinset]
  by_cases hx : x ∈ A
  · simp [hx]
  · simp only [hx, false_or]
    constructor
    · intro h
      obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp h
      by_cases h0 : j = 0
      · subst j
        have he : e.1 = x := (Walk.getVert_zero w).symm.trans hj
        exact False.elim (hx (he ▸ h₁))
      · by_cases hf : j = w.length
        · subst j
          have he : e.2.1 = x := (Walk.getVert_length w).symm.trans hj
          exact False.elim (hx (he ▸ h₂))
        · have hh : 0 < w.length := e.2.2.property.1
          have hjl' : j ≤ w.length := hjl
          have hh' : j-1 < w.length-1 := by omega
          refine Finset.mem_image.mpr ⟨j-1, Finset.mem_range.mpr hh',?_⟩
          rwa [show j-1+1=j by omega]
    · intro h
      obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
      exact he ▸ Walk.getVert_mem_support _ _

theorem attached_ear_deficit {G : SimpleGraph (Site d)} (e : EarWalk G)
    (hG : AxisAligned G) (hd : 0 < d) (A : Finset (Site d))
    (h₁ : e.1 ∈ A) (h₂ : e.2.1 ∈ A)
    (h₃ : ∀ i, 0 < i → i < e.2.2.val.length → e.2.2.val.getVert i ∉ A) :
    deficit A + ((axesOf e.2.2.val hG hd).card : ℤ) - 1 ≤
      deficit (A ∪ e.2.2.val.support.toFinset) := by
  classical
  let w := e.2.2.val
  have hn : 0 < w.length := e.2.2.property.1
  have hi : Set.InjOn (fun j => w.getVert (j+1)) (Finset.range (w.length-1) : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have htail := e.2.2.property.2
    have hI : i < w.support.tail.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have hJ : j < w.support.tail.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have he' : w.support.tail[i] = w.support.tail[j] := by
      rw [List.getElem_tail, List.getElem_tail]
      rw [← w.getVert_eq_support_getElem (n := i+1) (by omega),
        ← w.getVert_eq_support_getElem (n := j+1) (by omega)]
      exact he
    have hinj := List.nodup_iff_injective_getElem.mp htail
    have he'' : (⟨i,hI⟩ : Fin w.support.tail.length) = ⟨j,hJ⟩ := hinj he'
    exact congrArg Fin.val he''
  have hold : Disjoint (earInterior w.getVert w.length) A := by
    refine Finset.disjoint_left.mpr ?_
    rintro x hx hxA
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hj' : j < w.length - 1 := Finset.mem_range.mp hj
    apply h₃ (j+1) (by omega) (show j+1 < w.length by omega) hxA
  have hu : w.getVert 0 ∈ A := by rw [Walk.getVert_zero]; exact h₁
  have hv : w.getVert w.length ∈ A := by rw [Walk.getVert_length]; exact h₂
  have h := ear_deficit A w.getVert (walkAxis w hG hd) hn hu hv (fun _ hj => walkAxis_off w hG hd hj) hi hold
  rw [ear_interior_eq e A h₁ h₂, deficit, deficit]
  change ((A.card : ℤ) + d - (coordinates A).card) +
    (↑((Finset.range w.length).image (walkAxis w hG hd)).card : ℤ) - 1 ≤
      (A ∪ earInterior w.getVert w.length).card + (d : ℤ) -
        (coordinates (A ∪ earInterior w.getVert w.length)).card
  omega

def addEarVertices {G : SimpleGraph (Site d)} (A : Finset (Site d)) (e : EarWalk G) :
    Finset (Site d) := A ∪ e.2.2.val.support.toFinset

theorem axesOf_ear_nonempty {G : SimpleGraph (Site d)} (e : EarWalk G)
    (hG : AxisAligned G) (hd : 0 < d) :
    (axesOf e.2.2.val hG hd).Nonempty :=
  ⟨_, Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr e.2.2.property.1,rfl⟩⟩

/-- Each ear adds a nonnegative deficit; adding an ear on more than one axis
increases the total deficit by at least one. -/
theorem AttachedEars.deficit_increase {G : SimpleGraph (Site d)} {A : Finset (Site d)}
    {es : List (EarWalk G)} (h : AttachedEars G (A : Set (Site d)) es)
    (hG : AxisAligned G) (hd : 0 < d) :
    deficit A + (es.map (fun e => ((axesOf e.2.2.val hG hd).card : ℤ) - 1)).sum ≤
      deficit (es.foldl addEarVertices A) := by
  classical
  induction es generalizing A with
  | nil => simp
  | cons e es ih =>
    cases h with
    | cons h₁ h₂ h₃ ht =>
      have ha := attached_ear_deficit e hG hd A h₁ h₂ h₃
      have ht' : AttachedEars G (addEarVertices A e : Set (Site d)) es := by
        simpa only [addEarVertices, Finset.coe_union, List.coe_toFinset, earVertices, walkVertices]
          using ht
      have hb := ih ht'
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      unfold addEarVertices at hb ⊢
      omega

/-- A deficit budget of two forces a base cycle with at least two axes to
use exactly two, and every attached ear to use exactly one. -/
theorem small_deficit_cycle_axes {G : SimpleGraph (Site d)} (c : RootedCycle G)
    (es : List (EarWalk G)) (h : AttachedEars G (cycleVertices c) es)
    (hG : AxisAligned G) (hd : 0 < d)
    (haxes : 2 ≤ (axesOf c.2.val hG hd).card)
    (hbudget : deficit (es.foldl addEarVertices c.2.val.support.toFinset) ≤ 2) :
    (axesOf c.2.val hG hd).card = 2 ∧ deficit c.2.val.support.toFinset = 2 ∧
      ∀ e ∈ es, (axesOf e.2.2.val hG hd).card = 1 := by
  classical
  have h' : AttachedEars G (c.2.val.support.toFinset : Set (Site d)) es := by
    simpa only [List.coe_toFinset, cycleVertices] using h
  have hc := cycle_deficit_ge c.2.val c.2.property hG hd
  have he := h'.deficit_increase hG hd
  let f := fun e : EarWalk G => ((axesOf e.2.2.val hG hd).card : ℤ) - 1
  have hf (e : EarWalk G) : 0 ≤ f e := by
    have he := Finset.card_pos.mpr (axesOf_ear_nonempty e hG hd)
    dsimp [f]; omega
  have hn (l : List (EarWalk G)) : 0 ≤ (l.map f).sum := by
    induction l with
    | nil => simp
    | cons e l ih => simpa using add_nonneg (hf e) ih
  have hle (l : List (EarWalk G)) (e : EarWalk G) (hem : e ∈ l) : f e ≤ (l.map f).sum := by
    induction l with
    | nil => simp at hem
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hem with rfl | hm
      · exact le_add_of_nonneg_right (hn l)
      · exact (ih hm).trans (le_add_of_nonneg_left (hf a))
  change deficit c.2.val.support.toFinset + (es.map f).sum ≤ _ at he
  have hn' := hn es
  refine ⟨by omega, by omega, ?_⟩
  intro e he'
  have hh := hle es e he'
  have hp := hf e
  change (↑(axesOf e.2.2.val hG hd).card : ℤ) - 1 ≤ (es.map f).sum at hh
  change 0 ≤ (↑(axesOf e.2.2.val hG hd).card : ℤ) - 1 at hp
  omega

end

end LorentzMirror.Escape.Coefficient
