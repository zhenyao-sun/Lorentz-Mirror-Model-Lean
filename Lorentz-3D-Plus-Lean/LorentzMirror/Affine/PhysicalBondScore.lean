import LorentzMirror.Affine.PhysicalGridFlux
import LorentzMirror.Moments.PathChronology

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

local notation "G" => V.directed ω core O

/-- An indexed crossing of a regular physical jump. -/
abbrev Crossing := Σ e : ↥(G).regularEdges, Fin ((V.alternating ω core).length e.val.val)

private theorem crossing_sites (z : Crossing V ω core O) :
    ∃ x y : V.PortAt, V.route ω core z.1.val.val z.2 = .inl x ∧
      V.cross (V.route ω core z.1.val.val z.2) = .inl y :=
  regularRoute_cross_sites V ω core O z.1.val
    (by simpa only [regularEdges,Finset.mem_filter,Finset.mem_univ,true_and] using z.1.property)
    z.2

noncomputable def departure (z : Crossing V ω core O) : V.PortAt :=
  (crossing_sites V ω core O z).choose

noncomputable def arrival (z : Crossing V ω core O) : V.PortAt :=
  (crossing_sites V ω core O z).choose_spec.choose

theorem route_eq_departure (z : Crossing V ω core O) :
    V.route ω core z.1.val.val z.2 = .inl (departure V ω core O z) :=
  (crossing_sites V ω core O z).choose_spec.choose_spec.1

theorem route_cross_eq_arrival (z : Crossing V ω core O) :
    V.cross (.inl (departure V ω core O z)) = .inl (arrival V ω core O z) := by
  rw [← route_eq_departure]
  exact (crossing_sites V ω core O z).choose_spec.choose_spec.2

theorem arrival_port (z : Crossing V ω core O) :
    (arrival V ω core O z).2 = (departure V ω core O z).2.opposite := by
  have h := route_cross_eq_arrival V ω core O z
  by_cases ht : V.IsTerminated (departure V ω core O z)
  · simp [Moments.CutVolume.cross,ht] at h
  · simp only [Moments.CutVolume.cross,dite_eq_right ht,Sum.inl.injEq] at h
    exact (congrArg Prod.snd h).symm

private theorem eq_of_departure_eq (z q : Crossing V ω core O)
    (h : departure V ω core O z = departure V ω core O q) : z = q := by
  have hh : V.route ω core z.1.val.val z.2 = V.route ω core q.1.val.val q.2 := by
    rw [route_eq_departure,route_eq_departure,h]
  have he : z.1.val.val = q.1.val.val := (V.alternating ω core).route_departure_unique z.2.isLt q.2.isLt
    (Subtype.ext hh)
  have he₁ : z.1 = q.1 := Subtype.ext (Subtype.ext he)
  rcases z with ⟨e,i⟩
  rcases q with ⟨f,j⟩
  dsimp only at he₁
  subst f
  have hidx := (V.alternating ω core).route_index_unique e.val.val i.isLt j.isLt (Subtype.ext hh)
  exact congrArg (Sigma.mk e) (Fin.ext hidx)

private theorem departure_ne_arrival (z q : Crossing V ω core O) :
    departure V ω core O z ≠ arrival V ω core O q := by
  intro h
  let A := V.alternating ω core
  let j := A.length q.1.val.val - (q.2.val + 1)
  have hq : q.2.val < A.length q.1.val.val := q.2.isLt
  have hj : j < A.length (A.opposite q.1.val.val) := by rw [A.length_opposite]; dsimp [j]; omega
  have he : A.step^[z.2.val] z.1.val.val.val =
      A.step^[j] (A.opposite q.1.val.val).val := by
    rw [← A.cross_on_route _ (show q.2.val + 1 + j = A.length q.1.val.val by dsimp [j]; omega)]
    apply Subtype.ext
    change V.route ω core z.1.val.val z.2 = V.cross (V.route ω core q.1.val.val q.2)
    rw [route_eq_departure,route_eq_departure,route_cross_eq_arrival,h]
  have hrev : z.1.val.val = V.reverseJump ω core q.1.val.val :=
    A.route_departure_unique z.2.isLt hj he
  have hz := z.1.val.property
  rw [hrev,O.reverse_forward,q.1.val.property] at hz
  contradiction

/-- The positive port of the underlying undirected bond. -/
noncomputable def positiveBond (z : Crossing V ω core O) : V.PortAt :=
  if (departure V ω core O z).2.2 then departure V ω core O z else arrival V ω core O z

theorem positiveBond_positive (z : Crossing V ω core O) :
    (positiveBond V ω core O z).2.2 = true := by
  unfold positiveBond
  split
  · assumption
  · rename_i h
    rw [arrival_port]
    simp [Port.opposite,Bool.eq_false_iff.mpr h]

/-- The regular oriented routes use each physical bond at most once.
Both possible directions are considered before counting the positive
port. Distinct routes cannot use the same bond in reverse directions
since the global orientation chooses only one of those routes. -/
theorem positiveBond_injective : Function.Injective (positiveBond V ω core O) := by
  intro z q h
  unfold positiveBond at h
  split at h <;> split at h
  · exact eq_of_departure_eq V ω core O z q h
  · exact (departure_ne_arrival V ω core O z q h).elim
  · exact (departure_ne_arrival V ω core O q z h.symm).elim
  · apply eq_of_departure_eq V ω core O z q
    apply Sum.inl.inj
    apply V.cross_involutive.injective
    rw [route_cross_eq_arrival,route_cross_eq_arrival,h]

/-- The geometric face of a positive bond, independent of the cut,
matching and orientation. -/
noncomputable def bondFace (origin : Site d) (B : ℤ) (x : V.PortAt) :
    Option (GridFace d) :=
  if gridCell origin B x.1.val = gridCell origin B x.neighbor then none
    else some (gridCell origin B x.1.val,x.2.1)

noncomputable def crossingSign (z : Crossing V ω core O) : ℝ :=
  if (departure V ω core O z).2.2 then 1 else -1

private theorem cross_site_eq_neighbor {x y : V.PortAt}
    (h : V.cross (.inl x) = .inl y) : y.1.val = x.neighbor := by
  by_cases ht : V.IsTerminated x
  · simp [Moments.CutVolume.cross,ht] at h
  · simp only [Moments.CutVolume.cross,dite_eq_right ht,Sum.inl.injEq] at h
    exact (congrArg (fun z : V.PortAt => z.1.val) h).symm

theorem routeFace_eq_bondFace (origin : Site d) (B : ℤ) (z : Crossing V ω core O) :
    routeFace V ω core O origin B z.1.val z.2 =
      (bondFace V origin B (positiveBond V ω core O z)).map
        (fun f => (f,crossingSign V ω core O z)) := by
  unfold routeFace
  dsimp only
  rw [route_eq_departure,route_cross_eq_arrival]
  let x := departure V ω core O z
  let y := arrival V ω core O z
  change crossingFace V origin B x y = (bondFace V origin B (positiveBond V ω core O z)).map _
  have hc : V.cross (.inl x) = .inl y := route_cross_eq_arrival V ω core O z
  have hr : V.cross (.inl y) = .inl x := by rw [← hc,V.cross_involutive]
  have hn := cross_site_eq_neighbor V hc
  have hn' := cross_site_eq_neighbor V hr
  have ha : y.2.1 = x.2.1 := by
    rw [show y.2 = x.2.opposite from arrival_port V ω core O z]
    rfl
  have hg : (departure V ω core O z).2.2 = x.2.2 := rfl
  by_cases hd : x.2.2 = true
  · unfold positiveBond crossingSign
    rw [hg,hd,if_pos rfl,if_pos rfl]
    change crossingFace V origin B x y = (bondFace V origin B x).map (fun f => (f,1))
    simp only [bondFace,crossingFace,← hn,hd,ite_true]
    split <;> rfl
  · have hx : x.2.2 = false := Bool.eq_false_iff.mpr hd
    unfold positiveBond crossingSign
    rw [hg,hx,if_neg Bool.false_ne_true,if_neg Bool.false_ne_true]
    change crossingFace V origin B x y =
      (bondFace V origin B y).map (fun f => (f,-1))
    simp only [bondFace,crossingFace,← hn',hx,Bool.false_eq_true,ite_false,ha]
    by_cases he : gridCell origin B x.1.val = gridCell origin B y.1.val
    · simp [he]
    · simp [he,Ne.symm he]

/-- Score on a single physical positive bond. Inactive, cut and terminal
routes contribute zero. A regular route contributes its actual affine
flux amplitude with its orientation at this bond. -/
noncomputable def bondScore (w : V.Arrow ω core O → ℝ) (x : V.PortAt) : ℝ :=
  ∑ z : Crossing V ω core O,
    if positiveBond V ω core O z = x then crossingSign V ω core O z * w z.1.val else 0

theorem bondScore_of_crossing (w : V.Arrow ω core O → ℝ) (z : Crossing V ω core O) :
    bondScore V ω core O w (positiveBond V ω core O z) =
      crossingSign V ω core O z * w z.1.val := by
  unfold bondScore
  simp_rw [(positiveBond_injective V ω core O).eq_iff]
  rw [Finset.sum_ite_eq' Finset.univ z,if_pos (Finset.mem_univ _)]

noncomputable def faceBonds (origin : Site d) (B : ℤ) (f : GridFace d) : Finset V.PortAt :=
  Finset.univ.filter fun x => x.2.2 = true ∧ bondFace V origin B x = some f

/-- A deterministic set of geometric bonds indexes the flux. In
particular the sampling domain does not depend on which paths survive
or on which direction a surviving path has. -/
theorem actualGridFlux_eq_sum_bondScore (origin : Site d) (B : ℤ)
    (w : V.Arrow ω core O → ℝ) (f : GridFace d) :
    actualGridFlux V ω core O origin B w f =
      ∑ x ∈ faceBonds V origin B f, bondScore V ω core O w x := by
  unfold bondScore
  rw [Finset.sum_comm, Fintype.sum_sigma]
  unfold actualGridFlux
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  let z : Crossing V ω core O := ⟨e,i⟩
  have hz : routeFace V ω core O origin B e.val i =
      (bondFace V origin B (positiveBond V ω core O z)).map
        (fun g => (g,crossingSign V ω core O z)) :=
    routeFace_eq_bondFace V ω core O origin B z
  rw [hz]
  change _ = ∑ x ∈ faceBonds V origin B f, if positiveBond V ω core O z = x then
    crossingSign V ω core O z * w e.val else 0
  rw [Finset.sum_ite_eq]
  have hm : positiveBond V ω core O z ∈ faceBonds V origin B f ↔
      bondFace V origin B (positiveBond V ω core O z) = some f := by
    simp [faceBonds,positiveBond_positive]
  rw [if_congr hm rfl rfl]
  cases h : bondFace V origin B (positiveBond V ω core O z) <;> simp [h,z]

end LorentzMirror.Affine.CutVolume
