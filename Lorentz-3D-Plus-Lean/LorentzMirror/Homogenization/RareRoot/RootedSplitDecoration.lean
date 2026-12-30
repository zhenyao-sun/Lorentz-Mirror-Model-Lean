import LorentzMirror.Homogenization.RareRoot.RootedDecoratedVertexValues

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

variable {d b : ℕ} {ω : Environment d} {K : Set (Site d)} {root : State d}

namespace PlantedChartInput

variable (P : PlantedChartInput ω K root) (ref : Port d) (z : RootedDecorationSpace b d)

/-- The value on the actual split graph with its two physical sources. -/
noncomputable def decodedSplitValue (_P : PlantedChartInput ω K root) (ref : Port d) (z : RootedDecorationSpace b d) : K ⊕ Bool → ℂ
  | .inl x => (z.2.2 (.inl (x.val,ref)) : ℂ)
  | .inr s => (z.2.2 (.inr (plantedTerminalName root s)) : ℂ)

theorem norm_decodedSplitValue_le (v : K ⊕ Bool) :
    ‖P.decodedSplitValue ref z v‖ ≤ 2 := by
  cases v <;> exact mem_closedBall_zero_iff.mp (z.2.2 _).property

private theorem namedCore_of_owner (a : PlantedDart ω K root) (x : K)
    (hx : plantedDartOwner ω K root a = .inl x) :
    ∃ p, a.val = .inl (x.val,p) := by
  rcases a with ⟨a,ha⟩
  cases a with
  | inl a =>
    have he := congrArg Subtype.val (Sum.inl.inj hx)
    exact ⟨a.2,congrArg Sum.inl (Prod.ext he rfl)⟩
  | inr t => cases hx

private theorem namedTerminal_of_owner (a : PlantedDart ω K root) (s : Bool)
    (hs : plantedDartOwner ω K root a = .inr s) :
    a.val = .inr (plantedTerminalName root s) := by
  exact congrArg Subtype.val (mem_plantedDartSlots ω K root a (.inr s) |>.mpr hs |> Finset.mem_singleton.mp)

theorem decodedSplitValue_owner
    (hcore : ∀ (x : Site d) (p q : Port d), z.2.2 (.inl (x,p)) = z.2.2 (.inl (x,q)))
    (a : PlantedDart ω K root) :
    P.decodedSplitValue ref z (plantedDartOwner ω K root a) = (z.2.2 a.val : ℂ) := by
  cases ho : plantedDartOwner ω K root a with
  | inl x =>
    obtain ⟨p,hp⟩ := namedCore_of_owner a x ho
    rw [hp]
    exact congrArg Subtype.val (hcore x.val ref p)
  | inr s => rw [namedTerminal_of_owner a s ho]; rfl

theorem decodedSplitValue_sourceArrow_zero
    (hi : PlantedDecorationIncidence P z)
    (hcore : ∀ (x : Site d) (p q : Port d), z.2.2 (.inl (x,p)) = z.2.2 (.inl (x,q)))
    (hsource : ∀ (s : Bool) (a : State d),
      z.2.1 (rootedArrivalFlag (.inr (plantedTerminalName root s)) (.inl a)) = 1 →
        z.2.2 (.inr (plantedTerminalName root s)) = z.2.2 (.inl a))
    (e : P.Arrow) (s : Bool) (he : P.graph.tail e = .inr s) :
    P.decodedSplitValue ref z (P.graph.tail e) - P.decodedSplitValue ref z (P.graph.head e) = 0 := by
  have ht := namedTerminal_of_owner e.val s he
  obtain ⟨a,ha⟩ := P.mate_is_core e
  have hflag := (hi.2 _ _).mpr ⟨e,ht,ha⟩
  change P.decodedSplitValue ref z (plantedDartOwner ω K root e.val) -
    P.decodedSplitValue ref z (plantedDartOwner ω K root (P.mate e.val)) = 0
  rw [P.decodedSplitValue_owner ref z hcore,P.decodedSplitValue_owner ref z hcore,ht,ha]
  exact sub_eq_zero.mpr (congrArg Subtype.val (hsource _ _ hflag))

/-- The total physical split energy is bounded by the core-pair
energy of the decorated record. Both source arrows have zero drop. -/
theorem decodedSplitValue_finiteEnergy
    (hi : PlantedDecorationIncidence P z)
    (hcore : ∀ (x : Site d) (p q : Port d), z.2.2 (.inl (x,p)) = z.2.2 (.inl (x,q)))
    (hsource : ∀ (s : Bool) (a : State d),
      z.2.1 (rootedArrivalFlag (.inr (plantedTerminalName root s)) (.inl a)) = 1 →
        z.2.2 (.inr (plantedTerminalName root s)) = z.2.2 (.inl a))
    (htop : (∑' a : State d × State d, (decoratedCoreEdgeCost a z : ℝ≥0∞)) ≠ ⊤)
    (S : Finset P.Arrow) :
    (∑ e ∈ S, ‖P.decodedSplitValue ref z (P.graph.tail e) -
      P.decodedSplitValue ref z (P.graph.head e)‖^2) ≤
      (∑' a : State d × State d, (decoratedCoreEdgeCost a z : ℝ≥0∞)).toReal := by
  let u := P.decodedSplitValue ref z
  let T := S.filter fun e => ∃ a : State d, e.val.val = .inl a
  let f (e : P.Arrow) := P.arrowPortNames e
  let cost (e : P.Arrow) := ‖u (P.graph.tail e) - u (P.graph.head e)‖^2
  have hterm (e : P.Arrow) (he : e ∉ T) (hes : e ∈ S) : cost e = 0 := by
    have hx : ¬ ∃ a : State d, e.val.val = .inl a := fun ha => he (Finset.mem_filter.mpr ⟨hes,ha⟩)
    cases ht : P.graph.tail e with
    | inl x =>
      obtain ⟨p,hp⟩ := namedCore_of_owner e.val x ht
      exact (hx ⟨_,hp⟩).elim
    | inr s =>
      change ‖u (P.graph.tail e) - u (P.graph.head e)‖^2 = 0
      rw [P.decodedSplitValue_sourceArrow_zero ref z hi hcore hsource e s ht]
      simp
  have hs : (∑ e ∈ S, cost e) = ∑ e ∈ T, cost e :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun e he ht => hterm e ht he).symm
  have hdata (e : P.Arrow) (he : e ∈ T) :
      e.val.val = .inl (f e).1 ∧ (P.mate e.val).val = .inl (f e).2 := by
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨c,hc⟩ := P.mate_is_core e
    exact ⟨by simp [f,arrowPortNames,physicalDartPort,ha],
      by simp [f,arrowPortNames,physicalDartPort,hc]⟩
  have hfi : ∀ e ∈ T, ∀ e' ∈ T, f e = f e' → e = e' := fun e he e' he' hh =>
    P.arrow_named_injective ((hdata e he).1.trans ((congrArg (fun w : State d × State d =>
      (Sum.inl w.1 : PhysicalDart d)) hh).trans (hdata e' he').1.symm))
  have hcost (e : P.Arrow) (he : e ∈ T) :
      ENNReal.ofReal (cost e) = (decoratedCoreEdgeCost (f e) z : ℝ≥0∞) := by
    have hn := hdata e he
    have hflag := (hi.2 (.inl (f e).1) (.inl (f e).2)).mpr ⟨e,hn.1,hn.2⟩
    change ENNReal.ofReal (‖P.decodedSplitValue ref z (plantedDartOwner ω K root e.val) -
      P.decodedSplitValue ref z (plantedDartOwner ω K root (P.mate e.val))‖^2) = _
    rw [P.decodedSplitValue_owner ref z hcore,P.decodedSplitValue_owner ref z hcore,hn.1,hn.2,
      norm_sub_rev,Complex.sq_norm]
    unfold decoratedCoreEdgeCost
    dsimp only
    rw [ite_eq_left hflag]
    rfl
  change (∑ e ∈ S, cost e) ≤ _
  rw [hs,← ENNReal.ofReal_le_ofReal_iff]
  · rw [ENNReal.ofReal_toReal htop,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    calc
      _ = ∑ e ∈ T, (decoratedCoreEdgeCost (f e) z : ℝ≥0∞) := Finset.sum_congr rfl hcost
      _ = ∑ a ∈ T.image f, (decoratedCoreEdgeCost a z : ℝ≥0∞) := by rw [Finset.sum_image hfi]
      _ ≤ _ := ENNReal.sum_le_tsum _
  · exact ENNReal.toReal_nonneg

/-- Harmonicity in the exact planted graph with physical parallel
edges counted by their original port name. -/
theorem decodedSplitValue_harmonic
    (hi : PlantedDecorationIncidence P z)
    (hcore : ∀ (x : Site d) (p q : Port d), z.2.2 (.inl (x,p)) = z.2.2 (.inl (x,q)))
    (hsource : ∀ (s : Bool) (a : State d),
      z.2.1 (rootedArrivalFlag (.inr (plantedTerminalName root s)) (.inl a)) = 1 →
        z.2.2 (.inr (plantedTerminalName root s)) = z.2.2 (.inl a))
    (hstars : ∀ (v : State d) (S : Finset (Port d)) (head : Port d → State d),
      decoratedCoreStar v S head z →
        (∑ q ∈ S, ((z.2.2 (.inl v) : ℂ) - (z.2.2 (.inl (head q)) : ℂ))) = 0)
    (v : K ⊕ Bool) :
    ∑ e ∈ P.graph.outArrows v, (P.decodedSplitValue ref z v - P.decodedSplitValue ref z (P.graph.head e)) = 0 := by
  cases v with
  | inr s =>
    apply Finset.sum_eq_zero
    intro e he
    have ht := (P.graph.mem_outArrows _ _).mp he
    rw [← ht]
    exact P.decodedSplitValue_sourceArrow_zero ref z hi hcore hsource e s ht
  | inl x =>
    let u := P.decodedSplitValue ref z
    let T := P.graph.outArrows (.inl x)
    let S := P.walkChart.outgoing x.val
    let head (q : Port d) := physicalDartPort (P.walkChart.jumpEnd (x.val,q))
    let f (e : P.Arrow) := (physicalDartPort e.val.val).2
    have hname (e : P.Arrow) (he : e ∈ T) : e.val.val = .inl (x.val,f e) := by
      obtain ⟨p,hp⟩ := namedCore_of_owner e.val x ((P.graph.mem_outArrows _ _).mp he)
      simp [f,physicalDartPort,hp]
    have hmap : T.image f = S := by
      ext q
      constructor
      · rintro he
        obtain ⟨e,het,hq⟩ := Finset.mem_image.mp he
        rw [← hq]
        exact (P.mem_walkChart_outgoing x (f e)).mpr ⟨e,het,hname e het⟩
      · intro he
        obtain ⟨e,he,hn⟩ := (P.mem_walkChart_outgoing x q).mp he
        exact Finset.mem_image.mpr ⟨e,he,by simp [f,physicalDartPort,hn]⟩
    have hi' : ∀ e ∈ T, ∀ e' ∈ T, f e = f e' → e = e' := by
      intro e he e' he' hh
      apply P.arrow_named_injective
      change e.val.val = e'.val.val
      rw [hname e he,hname e' he',hh]
    let term (q : Port d) := (z.2.2 (.inl (x.val,ref)) : ℂ) - (z.2.2 (.inl (head q)) : ℂ)
    have hterm (e : P.Arrow) (he : e ∈ T) : u (.inl x) - u (P.graph.head e) = term (f e) := by
      obtain ⟨a,ha⟩ := P.mate_is_core e
      have hm : head (f e) = a := by
        unfold head
        rw [P.walkChart_jumpEnd e _ (hname e he),ha]
        rfl
      change _ - u (plantedDartOwner ω K root (P.mate e.val)) = _
      rw [show u (plantedDartOwner ω K root (P.mate e.val)) = (z.2.2 (P.mate e.val).val : ℂ)
        from P.decodedSplitValue_owner ref z hcore _,ha]
      simp [term,hm,u,decodedSplitValue]
    calc
      _ = ∑ e ∈ T, term (f e) := Finset.sum_congr rfl hterm
      _ = ∑ q ∈ S, term q := by rw [← hmap,Finset.sum_image hi']
      _ = _ := hstars _ _ _ (P.decoratedCoreStar_of_incidence z hi x ref)

end PlantedChartInput

end LorentzMirror.Homogenization
