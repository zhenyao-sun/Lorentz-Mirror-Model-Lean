import LorentzMirror.Homogenization.RareRoot.AnchorPhysicalRoutes
import LorentzMirror.Homogenization.RareRoot.GroundedHarmonicEnergy

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical Sym2 BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (C : Finset (Site d))

/-- The graph of physical jumps with two retained interior ends.
A loop does not participate in a simple comparison. -/
def physicalInteriorJumpGraph : SimpleGraph (V.Interior ω C) where
  Adj x y := x ≠ y ∧ ∃ e : V.Jump ω C,
    V.activeTail ω C e = .inl x ∧ V.activeTail ω C (V.reverseJump ω C e) = .inl y
  symm := ⟨by
    intro x y
    rintro ⟨h,e,hx,hy⟩
    exact ⟨h.symm,V.reverseJump ω C e,hy,by rwa [reverseJump_reverseJump]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Physical site routes can be interpreted as routes between
the actual finite interior vertices, omitting stationary steps. -/
theorem physicalInteriorJumpGraph_reachable
    {x y : V.Interior ω C}
    (h : Relation.ReflTransGen (coreJumpSites V ω C) x.val.val y.val.val) :
    (physicalInteriorJumpGraph V ω C).Reachable x y := by
  let G := physicalInteriorJumpGraph V ω C
  have lift {z : Site d} (h : Relation.ReflTransGen (coreJumpSites V ω C) x.val.val z) :
      ∃ u : V.Interior ω C, u.val.val = z ∧ G.Reachable x u := by
    induction h with
    | refl => exact ⟨x,rfl,SimpleGraph.Reachable.refl _⟩
    | tail _ hab ih =>
      obtain ⟨old,hold,hpath⟩ := ih
      obtain ⟨e,u,v,hu,hv,heu,hev⟩ := hab
      have hsame : old = u := Subtype.ext (Subtype.ext (hold.trans heu.symm))
      subst old
      by_cases hEq : u = v
      · exact ⟨v,hev,hEq ▸ hpath⟩
      · exact ⟨v,hev,hpath.trans (show G.Adj u v from ⟨hEq,e,hu,hv⟩).reachable⟩
  obtain ⟨u,hu,hpath⟩ := lift h
  exact (Subtype.ext (Subtype.ext hu) : u = y) ▸ hpath

/-- Select a physical signed port for a dart, preserving its exact
retained endpoints. -/
noncomputable def interiorRouteJump (a : (physicalInteriorJumpGraph V ω C).Dart) : V.Jump ω C :=
  a.adj.2.choose

theorem interiorRouteJump_spec (a : (physicalInteriorJumpGraph V ω C).Dart) :
    V.activeTail ω C (interiorRouteJump V ω C a) = .inl a.fst ∧
    V.activeTail ω C (V.reverseJump ω C (interiorRouteJump V ω C a)) = .inl a.snd :=
  a.adj.2.choose_spec

/-- A simple physical route retains the full original jump labels:
its list of unoriented jumps has no repeated member, even when
parallel jumps in the ambient graph have the same endpoints. -/
theorem interiorRouteJump_labels_nodup {x y : V.Interior ω C}
    (path : (physicalInteriorJumpGraph V ω C).Walk x y) (h : path.IsPath) :
    (path.darts.map fun a =>
      s(interiorRouteJump V ω C a, V.reverseJump ω C (interiorRouteJump V ω C a))).Nodup := by
  let ends : Sym2 (V.Jump ω C) → Sym2 (V.Interior ω C ⊕ V.Terminal) :=
    Sym2.map (V.activeTail ω C)
  let label (a : (physicalInteriorJumpGraph V ω C).Dart) :=
    s(interiorRouteJump V ω C a, V.reverseJump ω C (interiorRouteJump V ω C a))
  have he (a : (physicalInteriorJumpGraph V ω C).Dart) :
      ends (label a) = Sym2.map Sum.inl a.edge := by
    change s(V.activeTail ω C (interiorRouteJump V ω C a),
      V.activeTail ω C (V.reverseJump ω C (interiorRouteJump V ω C a))) = s(.inl a.fst,.inl a.snd)
    rw [(interiorRouteJump_spec V ω C a).1,(interiorRouteJump_spec V ω C a).2]
  have he' : (path.darts.map label).map ends = path.edges.map (Sym2.map Sum.inl) := by
    rw [SimpleGraph.Walk.edges_eq_map_darts,List.map_map,List.map_map]
    exact congrArg (fun f => path.darts.map f) (funext he)
  have hnd : (path.edges.map (Sym2.map (Sum.inl : V.Interior ω C → V.Interior ω C ⊕ V.Terminal))).Nodup :=
    h.isTrail.edges_nodup.map (Sym2.map.injective Sum.inl_injective)
  exact List.Nodup.of_map ends (he'.symm ▸ hnd)

/-- The simple labelled physical comparison is finite and bounded
by the actual retained interior vertex count. -/
theorem simple_physicalInteriorJump_route {x y : V.Interior ω C}
    (h : Relation.ReflTransGen (coreJumpSites V ω C) x.val.val y.val.val) :
    ∃ path : (physicalInteriorJumpGraph V ω C).Walk x y,
      path.IsPath ∧ path.length < Fintype.card (V.Interior ω C) ∧
      (path.darts.map fun a =>
        s(interiorRouteJump V ω C a,V.reverseJump ω C (interiorRouteJump V ω C a))).Nodup := by
  obtain ⟨walk⟩ := physicalInteriorJumpGraph_reachable V ω C h
  let p := walk.toPath
  exact ⟨p.val,p.property,p.property.length_lt,interiorRouteJump_labels_nodup V ω C p.val p.property⟩

/-- The difference at the endpoints of a comparison is charged
to the physical labelled jumps on the walk. The result is valid
for complex potentials as used in the terminal mass calculation. -/
theorem interiorRouteJump_endpoint_norm_le
    (f : V.Interior ω C ⊕ V.Terminal → ℂ) {x y : V.Interior ω C}
    (p : (physicalInteriorJumpGraph V ω C).Walk x y) :
    ‖f (.inl x) - f (.inl y)‖ ≤
      (p.darts.map fun a =>
        ‖f (V.activeTail ω C (interiorRouteJump V ω C a)) -
          f (V.activeTail ω C (V.reverseJump ω C (interiorRouteJump V ω C a)))‖).sum := by
  induction p with
  | nil => simp
  | @cons u v w h tail ih =>
    let a : (physicalInteriorJumpGraph V ω C).Dart := ⟨(u,v),h⟩
    change ‖f (.inl u) - f (.inl w)‖ ≤
      ‖f (V.activeTail ω C (interiorRouteJump V ω C a)) -
        f (V.activeTail ω C (V.reverseJump ω C (interiorRouteJump V ω C a)))‖ + _
    rw [(interiorRouteJump_spec V ω C a).1,(interiorRouteJump_spec V ω C a).2]
    calc
      _ = ‖(f (.inl u) - f (.inl v)) + (f (.inl v) - f (.inl w))‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Physical jumps used by the given walk, using the paired port
labels to identify both orientations of each actual interval. -/
noncomputable def interiorRouteJumpSet {x y : V.Interior ω C}
    (p : (physicalInteriorJumpGraph V ω C).Walk x y) : Finset (Sym2 (V.Jump ω C)) :=
  (p.darts.map fun a =>
    s(interiorRouteJump V ω C a, V.reverseJump ω C (interiorRouteJump V ω C a))).toFinset

/-- The absolute drop of a complex potential across an unordered
physical jump label. -/
noncomputable def unorderedJumpNorm (f : V.Interior ω C ⊕ V.Terminal → ℂ) :
    Sym2 (V.Jump ω C) → ℝ :=
  Sym2.lift ⟨fun e e' => ‖f (V.activeTail ω C e) - f (V.activeTail ω C e')‖,
    fun _ _ => norm_sub_rev _ _⟩

/-- For a simple physical comparison each label is charged once. -/
theorem interiorRouteJump_endpoint_norm_le_sum (f : V.Interior ω C ⊕ V.Terminal → ℂ)
    {x y : V.Interior ω C} (p : (physicalInteriorJumpGraph V ω C).Walk x y) (hp : p.IsPath) :
    ‖f (.inl x) - f (.inl y)‖ ≤
      ∑ a ∈ interiorRouteJumpSet V ω C p, unorderedJumpNorm V ω C f a := by
  unfold interiorRouteJumpSet
  rw [List.sum_toFinset _ (interiorRouteJump_labels_nodup V ω C p hp),List.map_map]
  exact interiorRouteJump_endpoint_norm_le V ω C f p

/-- For an entire family of simple physical comparison routes,
Cauchy–Schwarz charges the endpoint differences to the actual
comparison-jump energy and the exact squared jump-use counts. -/
theorem interiorRouteJump_family_energy {J : Type*} (S : Finset J)
    (f : V.Interior ω C ⊕ V.Terminal → ℂ)
    (x y : J → V.Interior ω C)
    (p : ∀ j, (physicalInteriorJumpGraph V ω C).Walk (x j) (y j))
    (hp : ∀ j ∈ S, (p j).IsPath) :
    let use (j : J) := interiorRouteJumpSet V ω C (p j)
    let labels := S.biUnion use
    let N (a : Sym2 (V.Jump ω C)) := ((S.filter fun j => a ∈ use j).card : ℝ)
    (∑ j ∈ S, ‖f (.inl (x j)) - f (.inl (y j))‖) ≤
      Real.sqrt (∑ a ∈ labels, (unorderedJumpNorm V ω C f a)^2) *
        Real.sqrt (∑ a ∈ labels, (N a)^2) := by
  intro use labels N
  let drop := unorderedJumpNorm V ω C f
  have hsub (j : J) (hj : j ∈ S) : use j ⊆ labels := fun a ha =>
    Finset.mem_biUnion.mpr ⟨j,hj,ha⟩
  have hEq : (∑ j ∈ S, ∑ a ∈ use j, drop a) = ∑ a ∈ labels, drop a * N a := by
    have hsum (j : J) (hj : j ∈ S) : (∑ a ∈ use j, drop a) =
        ∑ a ∈ labels, if a ∈ use j then drop a else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter]
      exact ⟨fun ha => ⟨hsub j hj ha,ha⟩,And.right⟩
    rw [Finset.sum_congr rfl hsum,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  calc
    _ ≤ ∑ j ∈ S, ∑ a ∈ use j, drop a :=
      Finset.sum_le_sum fun j hj => interiorRouteJump_endpoint_norm_le_sum V ω C f (p j) (hp j hj)
    _ = _ := hEq
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem grounded_jump_alternatives_norm_le
    (f : V.Interior ω C ⊕ V.Terminal → ℂ) (hf : ∀ t, f (.inr t) = 0)
    (e e' : V.Jump ω C)
    (h : V.reverseJump ω C e = e' ∨
      ∃ t t' : V.Terminal, V.reverseJump ω C e = V.terminalJump ω C t ∧
        V.reverseJump ω C e' = V.terminalJump ω C t') :
    ‖f (V.activeTail ω C e) - f (V.activeTail ω C e')‖ ≤
      unorderedJumpNorm V ω C f s(e,V.reverseJump ω C e) +
        unorderedJumpNorm V ω C f s(e',V.reverseJump ω C e') := by
  change _ ≤ ‖f (V.activeTail ω C e) - f (V.activeTail ω C (V.reverseJump ω C e))‖ +
    ‖f (V.activeTail ω C e') - f (V.activeTail ω C (V.reverseJump ω C e'))‖
  rcases h with h | ⟨t,t',h,h'⟩
  · rw [h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [h,h',activeTail_terminalJump,activeTail_terminalJump,hf,hf,sub_zero,sub_zero]
    exact norm_sub_le _ _

/-- The actual interrupted axial interval is paid for by its two
labelled ends. An unbroken interval uses the original joined jump,
and a broken one uses the jumps to the nearest true cut on each side. -/
theorem axial_interval_grounded_harmonicWalk_norm_le
    (s : V.PathSigns ω) (payoff : State d → ℂ)
    (e e' : V.Jump ω C) (x : ℕ → {x : Site d // x ∈ V.sites})
    (v : Port d) (N : ℕ)
    (hstart : e.val.val = .inl (x 0,v))
    (hend : e'.val.val = .inl (x (N+1),v.opposite))
    (hnext : ∀ j ≤ N, (x (j+1)).val = (x j).val + v.displacement)
    (hinner : ∀ j < N, (x (j+1)).val ∉ C ∧ ω (x (j+1)).val = Matching.straight d) :
    let u := groundedPhysicalHarmonicWalk V ω C s payoff
    ‖u (V.activeTail ω C e) - u (V.activeTail ω C e')‖ ≤
      unorderedJumpNorm V ω C u s(e,V.reverseJump ω C e) +
        unorderedJumpNorm V ω C u s(e',V.reverseJump ω C e') := by
  intro u
  exact grounded_jump_alternatives_norm_le V ω C u (fun _ => rfl) e e'
    (V.axial_interval_jumps ω C e e' x v N hstart hend hnext hinner)

end LorentzMirror.Homogenization
