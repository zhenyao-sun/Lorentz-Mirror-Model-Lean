module

public import Lorentz.SeedRotation
public import Lorentz.TerminalPacking

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery MeasureTheory

/-- Change only the longitudinal limits of a tilted seed. -/
def seedWithLongLimits (a : SeedData) (L R : ℝ) : SeedData := (a.1, (L,R), a.2.2)

/-- A crossing of an original seed yields a genuine terminal crossing of
every narrower longitudinal interval with unchanged transverse limits. -/
theorem seedCrossing_shorten_trace (W : Finset Vertex) (o : Point) (mesh ε : ℝ)
    (a : SeedData) (L R : ℝ) (ω : Config)
    (hu : a.1.1^2 + a.1.2^2 = 1) (hm : 0 ≤ mesh)
    (hL : a.2.1.1 ≤ L) (hR : R ≤ a.2.1.2) (hwidth : L + 2*ε + mesh < R - 2*ε)
    (src : CutStub (seedCut W o mesh ε a)) (hsrc : SeedGateCrossing o mesh ε a (src.trace ω)) :
    ∃ dst : CutStub (seedCut W o mesh ε (seedWithLongLimits a L R)),
      (dst.trace ω).Sublist (src.trace ω) ∧
      SeedGateCrossing o mesh ε (seedWithLongLimits a L R) (dst.trace ω) := by
  let b := seedWithLongLimits a L R
  let l := src.trace ω
  let X (i : ℕ) := ((successor ω)^[i] src.dart).tail
  let f (i : ℕ) := seedLong b (seedLatticePoint o mesh (X i))
  let gL := L + 2*ε
  let gR := R - 2*ε
  obtain ⟨e, last, he, hlast, hstart, hfinish⟩ := hsrc
  have he' : e = src.dart := Option.some.inj (he.symm.trans (terminal_head?_eq src ω))
  subst e
  have hlastV : last.head = X l.length := by
    have hidx : l.length - 1 < l.length := by
      dsimp [l]
      rw [CutStub.trace_length]
      omega
    have hj : l[l.length - 1] = last := by
      have ht : l.getLast? = some last := hlast
      rwa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hidx, Option.some.injEq] at ht
    rw [src.trace_getElem] at hj
    change last.head = _
    rw [← hj]
    have heq : l.length = (l.length - 1) + 1 := by omega
    calc
      _ = X ((l.length - 1) + 1) := by simp [X, iterate_succ_apply', successor_tail]
      _ = X l.length := congrArg X heq.symm
  have hfstep (i : ℕ) : f (i+1) ≤ f i + mesh := by
    simp only [f, X, iterate_succ_apply', successor_tail]
    exact seedLong_step b hu o mesh hm _
  have hf0 : f 0 ≤ gL := by
    change seedLong a (seedLatticePoint o mesh (X 0)) ≤ _
    simp only [X, iterate_zero_apply]
    exact hstart.trans (add_le_add_left hL (2*ε))
  have hfl : gR ≤ f l.length := by
    change gR ≤ seedLong a (seedLatticePoint o mesh (X l.length))
    rw [← hlastV]
    exact (sub_le_sub_right hR _).trans hfinish
  have hinc (i : ℕ) (hi : i ≤ l.length) :
      X i ∈ seedCut W o mesh ε b ↔ gL < f i ∧ f i < gR := by
    constructor
    · intro h
      obtain ⟨_, ha, hb, _, _⟩ := Finset.mem_filter.mp h
      exact ⟨ha,hb⟩
    · rintro ⟨ha,hb⟩
      have hi₀ : 0 < i := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h] at ha
        exact hf0.not_gt ha
      have hi₁ : i < l.length := by
        by_contra! h
        rw [le_antisymm hi h] at hb
        exact hfl.not_gt hb
      have hp : ((successor ω)^[i-1] src.dart).head ∈ seedCut W o mesh ε a := by
        apply src.head_before_exitIndex
        simp [l] at hi₁
        omega
      have heq : X i = ((successor ω)^[i-1] src.dart).head := by
        calc
          X i = X ((i-1)+1) := congrArg X (by omega)
          _ = _ := by simp [X, iterate_succ_apply', successor_tail]
      obtain ⟨hW, _, _, hlo, hhi⟩ := Finset.mem_filter.mp (heq.symm ▸ hp)
      exact Finset.mem_filter.mpr ⟨hW,ha,hb,hlo,hhi⟩
  obtain ⟨dst,i,j,hij,hj,htrace,_,_,hentry,_,hexit⟩ :=
    capture_projected_terminal ω src.dart l (terminal_head?_eq src ω) (src.trace_follows ω)
      (seedCut W o mesh ε b) f gL gR mesh hfstep hwidth (by linarith) hf0 hfl hinc
  refine ⟨dst, ?_, ?_⟩
  · rw [htrace]
    exact (List.take_prefix _ _).sublist.trans (List.drop_sublist _ _)
  · let k := j-i-1
    have hk : k < (dartInterval l i j).length := by rw [dartInterval_length _ hj]; omega
    let out := (dartInterval l i j)[k]
    refine ⟨(successor ω)^[i] src.dart, out, ?_, ?_, hentry, ?_⟩
    · rw [htrace]
      exact dartInterval_head?_eq ω src.dart l (terminal_head?_eq src ω) (src.trace_follows ω) hij hj
    · have hidx : (dartInterval l i j).length - 1 = k := by rw [dartInterval_length _ hj]
      rw [htrace, List.getLast?_eq_getElem?, hidx, List.getElem?_eq_getElem hk]
    · have hout : out.head = X j := by
        dsimp [out, X]
        rw [dartInterval_getElem _ hj hk,
          follows_getElem_iterate ω src.dart l (terminal_head?_eq src ω) (src.trace_follows ω),
          ← successor_tail, ← iterate_succ_apply' (successor ω) (i+k) src.dart,
          show (i+k).succ = j by dsimp [k]; omega]
      rw [hout]
      exact hexit

private theorem seedCrossing_ne_reverse {W : Finset Vertex} {o : Point} {mesh ε : ℝ}
    {a : SeedData} (ω : Config) (s t : CutStub (seedCut W o mesh ε a))
    (hstrict : a.2.1.1 + 2*ε < a.2.1.2 - 2*ε)
    (hs : SeedGateCrossing o mesh ε a (s.trace ω))
    (ht : SeedGateCrossing o mesh ε a (t.trace ω)) : s ≠ reverseStub t ω := by
  intro he
  obtain ⟨first,last,hf,hl,hstart,hfinish⟩ := hs
  obtain ⟨_,otherLast,_,hLast,_,hEnd⟩ := ht
  have h : first = otherLast.reverse := by
    rw [he, reverseStub_trace, List.head?_map, List.head?_reverse, hLast, Option.map_some] at hf
    exact (Option.some.inj hf).symm
  rw [h] at hstart
  change seedLong a (seedLatticePoint o mesh otherLast.head) ≤ _ at hstart
  exact (hEnd.trans hstart).not_gt hstrict

/-- Shortening along the long axis preserves the entire crossing-count
lower bound, with no cost in the pointwise count or its iid expectation. -/
theorem seedCrossings_card_le_shorten (W : Finset Vertex) (o : Point) (mesh ε : ℝ)
    (a : SeedData) (L R : ℝ) (ω : Config)
    (hu : a.1.1^2 + a.1.2^2 = 1) (hm : 0 ≤ mesh)
    (hL : a.2.1.1 ≤ L) (hR : R ≤ a.2.1.2) (hwidth : L + 2*ε + mesh < R - 2*ε) :
    (seedCrossings W o mesh ε a ω).card ≤
      (seedCrossings W o mesh ε (seedWithLongLimits a L R) ω).card := by
  classical
  let S := seedCrossings W o mesh ε a ω
  let T := seedCrossings W o mesh ε (seedWithLongLimits a L R) ω
  have hex (s : S) : ∃ t ∈ T, (t.trace ω).Sublist (s.val.trace ω) := by
    obtain ⟨t, hsub, ht⟩ := seedCrossing_shorten_trace W o mesh ε a L R ω hu hm hL hR hwidth s.val
      (Finset.mem_filter.mp s.property).2
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩, hsub⟩
  choose select hmem hsub using hex
  have hinj : Function.Injective select := by
    intro s t hst
    by_contra hne
    have hd := terminalSupports_disjoint ω s.val t.val (fun he ↦ hne (Subtype.ext he))
      (seedCrossing_ne_reverse ω s.val t.val (by linarith) (Finset.mem_filter.mp s.property).2
        (Finset.mem_filter.mp t.property).2)
    let d := (select s).dart
    have hmS : d ∈ (select s).trace ω := List.mem_of_mem_head? (terminal_head?_eq (select s) ω)
    have hmT : d ∈ (select t).trace ω := hst ▸ hmS
    exact Finset.disjoint_left.mp hd
      (List.mem_toFinset.mpr (List.mem_map_of_mem ((hsub s).subset hmS)))
      (List.mem_toFinset.mpr (List.mem_map_of_mem ((hsub t).subset hmT)))
  have h := Finset.card_le_card_of_injOn select (s := (Finset.univ : Finset S)) (t := T)
    (fun z _ ↦ hmem z) hinj.injOn
  simpa only [Finset.card_univ, Fintype.card_coe, S, T] using h

theorem mean_seedCrossings_le_shorten (W : Finset Vertex) (o : Point) (mesh ε : ℝ)
    (a : SeedData) (L R : ℝ) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hu : a.1.1^2 + a.1.2^2 = 1) (hm : 0 ≤ mesh)
    (hL : a.2.1.1 ≤ L) (hR : R ≤ a.2.1.2) (hwidth : L + 2*ε + mesh < R - 2*ε) :
    (∫ ω, ((seedCrossings W o mesh ε a ω).card : ℝ) ∂iidLaw q hq) ≤
      ∫ ω, ((seedCrossings W o mesh ε (seedWithLongLimits a L R) ω).card : ℝ) ∂iidLaw q hq := by
  apply integral_mono (integrable_seedCrossings _ _ _ _ _ _) (integrable_seedCrossings _ _ _ _ _ _)
  intro ω
  exact Nat.cast_le.mpr (seedCrossings_card_le_shorten W o mesh ε a L R ω hu hm hL hR hwidth)

end Lorentz.Geometry
