import LorentzMirror.Escape.Retention.ClippedTripleGeometry
import LorentzMirror.Escape.Retention.ClippedProbeBatchOneStage

namespace LorentzMirror.Retention.ClippedUnionExterior

open LorentzMirror.Moments.CutVolume ClippedProbeScale
open scoped Classical

variable {I : Type*} [Fintype I] {d : ℕ}
variable (ambientLo origin : Site d) (ambientWidth B : ℕ) (cell : I → Site d)

local notation "Wclip" => (fun j => clippedTripleWidth ambientLo origin ambientWidth B (cell j))
local notation "Lclip" => (fun j => clippedTripleLower ambientLo origin B (cell j))
local notation "Pchart" => (fun (_ : I) (_ : Fin d) => true)
local notation "ambient" => (cellSites ambientLo ambientWidth)

/-- Disjoint actual clipped triples are a single injectively indexed
physical union. -/
theorem triple_batchPhysical_injective
    (hdis : Pairwise fun j l => Disjoint
      (clippedTripleCell ambient origin B (cell j)) (clippedTripleCell ambient origin B (cell l))) :
    Function.Injective (batchPhysical (width := Wclip) (lower := Lclip) (positive := Pchart)) := by
  intro a b h
  rcases a with ⟨j,x⟩
  rcases b with ⟨l,y⟩
  change clippedSite (Lclip j) (Pchart j) x = clippedSite (Lclip l) (Pchart l) y at h
  have he : j = l := by
    by_contra hn
    have hx : clippedSite (Lclip j) (Pchart j) x ∈ clippedTripleCell ambient origin B (cell j) := by
      change _ ∈ (clippedTripleCell ambient origin B (cell j) : Set (Site d))
      rw [← clippedTriple_chart_range]
      exact ⟨x,rfl⟩
    have hy : clippedSite (Lclip l) (Pchart l) y ∈ clippedTripleCell ambient origin B (cell l) := by
      change _ ∈ (clippedTripleCell ambient origin B (cell l) : Set (Site d))
      rw [← clippedTriple_chart_range]
      exact ⟨y,rfl⟩
    exact Finset.disjoint_left.mp (hdis hn) hx (h.symm ▸ hy)
  subst l
  exact congrArg (Sigma.mk j) (clippedSite_injective _ _ h)

theorem triple_union_subset_ambient :
    clippedUnionPhysicalInterior (width := Wclip) Lclip Pchart ⊆ (ambient : Set (Site d)) := by
  rintro x ⟨⟨j,t⟩,rfl⟩
  have hx : clippedSite (Lclip j) (Pchart j) t ∈ (clippedTripleCell ambient origin B (cell j) : Set (Site d)) := by
    rw [← clippedTriple_chart_range]
    exact ⟨t,rfl⟩
  exact (Finset.mem_inter.mp hx).2

/-- The actual clipped chart has a unique representation of every
point in the elementary witness cell. -/
theorem triple_central_cell_subset
    (hcell : ∀ j, cellSites (fun i => origin i+(B:ℤ)*cell j i) B ⊆ ambient)
    (j : I) :
    (cellSites (fun i => origin i+(B:ℤ)*cell j i) B : Set (Site d)) ⊆
      Set.range (clippedSite (width := Wclip j) (Lclip j) (Pchart j)) := by
  intro x hx
  rw [clippedTriple_chart_range]
  have hx' := mem_cellSites_iff_coordinates.mp hx
  refine Finset.mem_inter.mpr ⟨mem_cellSites_iff_coordinates.mpr ?_,hcell j hx⟩
  intro i
  have hh := hx' i
  push_cast
  constructor <;> nlinarith only [hh.1,hh.2,Nat.cast_nonneg (α := ℤ) B]

/-- Any live departure of the fixed exterior lies on an original,
unclipped face. A departure at a newly clipped outer face kills. -/
theorem triple_liveLink_original_face
    (ω : Environment d)
    (hgeom : Function.Injective (batchPhysical (width := Wclip) (lower := Lclip) (positive := Pchart)))
    {a y : FlightVelocity Wclip}
    (hl : (fromPhysicalExterior Lclip Pchart ω (ambient : Set (Site d)) hgeom).link a = some y) :
    ∃ i, unionPhysicalSite (lower := Lclip) (positive := Pchart) a.1 i =
      origin i+(B:ℤ)*(cell a.1.1 i-1) ∨
      unionPhysicalSite (lower := Lclip) (positive := Pchart) a.1 i =
        origin i+(B:ℤ)*(cell a.1.1 i-1)+3*(B:ℤ)-1 := by
  obtain ⟨ha,_,_,n,hn,_,hkeep⟩ :=
    (fromPhysicalExterior_link_iff Lclip Pchart ω (ambient : Set (Site d)) hgeom a y).mp hl
  have hnext : (stateAt ω (boundaryPhysicalState Lclip Pchart a) 1).1 ∈ ambient := by
    rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hn.1) with he | he
    · have he' : (1:ℕ) = n := he
      rw [he']
      exact triple_union_subset_ambient ambientLo origin ambientWidth B cell hn.2.1
    · exact hkeep 1 (by decide) he
  obtain ⟨⟨j,x⟩,i,s⟩ := a
  let X := clippedSite (Lclip j) (Pchart j) x
  let lo := Lclip j
  let hi := clippedTripleUpper ambientLo origin ambientWidth B (cell j)
  change ClippedBoundary (Lclip j) (Pchart j) (x,(i,s)) at ha
  have hb := boundary_forces_index (width := Wclip) (lower := Lclip) (positive := Pchart) j x (i,s) ha
  have hx : X ∈ clippedTripleCell ambient origin B (cell j) := by
    change X ∈ (clippedTripleCell ambient origin B (cell j) : Set (Site d))
    rw [← clippedTriple_chart_range]
    exact ⟨x,rfl⟩
  have hpos := (mem_cellSites_iff_coordinates.mp (Finset.mem_inter.mp hx).1) i
  have hspan : ((Wclip j i):ℤ) = hi i-lo i := by
    change (((hi i-lo i).toNat:ℕ):ℤ) = _
    have hxi := (x i).isLt
    change (x i).val < (hi i-lo i).toNat at hxi
    omega
  have hnext' := (mem_cellSites_iff_coordinates.mp hnext) i
  refine ⟨i,?_⟩
  change X i = origin i+(B:ℤ)*(cell j i-1) ∨
    X i = origin i+(B:ℤ)*(cell j i-1)+3*(B:ℤ)-1
  cases s
  · left
    change (x i).val = 0 at hb
    change lo i+(x i).val = _
    rw [hb,Nat.cast_zero,add_zero]
    simp only [boundaryPhysicalState,stateAt_succ,stateAt_zero,step,clippedPort,if_true,Pi.add_apply,Port.displacement,↓reduceIte] at hnext'
    change ambientLo i ≤ X i + (-1) ∧ _ at hnext'
    have hXi : X i = lo i := by change lo i+(x i).val = _; simp [hb]
    have hn' : ambientLo i < lo i := by linarith only [hXi,hnext'.1]
    unfold lo clippedTripleLower at *
    rcases max_cases (ambientLo i) (origin i+(B:ℤ)*(cell j i-1)) with he | he
    · linarith only [he.1,hn']
    · exact he.1
  · right
    change (x i).val+1 = Wclip j i at hb
    have hX : X i+1 = hi i := by
      change lo i+(x i).val+1 = _
      have hh : ((x i).val:ℤ)+1 = Wclip j i := by exact_mod_cast hb
      linarith only [hspan,hh]
    simp only [boundaryPhysicalState,stateAt_succ,stateAt_zero,step,clippedPort,if_true,Pi.add_apply,Port.displacement,↓reduceIte] at hnext'
    change _ ∧ X i+1 < ambientLo i+(ambientWidth:ℤ) at hnext'
    have hlt : hi i < ambientLo i+(ambientWidth:ℤ) := by linarith only [hX,hnext'.2]
    have he : hi i = origin i+(B:ℤ)*(cell j i+2) := by
      dsimp [hi,clippedTripleUpper] at hlt ⊢
      rcases min_cases (ambientLo i+(ambientWidth:ℤ)) (origin i+(B:ℤ)*(cell j i+2)) with h | h
      · linarith only [h.1,hlt]
      · exact h.1
    nlinarith only [he,hX]


/-- The clipped triples, geometrically prescribed starting planes and
actual killing rows supply the literal simultaneous-probe geometry. -/
noncomputable def actualTripleBatchGeometry [Nonempty I] {k : ℕ} {p κ : ℝ}
    (ω : Environment d) (hB : 0 < B) (hbox : B = box p)
    (hcell : ∀ j, cellSites (fun i => origin i+(B:ℤ)*cell j i) B ⊆ ambient)
    (hgeom : Function.Injective (batchPhysical (width := Wclip) (lower := Lclip) (positive := Pchart)))
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (offset : I → Site d)
    (hplanes : ∀ j (u : Fin (box p) × Fin (box p)),
      probePlaneStart (axis j) (offset j) u ∈ cellSites (fun i => origin i+(B:ℤ)*cell j i) B)
    (arms : (fromPhysicalExterior Lclip Pchart ω (ambient : Set (Site d)) hgeom).exteriorLinks.UnionArmedRows)
    (hcount : ∀ j, κ*(box p:ℝ)^(d-1)/((box p:ℝ)*p) ≤ (arms.rows j).card) :
    (fromPhysicalExterior Lclip Pchart ω (ambient : Set (Site d)) hgeom).BatchGeometry k p κ := by
  classical
  let faceOrigin (j : I) : Site d := fun i => origin i+(B:ℤ)*(cell j i-1)
  have hx (j : I) (u : Fin (box p) × Fin (box p)) :
      probePlaneStart (axis j) (offset j) u ∈ Set.range (clippedSite (width := Wclip j) (Lclip j) (Pchart j)) :=
    triple_central_cell_subset ambientLo origin ambientWidth B cell hcell j (hplanes j u)
  let start (j : I) (u : Fin (box p) × Fin (box p)) : FlightVelocity Wclip :=
    (⟨j,(hx j u).choose⟩,(axis j (.inr true),true))
  refine { origin := faceOrigin
           face := ?_
           injective := hgeom
           noSelf := fromPhysicalExterior_no_self Lclip Pchart ω (ambient : Set (Site d)) hgeom
           reverse := fromPhysicalExterior_link_symm Lclip Pchart ω (ambient : Set (Site d)) hgeom
           chart := fun _ _ => rfl
           widthLower := ?_
           widthUpper := ?_
           axis := axis
           velocity := fun j => (axis j (.inr true),true)
           offset := offset
           start := start
           envelope := ?_
           site := fun j u => (hx j u).choose_spec
           port := fun _ _ => rfl
           normal := fun _ => rfl
           arms := arms
           armCount := hcount }
  · intro a y hl
    simpa only [faceOrigin,← hbox] using
      triple_liveLink_original_face ambientLo origin ambientWidth B cell ω hgeom hl
  · intro j i
    rw [← hbox]
    exact (Nat.succ_le_of_lt (Nat.div_lt_self hB (by decide))).trans
      (clippedTripleWidth_bounds ambientLo origin (cell j) ambientWidth B (hcell j) hB i).1
  · intro j i
    rw [← hbox]
    exact (clippedTripleWidth_bounds ambientLo origin (cell j) ambientWidth B (hcell j) hB i).2
  · intro j u
    refine ⟨rfl,?_⟩
    intro i
    have he := congrFun (hx j u).choose_spec i
    have hs := (mem_cellSites_iff_coordinates.mp (hplanes j u)) i
    change faceOrigin j i+(box p:ℤ)-0 ≤ (clippedSite (Lclip j) (Pchart j) ((hx j u).choose)) i ∧
      (clippedSite (Lclip j) (Pchart j) ((hx j u).choose)) i ≤ faceOrigin j i+2*(box p:ℤ)-1+0
    have hcast : ((box p:ℕ):ℤ) = B := by exact_mod_cast hbox.symm
    rw [he,hcast]
    dsimp [faceOrigin]
    have heq : origin i+(B:ℤ)*(cell j i-1)+(B:ℤ) = origin i+(B:ℤ)*cell j i := by ring
    constructor <;> nlinarith only [hs.1,hs.2,heq,Int.add_one_le_iff.mpr hs.2]


end LorentzMirror.Retention.ClippedUnionExterior
