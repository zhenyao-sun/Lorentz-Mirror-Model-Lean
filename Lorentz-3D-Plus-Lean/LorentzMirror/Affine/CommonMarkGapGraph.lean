import LorentzMirror.Affine.StageWitnessDepth
import LorentzMirror.Affine.FaceExteriorCount

open scoped Classical BigOperators

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- The same graph is used for every face-pair registry on the sample.
It has one possible neighbor on each coordinate ray. -/
def markGapGraph (V : CutVolume d) (field : Site d → Bool) : SimpleGraph (VolumeSite V) where
  Adj x y := ∃ v : Port d, MarkGap field x.val y.val v
  symm := ⟨fun _ _ ⟨v,h⟩ => ⟨v.opposite,h.reverse⟩⟩
  loopless := ⟨fun _ ⟨_,h⟩ => h.ne rfl⟩

noncomputable def markGapNeighbors (V : CutVolume d) (field : Site d → Bool)
    (x : VolumeSite V) : Finset (VolumeSite V) :=
  Finset.univ.filter fun y => (markGapGraph V field).Adj x y

theorem markGapNeighbors_card (V : CutVolume d) (field : Site d → Bool) (x : VolumeSite V) :
    (markGapNeighbors V field x).card ≤ 2*d := by
  let D := markGapNeighbors V field x
  have h (y : D) : ∃ v, MarkGap field x.val y.val.val v := (Finset.mem_filter.mp y.property).2
  choose direction hd using h
  have hi : Function.Injective direction := by
    intro y z he
    apply Subtype.ext
    apply Subtype.ext
    exact (hd y).endpoint_unique (he.symm ▸ hd z)
  have hc := Fintype.card_le_of_injective _ hi
  simpa [D,Port,Fintype.card_prod,Nat.mul_comm] using hc

noncomputable def markGapBall (V : CutVolume d) (field : Site d → Bool) (x : VolumeSite V) :
    ℕ → Finset (VolumeSite V)
  | 0 => {x}
  | k+1 => (markGapBall V field x k).biUnion fun y => insert y (markGapNeighbors V field y)

theorem markGapBall_card (V : CutVolume d) (field : Site d → Bool) (x : VolumeSite V) (k : ℕ) :
    (markGapBall V field x k).card ≤ (2*d+1)^k := by
  induction k with
  | zero => simp [markGapBall]
  | succ k ih =>
    let B := markGapBall V field x k
    let step := fun y => insert y (markGapNeighbors V field y)
    change (B.biUnion step).card ≤ _
    calc
      _ ≤ ∑ y ∈ B, (step y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ B, (2*d+1) := Finset.sum_le_sum fun y _ =>
        (Finset.card_insert_le y _).trans (Nat.add_le_add_right (markGapNeighbors_card V field y) 1)
      _ = B.card * (2*d+1) := by rw [Finset.sum_const,nsmul_eq_mul]; rfl
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

theorem markGapBall_mono (V : CutVolume d) (field : Site d → Bool) (x : VolumeSite V) :
    Monotone (markGapBall V field x) := by
  apply monotone_nat_of_le_succ
  intro n y hy
  exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_insert_self _ _⟩

theorem markGapBall_walk (V : CutVolume d) (field : Site d → Bool) {x y : VolumeSite V}
    (w : (markGapGraph V field).Walk x y) :
    y ∈ markGapBall V field x w.length := by
  induction w using SimpleGraph.Walk.concatRec with
  | Hnil => exact Finset.mem_singleton_self _
  | Hconcat w h ih =>
    rw [SimpleGraph.Walk.length_concat]
    exact Finset.mem_biUnion.mpr ⟨_,ih,Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

/-- Charge face roots to the axis line of any reached half-root.
This does not require the chosen root site to be fixed across reports. -/
def GapReaches (V : CutVolume d) (field : Site d → Bool) (axis : Fin d)
    (k : ℕ) (lo : Site d) (x : VolumeSite V) : Prop :=
  ∃ y ∈ markGapBall V field x k, lo ∈ axisLine axis y.val

theorem gapReaches_fiber_card {R : Type*} [Fintype R] [DecidableEq R]
    (V : CutVolume d) (field : Site d → Bool) (axis : Fin d) (plane : ℤ)
    (root : R → Site d) (hinj : Function.Injective root) (hplane : ∀ r, root r axis = plane)
    (x : VolumeSite V) (k : ℕ) :
    (Finset.univ.filter (fun r => GapReaches V field axis k (root r) x)).card ≤ (2*d+1)^k := by
  let R' := Finset.univ.filter (fun r => GapReaches V field axis k (root r) x)
  have h (r : R') : ∃ y : markGapBall V field x k, root r.val ∈ axisLine axis y.val.val := by
    obtain ⟨a,ha,he⟩ := (Finset.mem_filter.mp r.property).2
    exact ⟨⟨a,ha⟩,he⟩
  choose take ht using h
  have hi : Function.Injective take := by
    intro r t he
    apply Subtype.ext
    apply hinj
    apply faceBond_unique (hplane r.val) (hplane t.val) (ht r)
    exact he.symm ▸ ht t
  have hb := Fintype.card_le_of_injective take hi
  rw [Fintype.card_coe,Fintype.card_coe] at hb
  exact hb.trans (markGapBall_card V field x k)

/-- A particular pair may choose its own erased window. Its selected
route still contributes two incidences with the same full physical path
label in the common retained network. -/
def AdaptiveGapLink (V : CutVolume d) (ω : Environment d) (field : Site d → Bool) (core region : Finset (Site d))
    (axis : Fin d) (k : ℕ) (lo₁ lo₂ : Site d) : Prop :=
  ∃ (erased : Finset (Site d)) (x y : V.PortAt),
    ErasedRoute V ω erased x y ∧
    x.1.val ∈ core ∧ y.1.val ∈ core ∧ V.Active ω (.inl x) ∧
    x.1.val ∈ region ∧ y.1.val ∈ region ∧
    GapReaches V field axis k lo₁ x.1 ∧ GapReaches V field axis k lo₂ y.1

theorem adaptiveGapLink_card {R : Type*} [Fintype R] [DecidableEq R]
    (V : CutVolume d) (ω : Environment d) (field : Site d → Bool) (core region : Finset (Site d))
    (axis : Fin d) (plane : ℤ) (k : ℕ) (root : R → Site d)
    (hinj : Function.Injective root) (hplane : ∀ r, root r axis = plane) :
    letI := Classical.propDecidable
    let J := selectedFaceJumps (V := V) (ω := ω) (core := core) region
    let path := fun j : J => Affine.CutVolume.fullPathLabel V ω core j.val
    (((Finset.univ : Finset R) ×ˢ Finset.univ).filter fun rt =>
      AdaptiveGapLink V ω field core region axis k (root rt.1) (root rt.2)).card ≤
      ((2*d+1)^k)^2 *
        (((Finset.univ : Finset J) ×ˢ Finset.univ).filter fun jk => path jk.1 = path jk.2).card := by
  intro J path
  let touches (r : R) (j : J) := ∃ x : V.PortAt, j.val.val.val = .inl x ∧
    GapReaches V field axis k (root r) x.1
  have hsub : (((Finset.univ : Finset R) ×ˢ Finset.univ).filter fun rt =>
    AdaptiveGapLink V ω field core region axis k (root rt.1) (root rt.2)) ⊆ linkedRootPairs path touches := by
    intro rt h
    obtain ⟨erased,x,y,he,hx,hy,ha,hrx,hry,hlo₁,hlo₂⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨j,l,hj,hl,hpath⟩ := erased_route_core_jump_witness he hx hy ha
    have hjr : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hj,hrx⟩
    have hlr : l ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hl,hry⟩
    simp only [linkedRootPairs,Finset.mem_filter]
    exact ⟨(Finset.mem_filter.mp h).1,
      ⟨⟨j,hjr⟩,⟨l,hlr⟩,hpath,⟨x,hj,hlo₁⟩,⟨y,hl,hlo₂⟩⟩⟩
  have hf (j : J) : (rootFiber touches j).card ≤ (2*d+1)^k := by
    cases h : j.val.val.val with
    | inr t => simp [rootFiber,touches,h]
    | inl x =>
      have he (r : R) : touches r j ↔ GapReaches V field axis k (root r) x.1 := by
        constructor
        · rintro ⟨y,hy,hr⟩
          have he : x = y := Sum.inl.inj (h.symm.trans hy)
          exact he.symm ▸ hr
        · exact fun hr => ⟨x,h,hr⟩
      simpa only [rootFiber,he] using gapReaches_fiber_card V field axis plane root hinj hplane x.1 k
  apply (Finset.card_le_card hsub).trans
  have he := linkedRootPairs_card_le path touches ((2*d+1)^k) hf
  convert he using 2
  congr 1
  ext jk
  simp [path]

end LorentzMirror.Affine.Raw
