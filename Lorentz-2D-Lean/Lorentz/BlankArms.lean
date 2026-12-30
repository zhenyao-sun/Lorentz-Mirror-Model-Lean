module

public import Lorentz.NominationCrossings

@[expose] public section

namespace Lorentz.Exposure

open Function

/-- At a blank site, an arm succeeds precisely when it ends outside the
cut instead of returning to one of the blank site's other ports. -/
def FourBlankArms (inside : Finset Vertex) (ω : Config) (x : Vertex) (hx : x ∈ inside) : Prop :=
  ∀ d : Direction,
    let arm : WireEnd inside {x} :=
      ⟨⟨x,d⟩,fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp),Or.inl hx⟩
    (arm.lastDart ω).head ∉ inside

private theorem blankArm_exits_of_unique_arrival {inside : Finset Vertex}
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (a : CutStub inside)
    {i : ℕ} (hi : i < a.exitIndex ω)
    (harr : ((successor ω)^[i] a.dart).head = x)
    (hunique : ∀ j < i, ((successor ω)^[j] a.dart).head ≠ x) :
    let arrive := (successor ω)^[i] a.dart
    let arm : WireEnd inside {x} :=
      ⟨arrive.reverse,
        by simpa only [Dart.reverse,arrive,harr] using
          (show x ∉ spliceInterior inside {x} from fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp)),
        Or.inl (by simpa only [Dart.reverse,arrive,harr] using hx)⟩
    (arm.lastDart ω).head ∉ inside := by
  classical
  intro arrive arm
  have he (j : ℕ) (hj : j ≤ i) :
      ((successor ω)^[j] arm.dart).head = ((successor ω)^[i-j] a.dart).tail := by
    change ((successor ω)^[j] (((successor ω)^[i] a.dart).reverse)).head = _
    rw [reverse_iterate_suffix ω a.dart i j hj,Dart.head_reverse]
  have hstay (j : ℕ) (hj : j < i) :
      ((successor ω)^[j] arm.dart).head ∈ spliceInterior inside {x} := by
    rw [he j hj.le,show i-j = (i-j-1)+1 by omega,iterate_succ_apply',successor_tail]
    exact Finset.mem_sdiff.mpr ⟨a.head_before_exitIndex ω (by omega),by
      simpa using hunique (i-j-1) (by omega)⟩
  have hOut : ((successor ω)^[i] arm.dart).head ∉ inside := by
    rw [he i le_rfl,Nat.sub_self,iterate_zero_apply]
    exact a.tail_outside
  by_cases h0 : arm.dart.head ∈ spliceInterior inside {x}
  · let stub : CutStub (spliceInterior inside {x}) := ⟨arm.dart,h0,arm.atStop⟩
    have h := stub.head_exitIndex ω
    have hn : stub.exitIndex ω = i := by
      apply le_antisymm
      · by_contra! hlt
        exact hOut ((Finset.mem_sdiff.mp (stub.head_before_exitIndex ω hlt)).1)
      · by_contra! hlt
        exact h (hstay _ hlt)
    have heq : arm.lastDart ω = (successor ω)^[stub.exitIndex ω] arm.dart := by
      simp only [WireEnd.lastDart,dite_eq_left h0,stub]
    rw [heq,hn]
    exact hOut
  · have hi₀ : i = 0 := by
      by_contra! hin
      exact h0 (by simpa using hstay 0 (Nat.pos_of_ne_zero hin))
    simp only [hi₀,iterate_zero_apply] at hOut
    simpa [WireEnd.lastDart,h0] using hOut

/-- Four distinct inward starts in the large cut that all arrive at a
site certify the four physical blank arms in that cut. -/
theorem fourBlankArms_of_four_terminal_starts {inside : Finset Vertex}
    (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (stub : Geometry.RectSide → CutStub inside) (hinj : Injective stub)
    (hreads : ∀ s, x ∈ (stub s).readSites ω) : FourBlankArms inside ω x hx := by
  classical
  choose i hi hu using fun s ↦ four_window_unique_arrival ω x stub hinj hreads s
  let arrive (s : Geometry.RectSide) := ((successor ω)^[i s] (stub s).dart)
  have hrecover (s : Geometry.RectSide) : recoverLocalStub inside ω (arrive s) = some (stub s) :=
    recoverLocalStub_eq ω (stub s) (hi s).1.le
  have hports : Injective fun s ↦ (arrive s).reverse.direction := by
    intro s t h
    have he : (arrive s).reverse = (arrive t).reverse :=
      Dart.ext (by simpa only [Dart.reverse] using (hi s).2.trans (hi t).2.symm) h
    have hh : arrive s = arrive t := by simpa only [Dart.reverse_reverse] using congrArg Dart.reverse he
    exact hinj (Option.some.inj ((hrecover s).symm.trans
      ((congrArg (recoverLocalStub inside ω) hh).trans (hrecover t))))
  let : Fintype Geometry.RectSide :=
    ⟨{.left,.right,.bottom,.top}, by intro s; cases s <;> simp⟩
  have hsurj : Surjective fun s ↦ (arrive s).reverse.direction :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hports,by decide⟩).2
  intro d
  obtain ⟨s,hs⟩ := hsurj d
  have hea : (arrive s).reverse = ⟨x,d⟩ := Dart.ext
    (by simpa only [Dart.reverse] using (hi s).2) hs
  have hnone (j : ℕ) (hj : j < i s) : ((successor ω)^[j] (stub s).dart).head ≠ x :=
    fun hh ↦ (Nat.ne_of_lt hj) (hu s j ⟨hj.trans (hi s).1,hh⟩)
  have out := blankArm_exits_of_unique_arrival ω x hx (stub s) (hi s).1 (hi s).2 hnone
  have eqArm (a b : WireEnd inside {x}) (h : a.dart = b.dart) : a = b :=
    WireEnd.dart_injective h
  let a : WireEnd inside {x} :=
    ⟨(arrive s).reverse,
      by rw [hea]; exact fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp),
      Or.inl (by rw [hea]; exact hx)⟩
  let b : WireEnd inside {x} :=
    ⟨⟨x,d⟩,fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp),Or.inl hx⟩
  change (b.lastDart ω).head ∉ inside
  rw [← eqArm a b hea]
  exact out

end Lorentz.Exposure
