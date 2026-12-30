import LorentzMirror.Affine.ExteriorChain
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {V : CutVolume d} {ω : Environment d} {erased : Finset (Site d)}

/-- Interior routes use registered ports at both ends. A dangling exterior
port is therefore excluded even when its return has both sites inside. -/
def interiorGraph (V : CutVolume d) (ω : Environment d) (erased : Finset (Site d))
    (registered : V.PortAt → Prop) : SimpleGraph (VolumeSite V) where
  Adj x y := x ≠ y ∧ ∃ a b, registered (x, a) ∧ registered (y, b) ∧
    ErasedRoute V ω erased (x, a) (y, b)
  symm := ⟨by
    rintro x y ⟨hne, a, b, ha, hb, hroute⟩
    exact ⟨Ne.symm hne, b, a, hb, ha, hroute.reverse V⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem ErasedRoute.port_ne {a b : V.PortAt} (h : ErasedRoute V ω erased a b) : a ≠ b := by
  rintro rfl
  obtain ⟨e, hs, ht⟩ := h
  have he : (Affine.CutVolume.erasedAlternating V ω erased).opposite e = e :=
    Subtype.ext (ht.trans hs.symm)
  apply (Affine.CutVolume.erasedAlternating V ω erased).opposite_ne _ e he
  exact V.cross_ne

noncomputable def pathFromWalk {registered : V.PortAt → Prop} {x y : VolumeSite V} {a b : Port d}
    (w : (interiorGraph V ω erased registered).Walk x y) (hw : w.IsPath)
    (ha : ¬registered (x, a)) (hb : ¬registered (y, b))
    (hexterior : ErasedRoute V ω erased (y, b) (x, a)) :
    {P : ErasedTreePath V ω erased w.length //
      (P.sites 0, P.enter 0) = (x, a) ∧
      (P.sites (Fin.last w.length), P.leave (Fin.last w.length)) = (y, b)} := by
  classical
  let site (i : Fin (w.length + 1)) := w.getVert i.val
  have hsite : Function.Injective site := by
    have hi := w.isPath_iff_injective_get_support.mp hw
    intro i j hij
    apply Fin.ext
    have hh (a : Fin (w.length + 1)) : w.support.get (Fin.cast (by simp) a) = site a :=
      (w.getVert_eq_support_getElem (by have := a.isLt; omega)).symm
    have he := hi ((hh i).trans (hij.trans (hh j).symm))
    exact congrArg (fun v : Fin w.support.length => v.val) he
  have he (i : Fin w.length) : ∃ l r, registered (site i.castSucc, l) ∧
      registered (site i.succ, r) ∧
      ErasedRoute V ω erased (site i.castSucc, l) (site i.succ, r) :=
    (w.adj_getVert_succ i.isLt).2
  choose l r hl hr hroute using he
  let enter : Fin (w.length + 1) → Port d := Fin.cases a r
  let leave : Fin (w.length + 1) → Port d := Fin.lastCases b l
  have hs0 : site 0 = x := w.getVert_zero
  have hs1 : site (Fin.last w.length) = y := w.getVert_length
  have hd (i : Fin (w.length + 1)) : leave i ≠ enter i := by
    by_cases hlow : i.val = 0
    · have hi : i = 0 := Fin.ext hlow
      subst i
      change leave 0 ≠ a
      by_cases hlen : w.length = 0
      · have hlast : (0 : Fin (w.length + 1)) = Fin.last w.length := Fin.ext (by simpa using hlen.symm)
        have hxy : x = y := hs0.symm.trans ((congrArg site hlast).trans hs1)
        have hleave : leave 0 = b := by rw [hlast]; simp [leave]
        rw [hleave]
        intro hab
        exact hexterior.port_ne (Prod.ext hxy.symm hab)
      · let j : Fin w.length := ⟨0, Nat.pos_of_ne_zero hlen⟩
        have hj : j.castSucc = (0 : Fin (w.length + 1)) := Fin.ext rfl
        have hleave : leave 0 = l j := by rw [← hj]; simp [leave]
        rw [hleave]
        intro hbad
        apply ha
        simpa only [hj, hs0, hbad] using hl j
    · let j : Fin w.length := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hj : j.succ = i := Fin.ext (by have := i.isLt; simp [j]; omega)
      have henter : enter i = r j := by rw [← hj]; simp [enter]
      rw [henter]
      by_cases hhigh : i.val = w.length
      · have hlast : i = Fin.last w.length := Fin.ext hhigh
        have hleave : leave i = b := by rw [hlast]; simp [leave]
        rw [hleave]
        intro hbad
        apply hb
        simpa only [hj, hlast, hs1, ← hbad] using hr j
      · let t : Fin w.length := ⟨i.val, by have := i.isLt; omega⟩
        have ht : t.castSucc = i := Fin.ext rfl
        have hleave : leave i = l t := by rw [← ht]; simp [leave]
        rw [hleave]
        intro hbad
        have hold := (hroute j).reverse V
        rw [hj, ← hbad, ← ht] at hold
        have hnext := (hroute t).endpoint_unique V hold
        have heq : t.succ = j.castSucc := hsite (congrArg Prod.fst hnext)
        have heq' := congrArg Fin.val heq
        simp [t, j] at heq'
        omega
  refine ⟨⟨⟨site, hsite⟩, enter, leave, hd, ?_⟩, ?_, ?_⟩
  · intro i
    simpa [enter, leave] using hroute i
  · simp [enter, hs0]
  · simp [leave, hs1]

/-- A walk in the registered physical tree and an exterior return at
unregistered ports produce a distinct-site forcing circuit. Loop erasure
can only shorten the walk, so there are at most length-plus-one scatters. -/
theorem circuit_of_tree_walk {registered : V.PortAt → Prop} {x y : VolumeSite V} {a b : Port d}
    (w : (interiorGraph V ω erased registered).Walk x y)
    (ha : ¬registered (x, a)) (hb : ¬registered (y, b))
    (hexterior : ErasedRoute V ω erased (y, b) (x, a)) :
    ∃ n ≤ w.length + 1, ∃ C : ExteriorCircuit V ω erased n, ∃ i : Fin n,
      (C.sites i, C.leave i) = (y, b) := by
  classical
  let q := w.toPath
  let P := pathFromWalk q.val q.property ha hb hexterior
  have he : ErasedRoute V ω erased (P.val.sites (Fin.last q.val.length), P.val.leave (Fin.last q.val.length))
      (P.val.sites 0, P.val.enter 0) := by rw [P.property.1, P.property.2]; exact hexterior
  have hlen : q.val.length ≤ w.length := w.length_bypass_le_length
  exact ⟨q.val.length + 1, Nat.succ_le_succ hlen, P.val.close he, Fin.last _, P.property.2⟩

end LorentzMirror.Affine.Raw
