module

public import Lorentz.NominatedFrames
public import Lorentz.NominatedSupportCuts
public import Lorentz.NomineeRouteInverse
public import Lorentz.NomineeSupportGeometry

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry Exposure Surgery

/-- Pull a whole family of actual one-site changes back through the
support frame. Each returned change avoids the same two physical tiles,
and its inverse still reads the same two observed nominee locations. -/
theorem nominated_pullback_switches {sites : Finset Vertex} (a : Vertex) (n : ℕ)
    (ω : Config) (tileA tileB : Finset Vertex) (x y : Vertex) (cut : Finset Vertex)
    (C : Finset (sites.map (nominatedFrameSite a n).toEmbedding))
    (hC : ∀ z ∈ C, z.val ∉ (tileA ∪ tileB).map (nominatedFrameSite a n).toEmbedding ∧
      ∃ p, p ≠ nominatedFrameField a n ω z.val ∧
        nominatedFrameField a n ω ∈ nomineeAtLineCandidates cut
          (switch (nominatedFrameField a n ω) z.val p)
          (nominatedFrameSite a n x) (nominatedFrameSite a n y)) :
    ∃ D : Finset sites, D.card = C.card ∧ ∀ z ∈ D, z.val ∉ tileA ∪ tileB ∧
      ∃ p, p ≠ ω z.val ∧ ω ∈ nominatedFrameCandidates a n (nomineeAtLineCandidates cut)
        (switch ω z.val p) x y := by
  classical
  let V := nominatedFrameSite a n
  let P := nominatedFramePairing n
  let back (z : sites.map V.toEmbedding) : sites :=
    ⟨V.symm z.val, by
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp z.property
      have he' : V v = z.val := he
      simpa [← he'] using hv⟩
  have hb : Function.Injective back := by
    intro z w h
    exact Subtype.ext (V.symm.injective (congrArg Subtype.val h))
  refine ⟨C.map ⟨back,hb⟩, Finset.card_map _, ?_⟩
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hmiss, p, hp, hdecode⟩ := hC t ht
  have hloc : V (back t).val = t.val := V.apply_symm_apply t.val
  refine ⟨fun h ↦ hmiss (Finset.mem_map.mpr ⟨_, h, hloc⟩), P.symm p, ?_, ?_⟩
  · intro he
    change P.symm p = ω (back t).val at he
    apply hp
    calc
      p = P (P.symm p) := (P.apply_symm_apply p).symm
      _ = P (ω (back t).val) := congrArg P he
      _ = _ := by rw [← hloc, nominatedFrameField_apply]
  · refine nominatedFrameCandidates_of_switch a n (nomineeAtLineCandidates cut)
      ω x y (back t).val (P.symm p) ?_
    change nominatedFrameField a n ω ∈ nomineeAtLineCandidates cut
      (switch (nominatedFrameField a n ω) (V (back t).val) (P (P.symm p))) (V x) (V y)
    rw [hloc, P.apply_symm_apply]
    exact hdecode

/-- Reconstruct the actual marked interval after a switch, including
when the supporting cut closes it into a circuit. The normalized
geometry lies on one of the three exact dyadic U-return templates. -/
theorem nominated_two_tile_support_switches {sites : Finset Vertex}
    (a : Vertex) (n : ℕ) (ω : Config) (tileA tileB : Finset Vertex) (x y : Vertex)
    (k : ℕ) (_hk : 30 ≤ k) (near : Vertex)
    (first last : Dart) (middle walk : List Dart) (m₀ : ℕ)
    (hSites : square 0 (2 ^ (k + 3)) ⊆ sites.map (nominatedFrameSite a n).toEmbedding)
    (hA : ∀ v ∈ tileA.map (nominatedFrameSite a n).toEmbedding,
      ∀ w ∈ tileA.map (nominatedFrameSite a n).toEmbedding,
        pointRadius v.toPoint w.toPoint ≤ 2 * (2 : ℝ) ^ (k - 24))
    (hB : ∀ v ∈ tileB.map (nominatedFrameSite a n).toEmbedding,
      ∀ w ∈ tileB.map (nominatedFrameSite a n).toEmbedding,
        pointRadius v.toPoint w.toPoint ≤ 2 * (2 : ℝ) ^ (k - 24))
    (hSpan : near.2 + 8 * (16 * (2 : ℤ) ^ (k - 24)) ≤ last.tail.2)
    (hFirst : first.tail ∈ (tileA ∪ tileB).map (nominatedFrameSite a n).toEmbedding ∧
      first.head ∈ (tileA ∪ tileB).map (nominatedFrameSite a n).toEmbedding)
    (hLast : last.tail ∈ (tileA ∪ tileB).map (nominatedFrameSite a n).toEmbedding)
    (hPort₁ : first.tail = nominatedFrameSite a n x ∨ first.head = nominatedFrameSite a n x)
    (hPort₂ : last.tail = nominatedFrameSite a n y ∨ last.head = nominatedFrameSite a n y)
    (hFollow : TraceSegment.follows (nominatedFrameField a n ω) (first :: middle ++ [last]))
    (hBounds : ∀ d ∈ first :: middle ++ [last],
      (d.tail ∈ square 0 (2 ^ (k + 2)) ∧ near.2 ≤ d.tail.2) ∧
      (d.head ∈ square 0 (2 ^ (k + 2)) ∧ near.2 ≤ d.head.2))
    (hWalk : EdgeWalk near walk last.tail) (hOn : ∀ d ∈ walk, d ∈ first :: middle)
    (hInner : ∀ d ∈ walk, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2)
    (hReturns : ∀ t : Fin 3,
      let s := (![1,4,16] : Fin 3 → ℕ) t * 2 ^ (k - 24)
      m₀ ≤ (lowerReturnStarts (nominatedSupportCut k s (externalLineIndex (-near.2) s))
        near s (nominatedFrameField a n ω)).card) :
    ∃ t : Fin 3,
      let s := (![1,4,16] : Fin 3 → ℕ) t * 2 ^ (k - 24)
      let cut := nominatedSupportCut k s (externalLineIndex (-near.2) s)
      ∃ D : Finset sites, m₀ ≤ D.card ∧ ∀ z ∈ D, z.val ∉ tileA ∪ tileB ∧
        ∃ p, p ≠ ω z.val ∧ ω ∈ nominatedFrameCandidates a n (nomineeAtLineCandidates cut)
          (switch ω z.val p) x y := by
  classical
  let u : ℕ := 2 ^ (k - 24)
  let s (t : Fin 3) := (![1,4,16] : Fin 3 → ℕ) t * u
  let cut (t : Fin 3) := nominatedSupportCut k (s t) (externalLineIndex (-near.2) (s t))
  let Ω := nominatedFrameField a n ω
  let T := (nominatedFrameSite a n).toEmbedding
  have hs (t : Fin 3) : 0 < s t := by fin_cases t <;> norm_num [s, u]
  have hcut (t : Fin 3) : cut t ⊆ sites.map T :=
    (Finset.filter_subset _ _).trans hSites
  have hConf (t : Fin 3) (d : Dart) (hd : d ∈ first :: middle ++ [last]) :
      d.tail ∈ cut t ∧ d.head ∈ cut t :=
    let h := hBounds d hd
    ⟨mem_nominatedSupportCut_of_above_near near d.tail k (s t) (hs t) h.1.1 h.1.2,
      mem_nominatedSupportCut_of_above_near near d.head k (s t) (hs t) h.2.1 h.2.2⟩
  let R (t : Fin 3) := lowerReturnSupply (cut t) near (s t) Ω
  have hMask : (tileA ∪ tileB).map T = tileA.map T ∪ tileB.map T :=
    Finset.map_union tileA tileB
  obtain ⟨t,C,hC,h⟩ := markedInterval_two_tile_switches cut (tileA.map T) (tileB.map T)
    near u (by positivity) first last middle walk hcut
    (fun z hz w hw ↦ by simpa only [u, Nat.cast_pow, Nat.cast_ofNat] using hA z hz w hw)
    (fun z hz w hw ↦ by simpa only [u, Nat.cast_pow, Nat.cast_ofNat] using hB z hz w hw)
    (by simpa only [u, Nat.cast_pow, Nat.cast_ofNat] using hSpan)
    (hMask ▸ hFirst) (hMask ▸ hLast) hFollow hConf hWalk hOn hInner R
  have hc (z : sites.map T) (hz : z ∈ C) :
      z.val ∉ (tileA ∪ tileB).map T ∧
        ∃ p, p ≠ Ω z.val ∧ Ω ∈ nomineeAtLineCandidates (cut t)
          (switch Ω z.val p) (nominatedFrameSite a n x) (nominatedFrameSite a n y) := by
    obtain ⟨hmiss,p,hp,hinv⟩ := h z hz
    exact ⟨hMask.symm ▸ hmiss,p,hp,mem_nomineeAtLineCandidates hPort₁ hPort₂ hinv⟩
  obtain ⟨D,hD,hd⟩ := nominated_pullback_switches a n ω tileA tileB x y (cut t) C hc
  exact ⟨t,D,(hReturns t).trans (hC.symm.trans hD.symm).le,hd⟩

end Lorentz.ArmCollisionSums
