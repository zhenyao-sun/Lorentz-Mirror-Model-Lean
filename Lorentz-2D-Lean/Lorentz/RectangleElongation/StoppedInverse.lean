module

public import Lorentz.RectangleElongation.Replay
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.Surgery

theorem marked_split_avoids {whole : Finset Vertex} (ω : Config) (a b : CutStub whole)
    (pre tail : List Dart) (d e : Dart) (ha : a.trace ω = pre ++ d :: tail)
    (ht : tail ≠ []) (hb : e ∈ (b.trace ω).dropLast) (hsite : d.head = e.head)
    (hdis : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω))) :
    (∀ f ∈ pre, f.head ≠ d.head) ∧ ∀ f ∈ tail, f.head ≠ d.head := by
  have hd := ha.symm ▸ mem_dropLast_marked (d := d) (pre := pre) ht
  obtain ⟨p,q,hA⟩ := terminal_trace_split_at a ω d hd
  obtain ⟨p',q',hB⟩ := terminal_trace_split_at b ω e hb
  have hd₀ : d ∈ a.trace ω := List.mem_of_mem_dropLast hd
  have hd₁ : successor ω d ∈ a.trace ω := by simp [hA]
  have he₀ : e ∈ b.trace ω := List.mem_of_mem_dropLast hb
  have he₁ : successor ω e ∈ b.trace ω := by simp [hB]
  have hnd := a.trace_bond_nodup ω
  have hu (f : Dart) (hf : f ∈ a.trace ω) (heq : f.head = d.head) : f = d :=
    contact_unique_left_arrival ω _ _ d e f hd₀ hd₁ he₀ he₁ hf hsite heq hnd hdis
  rw [ha,List.map_append,List.nodup_append,List.map_cons,List.nodup_cons] at hnd
  constructor
  · intro f hf heq
    have h := hu f (ha ▸ List.mem_append_left _ hf) heq
    exact hnd.2.2 f.bond (List.mem_map_of_mem hf) d.bond (by simp) (congrArg Dart.bond h)
  · intro f hf heq
    have h := hu f (ha ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hf)) heq
    exact hnd.2.1.1 (congrArg Dart.bond h ▸ List.mem_map_of_mem hf)

theorem OrderedSplice.undoFirst {whole : Finset Vertex} {ω : Config}
    {v a b : CutStub whole} (c : OrderedSplice ω v a b) :
    switch c.output c.vFirst.head (ω c.vFirst.head) = switch ω c.vSecond.head c.secondPairing := by
  unfold OrderedSplice.output
  rw [switch_comm (switch ω c.vFirst.head c.firstPairing) c.sites_ne.symm
    c.secondPairing (ω c.vFirst.head), switch_restore]

/-- The two arm cuts remember exactly where to stop the two leftovers.
The top search runs in the twice-switched field. The bottom search uses
the field after restoring the top contact. -/
structure StoppedReplay {whole left right : Finset Vertex} {ω : Config}
    {v a b : CutStub whole} (c : OrderedSplice ω v a b)
    (originalLeft top : CutStub left) (originalRight bottom : CutStub right) where
  leftTail : List Dart
  rightTail : List Dart
  leftTail_ne : leftTail ≠ []
  leftTail_prefix : leftTail.IsPrefix c.aAfter
  leftOriginal : originalLeft.trace ω = c.aBefore ++ c.aAt :: leftTail
  rightOriginal : originalRight.trace ω =
    c.bAfter.reverse.map Dart.reverse ++ c.bAt.reverse :: rightTail
  topOutput : top.trace c.output = c.vBefore ++ c.vFirst :: leftTail
  bottomRestored : bottom.trace (switch ω c.vSecond.head c.secondPairing) =
    c.vAfter.reverse.map Dart.reverse ++ c.bAt.reverse :: rightTail
  firstContact : contactWith (terminalSites originalLeft ω ∪ terminalSites originalRight ω)
    (indexedArrivals (v.trace ω).dropLast) = some ⟨c.vFirst,c.vBefore.length+1⟩
  secondContact : contactWith (terminalSites originalRight ω)
    (indexedArrivals (v.trace ω).dropLast) =
      some ⟨c.vSecond,(c.vBefore ++ c.vFirst :: c.vMiddle).length+1⟩

theorem StoppedReplay.recovers {whole left right : Finset Vertex} {ω : Config}
    {v a b : CutStub whole} {c : OrderedSplice ω v a b}
    {originalLeft top : CutStub left} {originalRight bottom : CutStub right}
    (r : StoppedReplay c originalLeft top originalRight bottom) :
    ω ∈ elongationCandidates v a top bottom c.output := by
  let x := c.vFirst.head
  let y := c.vSecond.head
  let mid := switch ω y c.secondPairing
  let firstOld := terminalSites originalLeft ω ∪ terminalSites originalRight ω
  let secondOld := terminalSites originalRight ω
  let vTail := c.vMiddle ++ c.vSecond :: c.vAfter
  let vPrefix := c.vBefore ++ c.vFirst :: c.vMiddle
  obtain ⟨hp,hq,hVout,hAout,_,hVrestore,_⟩ := c.traces
  have ha : c.aAt ∈ (a.trace ω).dropLast := c.aTrace.symm ▸ mem_dropLast_marked c.aAfter_ne
  have hb : c.bAt ∈ (b.trace ω).dropLast := c.bTrace.symm ▸ mem_dropLast_marked c.bAfter_ne
  have hVT : v.trace ω = vPrefix ++ c.vSecond :: c.vAfter := by
    rw [c.vTrace]
    simp [vPrefix,List.append_assoc]
  have hVXne : vTail ≠ [] := by simp [vTail]
  have hx : c.vFirst ∈ (v.trace ω).dropLast := c.vTrace.symm ▸ mem_dropLast_marked hVXne
  have hy : c.vSecond ∈ (v.trace ω).dropLast := hVT.symm ▸ mem_dropLast_marked c.vAfter_ne
  have hxAvoid := marked_split_avoids ω v a c.vBefore vTail c.vFirst c.aAt c.vTrace
    hVXne ha c.firstSites c.vertical_first
  have hyAvoid := marked_split_avoids ω v b vPrefix c.vAfter c.vSecond c.bAt hVT
    c.vAfter_ne hb c.secondSites c.vertical_second
  have hAAvoid := marked_split_avoids ω a v c.aBefore c.aAfter c.aAt c.vFirst
    c.aTrace c.aAfter_ne hx c.firstSites.symm c.vertical_first.symm
  have hBAvoid := marked_split_avoids ω b v c.bBefore c.bAfter c.bAt c.vSecond
    c.bTrace c.bAfter_ne hy c.secondSites.symm c.vertical_second.symm
  have hrightPrefix : (c.bAfter.reverse.map Dart.reverse).IsPrefix (originalRight.trace ω) :=
    ⟨_,r.rightOriginal.symm⟩
  have hleftSite (d : Dart) (hd : d ∈ c.aBefore ∨ d = c.aAt ∨ d ∈ r.leftTail.dropLast) :
      d.head ∈ terminalSites originalLeft ω := by
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨d,?_ ,rfl⟩
    rw [r.leftOriginal]
    cases he : r.leftTail with
    | nil => exact (r.leftTail_ne he).elim
    | cons e rest =>
      rw [List.dropLast_append_cons, List.dropLast_cons_cons]
      simpa only [List.mem_append,List.mem_cons,he] using hd
  have hOutputInterior : (a.trace c.output).dropLast =
      c.aBefore ++ c.aAt :: (c.vMiddle ++ c.vSecond :: c.bAfter.dropLast) := by
    rw [hAout,List.dropLast_append_cons,List.dropLast_cons_of_ne_nil (by simp),
      List.dropLast_append_cons,List.dropLast_cons_of_ne_nil c.bAfter_ne]
  have hFirst : contactWith firstOld (indexedArrivals (c.vBefore ++ c.vFirst :: vTail).dropLast) =
      some ⟨c.vFirst,c.vBefore.length+1⟩ := by
    simpa only [c.vTrace] using r.firstContact
  have hxNew (z : Vertex) (hz : z ∈ terminalSites a c.output) :
      z ∈ firstOld ∨ ∃ d ∈ vTail.dropLast, d.head = z := by
    obtain ⟨d,hd,hdz⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rw [hOutputInterior] at hd
    simp only [List.mem_append,List.mem_cons] at hd
    rcases hd with h | h | h | h | h
    · exact Or.inl (Finset.mem_union_left _ (hdz ▸ hleftSite d (Or.inl h)))
    · exact Or.inl (Finset.mem_union_left _ (hdz ▸ hleftSite d (Or.inr (Or.inl h))))
    · exact Or.inr ⟨d,by simpa [vTail,List.dropLast_append_cons] using
        (List.mem_append_left (c.vSecond :: c.vAfter).dropLast h),hdz⟩
    · exact Or.inr ⟨d,h ▸ mem_dropLast_marked c.vAfter_ne,hdz⟩
    · exact Or.inl (Finset.mem_union_right _ (hdz ▸ reversed_prefix_head_site hrightPrefix h))
  have hxHit : x ∈ terminalSites a c.output := by
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨c.aAt,?_ ,c.firstSites.symm⟩
    rw [hAout]
    exact mem_dropLast_marked (by simp)
  have hxReplay : contactWith (terminalSites a c.output) (indexedArrivals (top.trace c.output).dropLast) =
      some ⟨c.vFirst,c.vBefore.length+1⟩ := by
    rw [r.topOutput]
    apply stopped_contact_replays firstOld _ _ vTail _ _ hVXne r.leftTail_ne
      hFirst hxAvoid.1 (fun e he ↦ hxAvoid.2 e (List.mem_of_mem_dropLast he)) hxHit hxNew
    intro e he
    have hIn : e ∈ c.aAfter := r.leftTail_prefix.subset (List.mem_of_mem_dropLast he)
    exact ⟨fun h ↦ hAAvoid.2 e hIn (h.trans c.firstSites),
      Or.inl (Finset.mem_union_left _ (hleftSite e (Or.inr (Or.inr he))))⟩
  have hySecond : y ∈ secondOld := by
    have h := r.secondContact
    unfold Surgery.contactWith Surgery.firstContact at h
    have hh := List.find?_some h
    exact of_decide_eq_true hh
  have hyHit : y ∈ terminalSites bottom mid := by
    apply terminalSites_of_incident bottom mid (terminal_sites_inside hySecond)
    refine ⟨c.bAt.reverse,?_ ,Or.inl c.secondSites.symm⟩
    change c.bAt.reverse ∈ bottom.trace (switch ω c.vSecond.head c.secondPairing)
    rw [r.bottomRestored]
    simp
  have hVfollow : TraceSegment.follows ω (c.vSecond :: c.vAfter) := by
    have h := v.trace_follows ω
    rw [hVT] at h
    exact (List.isChain_append.mp h).2.1
  have hyNew (z : Vertex) (hz : z ∈ terminalSites bottom mid) :
      z ∈ secondOld ∨ ∃ d ∈ c.vAfter.dropLast, d.head = z := by
    obtain ⟨d,hd,hdz⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    change d ∈ (bottom.trace (switch ω y c.secondPairing)).dropLast at hd
    rw [r.bottomRestored,List.dropLast_append_cons] at hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hd
      have hm : f.tail ∈ (c.vSecond :: c.vAfter).tail.map Dart.tail := List.mem_map_of_mem
        (List.mem_reverse.mp hf)
      rw [← followed_heads_eq_tails hVfollow] at hm
      obtain ⟨g,hg,hgf⟩ := List.mem_map.mp hm
      have hg' : g ∈ c.vSecond :: c.vAfter.dropLast := by
        generalize he : c.vAfter = tail at hg ⊢
        cases tail with
        | nil => exact (c.vAfter_ne he).elim
        | cons a l => simpa using hg
      rcases List.mem_cons.mp hg' with he | hg'
      · rw [he] at hgf
        have he' : y = z := hgf.trans ((Dart.head_reverse f).symm.trans hdz)
        exact Or.inl (he' ▸ hySecond)
      · exact Or.inr ⟨g,hg',hgf.trans ((Dart.head_reverse f).symm.trans hdz)⟩
    · apply Or.inl
      apply List.mem_toFinset.mpr
      refine List.mem_map.mpr ⟨d,?_ ,hdz⟩
      rw [r.rightOriginal,List.dropLast_append_cons]
      exact List.mem_append_right _ hd
  have hyReplay : contactWith (terminalSites bottom mid) (indexedArrivals (v.trace mid).dropLast) =
      some ⟨c.vSecond,vPrefix.length+1⟩ := by
    have hUndo : v.trace mid = vPrefix ++ c.vSecond :: c.bAfter := by
      rw [c.undoFirst] at hVrestore
      change v.trace mid = _ at hVrestore
      rw [hVrestore]
      simp [vPrefix,List.append_assoc]
    rw [hUndo]
    apply stopped_contact_replays secondOld _ _ c.vAfter _ _ c.vAfter_ne c.bAfter_ne
    · have h := r.secondContact
      rwa [hVT] at h
    · exact hyAvoid.1
    · exact fun d hd ↦ hyAvoid.2 d (List.mem_of_mem_dropLast hd)
    · exact hyHit
    · exact hyNew
    · intro d hd
      exact ⟨fun he ↦ hBAvoid.2 d (List.mem_of_mem_dropLast hd) (he.trans c.secondSites),
        Or.inl (reversed_prefix_head_site hrightPrefix hd)⟩
  have undo_by_contact {inside : Finset Vertex} (s : CutStub inside) (old : Config)
      (sites : Finset Vertex) (k : Arrival) (pairing : Pairing) (hc : pairing ≠ old k.site)
      (hf : contactWith sites (indexedArrivals (s.trace (switch old k.site pairing)).dropLast) =
        some k) : old ∈ oneSwitchCandidates s (switch old k.site pairing) sites := by
    unfold oneSwitchCandidates
    rw [hf]
    exact Finset.mem_image.mpr ⟨old k.site,
      mem_oldChoiceSet.mpr (by simpa only [switch_at] using hc.symm),switch_restore old k.site pairing⟩
  have hMid : mid ∈ oneSwitchCandidates top c.output (terminalSites a c.output) := by
    have hEq : switch mid x c.firstPairing = c.output := by
      unfold OrderedSplice.output
      exact (switch_comm ω c.sites_ne c.firstPairing c.secondPairing).symm
    have hpx : c.firstPairing ≠ mid x := by
      change c.firstPairing ≠ switch ω y c.secondPairing x
      rw [switch_eq_of_ne _ _ _ _ c.sites_ne]
      exact hp
    rw [← hEq]
    apply undo_by_contact top mid _ ⟨c.vFirst,c.vBefore.length+1⟩ _ hpx
    change contactWith (terminalSites a (switch mid x c.firstPairing))
      (indexedArrivals (top.trace (switch mid x c.firstPairing)).dropLast) = _
    rwa [hEq]
  refine Finset.mem_biUnion.mpr ⟨mid,hMid,?_⟩
  apply undo_by_contact v ω _ ⟨c.vSecond,vPrefix.length+1⟩ _ hq
  exact hyReplay

end Lorentz.RectangleElongation
