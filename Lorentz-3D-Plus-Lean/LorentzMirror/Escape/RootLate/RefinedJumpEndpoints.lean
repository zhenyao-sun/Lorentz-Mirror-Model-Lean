import LorentzMirror.Escape.RootLate.RefinedJumpCharge
import LorentzMirror.Escape.RootLate.ContactCutVolumeActivity

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror.Retention
open scoped Classical

variable {d : ℕ} {V : CutVolume d} (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d)))
    (hcut : ∀ b, V.cut b = false)

private def asPortAt (a : State d) (h : a.1 ∈ V.sites) : V.PortAt := (⟨a.1,h⟩,a.2)

/-- The physical dart at the beginning of an original report arrow. -/
def reportArrowStartDart : B.Label → V.Dart
  | .inl a => .inl (asPortAt a.val a.property.1)
  | .inr a => .inr ⟨asPortAt a.val.val a.val.property.1,
      (V.terminated_iff_not_kept_uncut hcut _).mpr a.property⟩

/-- The physical dart at the end of an original report arrow, with
the terminating outer incidence kept as a distinct boundary dart. -/
noncomputable def reportArrowEndDart : B.Label → V.Dart
  | .inl a =>
    if h : physicalBond a.val ∈ keptBonds V.sites ∅ then
      .inl (asPortAt (reverseState a.val) (physicalBond_mem_keptBonds.mp h).2.2)
    else .inr ⟨asPortAt a.val a.property.1,(V.terminated_iff_not_kept_uncut hcut _).mpr h⟩
  | .inr a => .inl (asPortAt a.val.val a.val.property.1)

/-- The cut-volume reading of a potential uses its physical site
coordinate at interior darts and zero at terminal darts. -/
def reportDartValue (u : Site d ⊕ B.Label → ℝ) : V.Dart → ℝ
  | .inl a => u (.inl a.1.val)
  | .inr _ => 0

theorem reportArrowStartValue (u : Site d ⊕ B.Label → ℝ) (a : B.Label) :
    V.reportDartValue B u (V.reportArrowStartDart B hcut a) =
      ArrowGraph.grounded u ((B.graph.tail a).map Sum.inl) := by
  cases a <;> rfl

theorem reportArrowEndValue (u : Site d ⊕ B.Label → ℝ) (a : B.Label) :
    V.reportDartValue B u (V.reportArrowEndDart B hcut a) =
      ArrowGraph.grounded u ((B.graph.head a).map Sum.inl) := by
  cases a with
  | inr a => rfl
  | inl a =>
    by_cases h : physicalBond a.val ∈ keptBonds V.sites ∅
    · simp only [reportArrowEndDart,dite_eq_left h,reportDartValue,BoxOrientation.graph,
        asPortAt,ite_eq_left h,Option.map_some,ArrowGraph.grounded]
    · simp only [reportArrowEndDart,dite_eq_right h,reportDartValue,BoxOrientation.graph,
        ite_eq_right h,Option.map_none,ArrowGraph.grounded]

variable (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known)) (origin : Site d) (width : ℕ)

local notation "C" => B.physicalContactCompression flags known hW origin width

/-- A refined route's original source dart is available exactly when
its first half-arrow starts at an original vertex or terminal. -/
noncomputable def refinedStartDart (e : (C).Label) : Option V.Dart :=
  match ((C).route e).head? with
  | some (.inl a) => some (V.reportArrowStartDart B hcut a)
  | _ => none

/-- Read the terminal or marked arrival dart at the far end of a
refined route, when that end is an original vertex or terminal. -/
noncomputable def refinedEndDart (e : (C).Label) : Option V.Dart :=
  match ((C).route e).getLast? with
  | some (.inr a) => some (V.reportArrowEndDart B hcut a)
  | _ => none

theorem refinedStartValue (u : Site d ⊕ B.Label → ℝ) (e : (C).Label) (x : V.Dart)
    (h : V.refinedStartDart B hcut flags known hW origin width e = some x) :
    V.reportDartValue B u x = ArrowGraph.grounded u ((C).graph.tail e) := by
  unfold refinedStartDart at h
  split at h
  · rename_i a ha
    obtain rfl := Option.some.inj h
    let S := ArrowGraph.ContactCompression.starts
      (contacts := B.physicalFaceContacts origin width) (B.physicalContactFeasible flags known hW)
    have hh := S.head_eq e
    change ((C).route e).head? = _ at hh
    rw [ha] at hh
    have he := S.tail_eq e
    change (C).graph.tail e = _ at he
    rw [he,← Option.some.inj hh]
    exact V.reportArrowStartValue B hcut u a
  all_goals contradiction

theorem refinedEndValue (u : Site d ⊕ B.Label → ℝ) (e : (C).Label) (x : V.Dart)
    (h : V.refinedEndDart B hcut flags known hW origin width e = some x) :
    V.reportDartValue B u x = ArrowGraph.grounded u ((C).graph.head e) := by
  unfold refinedEndDart at h
  split at h
  · rename_i a ha
    obtain rfl := Option.some.inj h
    let F := ArrowGraph.ContactCompression.final
      (contacts := B.physicalFaceContacts origin width) (B.physicalContactFeasible flags known hW)
    have hh := F.last_eq e
    change ((C).route e).getLast? = _ at hh
    rw [ha] at hh
    have he := F.head_eq e
    change (C).graph.head e = _ at he
    rw [he,← Option.some.inj hh]
    exact V.reportArrowEndValue B hcut u a
  all_goals contradiction

variable {ω : Environment d} {core : Finset (Site d)}

/-- Membership requires the two original signed darts to be read
at the ends of a direct or one-contact physical report route. -/
def RefinedPaidJump (e : V.Jump ω core) : Prop :=
  ∃ p : B.graph.ContactJumpPayment (contacts := B.physicalFaceContacts origin width) (B.physicalContactFeasible flags known hW),
    V.refinedStartDart B hcut flags known hW origin width p.first =
      some ((if p.flip then V.reverseJump ω core e else e).val.val) ∧
    V.refinedEndDart B hcut flags known hW origin width p.last =
      some ((if p.flip then e else V.reverseJump ω core e).val.val)

private theorem contactPotential_activeTail
    (u : (C).graph.OccupiedSite → ℝ) (e : V.Jump ω core) :
    DirectedNetwork.zeroExtend (B.contactMarkedPotential flags known hW origin width u)
      (V.activeTail ω core e) = V.reportDartValue B ((C).graph.extendOccupied u) e.val.val := by
  unfold activeTail
  split
  · rename_i x hx
    change V.endpoint e.val.val = .inl x at hx
    cases ha : e.val.val with
    | inl y =>
      have he : y.1 = x := Sum.inl.inj (ha ▸ hx)
      change (C).graph.extendOccupied u (.inl x.val) = (C).graph.extendOccupied u (.inl y.1.val)
      rw [he]
    | inr t =>
      rw [ha] at hx
      contradiction
  · rename_i t ht
    change V.endpoint e.val.val = .inr t at ht
    cases ha : e.val.val with
    | inl y =>
      rw [ha] at ht
      contradiction
    | inr y => rfl

/-- A family of physically paid signed jumps has comparison budget
eight times refined graph energy, including their actual signs and
half-contact legs. No route-length factor enters this budget. -/
theorem refinedPaidJump_charge (u : (C).graph.OccupiedSite → ℝ) :
    V.JumpCharge ω core (B.contactMarkedPotential flags known hW origin width u)
      (V.RefinedPaidJump B hcut flags known hW origin width)
      (8 * (C).graph.supportGraph.edgeEnergy u) := by
  intro edges hselected
  classical
  let U := (C).graph.extendOccupied u
  let hR := B.physicalContactFeasible flags known hW
  let dart : edges ↪ V.Dart :=
    ⟨fun e => e.val.val.val,fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))⟩
  have hs (e : edges) := hselected e.val e.property
  choose p hp₁ hp₂ using hs
  have hcode (i : edges) :
      (if (p i).flip then V.refinedEndDart B hcut flags known hW origin width (p i).last
        else V.refinedStartDart B hcut flags known hW origin width (p i).first) = some (dart i) := by
    change (if (p i).flip then _ else _) = some i.val.val.val
    cases hb : (p i).flip with
    | false => simpa only [hb,Bool.false_eq_true,ite_false] using hp₁ i
    | true => simpa only [hb,ite_true] using hp₂ i
  have henergy := B.graph.contactJumpPayments_charge (contacts := B.physicalFaceContacts origin width) p dart _ _ hcode U
  change _ ≤ 16 * (C).graph.edgeEnergy U at henergy
  have hdrop (i : edges) :
      (V.jumpDrop ω core (B.contactMarkedPotential flags known hW origin width u) i.val)^2 =
        (ArrowGraph.grounded U ((C).graph.tail (p i).first) -
        ArrowGraph.grounded U ((C).graph.head (p i).last))^2 := by
    have hf := V.refinedStartValue B hcut flags known hW origin width U _ _ (hp₁ i)
    have hl := V.refinedEndValue B hcut flags known hW origin width U _ _ (hp₂ i)
    rw [jumpDrop,V.contactPotential_activeTail B flags known hW origin width,
      V.contactPotential_activeTail B flags known hW origin width,← hf,← hl]
    cases hb : (p i).flip
    · simp only [hb,Bool.false_eq_true,ite_false]
      exact sub_sq_comm _ _
    · simp only [hb,ite_true]
      rfl
  let Q := B.physicalContactAssignments flags known hW origin width (Classical.choice hW)
  have hU : (C).graph.edgeEnergy U = (C).graph.supportGraph.edgeEnergy u :=
    (C).graph.extendOccupied_energy Q.val u
  rw [Finset.sum_subtype edges (fun _ => Iff.rfl) (fun e =>
    (V.jumpDrop ω core (B.contactMarkedPotential flags known hW origin width u) e)^2)]
  simp_rw [hdrop]
  rw [hU] at henergy
  calc
    _ ≤ 16 * (C).graph.supportGraph.edgeEnergy u := henergy
    _ = _ := by ring

variable {ω : Environment d} {core : Finset (Site d)}

local notation "P" => V.RefinedPaidJump B hcut flags known hW origin width
local notation "R" => B.physicalReports flags known
local notation "contacts" => B.physicalFaceContacts origin width
local notation "FEASIBLE" => B.physicalContactFeasible flags known hW

open LorentzMirror.Retention.ArrowGraph

theorem RefinedPaidJump.reverse {e : V.Jump ω core} (h : P e) :
    P (V.reverseJump ω core e) := by
  obtain ⟨p,h₁,h₂⟩ := h
  let q := { p with flip := !p.flip }
  refine ⟨q,?_,?_⟩
  · change _ = some ((if !p.flip then V.reverseJump ω core (V.reverseJump ω core e)
      else V.reverseJump ω core e).val.val)
    cases hb : p.flip <;> simpa [hb,reverseJump_reverseJump] using h₁
  · change _ = some ((if !p.flip then V.reverseJump ω core e
      else V.reverseJump ω core (V.reverseJump ω core e)).val.val)
    cases hb : p.flip <;> simpa [hb,reverseJump_reverseJump] using h₂

/-- Create a paid jump when the chronological physical trace stays
inside a cell from its reported first dart to its last dart. -/
theorem refinedPaidJump_of_internal (e : V.Jump ω core) (flip : Bool) (l : List B.Label)
    (a b : B.Label) (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hn : ∀ t ∈ l, t ∉ contacts) (hc : l.IsChain (B.graph.PinnedNext R))
    (hs : B.graph.IsReportStart R a) (he : B.graph.IsReportEnd R b)
    (hd₁ : V.reportArrowStartDart B hcut a = (if flip then V.reverseJump ω core e else e).val.val)
    (hd₂ : V.reportArrowEndDart B hcut b = (if flip then e else V.reverseJump ω core e).val.val) :
    P e := by
  obtain ⟨edge,hroute,_,_⟩ := B.graph.compressed_segment_without_contacts R contacts FEASIBLE l a b ha hb hn hc hs he
  refine ⟨⟨edge,edge,none,flip,fun _ => rfl,fun _ hh => by contradiction,
    fun _ hh => by contradiction⟩,?_,?_⟩
  · have hh : (fullArrowHalves l).head? = some (.inl a) := by
      cases l with
      | nil => contradiction
      | cons x t =>
        obtain rfl : x = a := Option.some.inj ha
        rfl
    change V.refinedStartDart B hcut flags known hW origin width edge = _
    unfold refinedStartDart
    rw [show ((C).route edge) = fullArrowHalves l from hroute,hh]
    exact congrArg some hd₁
  · have hh : (fullArrowHalves l).getLast? = some (.inr b) := by
      obtain ⟨t,ht⟩ := List.getLast?_eq_some_iff.mp hb
      rw [ht,List.getLast?_eq_some_iff]
      exact ⟨fullArrowHalves t ++ [.inl b],by simp [fullArrowHalves,List.append_assoc]⟩
    change V.refinedEndDart B hcut flags known hW origin width edge = _
    unfold refinedEndDart
    rw [show ((C).route edge) = fullArrowHalves l from hroute,hh]
    exact congrArg some hd₂

/-- Create a paid jump carrying one internal contact, or one terminal
contact. Both outer legs retain their exact labelled darts. -/
theorem refinedPaidJump_of_oneContact (e : V.Jump ω core) (flip : Bool) (c : ↥contacts)
    (left right : List B.Label) (a b : B.Label)
    (ha : (left ++ [c.val]).head? = some a) (hb : (c.val :: right).getLast? = some b)
    (hleft : ∀ t ∈ left, t ∉ contacts) (hright : ∀ t ∈ right, t ∉ contacts)
    (hc₁ : (left ++ [c.val]).IsChain (B.graph.PinnedNext R))
    (hc₂ : (c.val :: right).IsChain (B.graph.PinnedNext R))
    (hs : B.graph.IsReportStart R a) (he : B.graph.IsReportEnd R b)
    (hd₁ : V.reportArrowStartDart B hcut a = (if flip then V.reverseJump ω core e else e).val.val)
    (hd₂ : V.reportArrowEndDart B hcut b = (if flip then e else V.reverseJump ω core e).val.val) :
    P e := by
  obtain ⟨first,hf,_,hfirst⟩ := B.graph.compressed_leg_to_contact R contacts FEASIBLE c left a ha hleft hc₁ hs
  obtain ⟨last,hl,hlast,_⟩ := B.graph.compressed_leg_from_contact R contacts FEASIBLE c right b hb hright hc₂ he
  refine ⟨⟨first,last,some c,flip,fun h => (Option.some_ne_none c h).elim,?_,?_⟩,?_,?_⟩
  · intro c' h
    obtain rfl := Option.some.inj h
    exact ContactCompression.head_unique FEASIBLE c _ hfirst
  · intro c' h
    obtain rfl := Option.some.inj h
    exact ContactCompression.tail_unique FEASIBLE c _ hlast
  · have h : (fullArrowHalves left ++ [(Sum.inl c.val : B.Label ⊕ B.Label)]).head? = some (.inl a) := by
      cases left with
      | nil => exact congrArg (Option.map Sum.inl) ha
      | cons x t =>
        obtain rfl : x = a := Option.some.inj ha
        rfl
    change V.refinedStartDart B hcut flags known hW origin width first = _
    unfold refinedStartDart
    rw [show ((C).route first) = _ from hf,h]
    exact congrArg some hd₁
  · have h : (.inr c.val :: fullArrowHalves right).getLast? = some (.inr b) := by
      cases right with
      | nil => exact congrArg (Option.map Sum.inr) hb
      | cons x t =>
        have hb' : (x :: t).getLast? = some b := hb
        obtain ⟨j,hj⟩ := List.getLast?_eq_some_iff.mp hb'
        rw [hj,List.getLast?_eq_some_iff]
        exact ⟨.inr c.val :: (fullArrowHalves j ++ [.inl b]),by
          simp [fullArrowHalves,List.append_assoc]⟩
    change V.refinedEndDart B hcut flags known hW origin width last = _
    unfold refinedEndDart
    rw [show ((C).route last) = _ from hl,h]
    exact congrArg some hd₂

/-- Convert a chronological directed physical trace with at most
one selected contact into its actual one- or two-route charge. -/
theorem refinedPaidJump_of_trace (e : V.Jump ω core) (flip : Bool)
    (l : List B.Label) (a b : B.Label) (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hn : l.Nodup)
    (hunique : ∀ q ∈ l, ∀ q' ∈ l, q ∈ contacts → q' ∈ contacts → q = q')
    (hc : l.IsChain (B.graph.PinnedNext R))
    (hs : B.graph.IsReportStart R a) (he : B.graph.IsReportEnd R b)
    (hd₁ : V.reportArrowStartDart B hcut a = (if flip then V.reverseJump ω core e else e).val.val)
    (hd₂ : V.reportArrowEndDart B hcut b = (if flip then e else V.reverseJump ω core e).val.val) :
    P e := by
  classical
  by_cases hx : ∃ q ∈ l, q ∈ contacts
  · obtain ⟨q,hq,hcontact⟩ := hx
    obtain ⟨left,right,rfl⟩ := List.mem_iff_append.mp hq
    have hnotLeft : ∀ t ∈ left, t ∉ contacts := by
      intro t ht htc
      have hh := hunique t (List.mem_append_left _ ht) q hq htc hcontact
      subst t
      exact List.disjoint_left.mp (List.disjoint_of_nodup_append hn) ht (List.mem_cons_self ..)
    have hnotRight : ∀ t ∈ right, t ∉ contacts := by
      intro t ht htc
      have hh := hunique t (List.mem_append_right _ (List.mem_cons_of_mem _ ht)) q hq htc hcontact
      subst t
      exact (List.nodup_cons.mp (List.nodup_append'.mp hn).2.1).1 ht
    have ha' : (left ++ [q]).head? = some a := by
      cases left <;> exact ha
    have hb' : (q :: right).getLast? = some b := by
      rwa [List.getLast?_append_cons] at hb
    have hc₁ : (left ++ [q]).IsChain (B.graph.PinnedNext R) := by
      have h : ((left ++ [q]) ++ right).IsChain (B.graph.PinnedNext R) := by
        simpa only [List.append_assoc,List.singleton_append] using hc
      exact h.left_of_append
    exact V.refinedPaidJump_of_oneContact B hcut flags known hW origin width e flip
      ⟨q,hcontact⟩ left right a b ha' hb' hnotLeft hnotRight hc₁ hc.right_of_append hs he hd₁ hd₂
  · exact V.refinedPaidJump_of_internal B hcut flags known hW origin width e flip l a b ha hb
      (fun t ht htc => hx ⟨t,ht,htc⟩) hc hs he hd₁ hd₂

end LorentzMirror.Moments.CutVolume
