import PlanarComplementForcing
import OuterConnected

/-! Any noncomplete connected claw-free cograph has a connected
zero-forcing set with two vertices initially white. -/
namespace PlanarComplementForcing
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def ClawFree : Prop :=
  ∀ c a b d,G.Adj c a → G.Adj c b → G.Adj c d → a≠b → a≠d → b≠d →
    ¬G.Adj a b → ¬G.Adj a d → G.Adj b d

omit [Fintype V] [DecidableRel G.Adj] in
theorem outside_at (discon : ∃ a b,¬Gᶜ.Reachable a b) (u : V) :
    ∃ c,¬Gᶜ.Reachable u c := by
  obtain ⟨a,b,ab⟩ := discon
  by_cases ua : Gᶜ.Reachable u a
  · exact ⟨b,fun h=>ab (ua.symm.trans h)⟩
  · exact ⟨a,ua⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem nonneighbor_clique (discon : ∃ a b,¬Gᶜ.Reachable a b) (claw : ClawFree G)
    {u a b : V} (ua : Gᶜ.Adj u a) (ub : Gᶜ.Adj u b) (ab : a≠b) : G.Adj a b := by
  obtain ⟨c,hc⟩ := outside_at G discon u
  have ca : ¬Gᶜ.Reachable c a := fun e=>hc (ua.reachable.trans e.symm)
  have cb : ¬Gᶜ.Reachable c b := fun e=>hc (ub.reachable.trans e.symm)
  exact claw c u a b (cross_adj G (fun h=>hc h.symm)) (cross_adj G ca) (cross_adj G cb)
    ua.1 ub.1 ab ua.2 ub.2

omit [Fintype V] [DecidableRel G.Adj] in
theorem nonneighbor_twins (discon : ∃ a b,¬Gᶜ.Reachable a b) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G)
    {u a b v : V} (ua : Gᶜ.Adj u a) (ub : Gᶜ.Adj u b)
    (va : v≠a) (vb : v≠b) : G.Adj v a ↔ G.Adj v b := by
  by_cases ab : a=b
  · rw [ab]
  by_cases eq : v=u
  · subst v
    exact iff_of_false ua.2 ub.2
  by_cases uv : G.Adj u v
  · have A := nonneighbor_clique G discon claw ua ub ab
    refine ⟨fun va=>?_,fun vb=>?_⟩
    · by_contra h
      exact ub.2 (cograph _ _ _ _ uv va A ua.2 h)
    · by_contra h
      exact ua.2 (cograph _ _ _ _ uv vb A.symm ub.2 h)
  · have rv : Gᶜ.Adj u v := ⟨fun z=>eq z.symm,uv⟩
    exact iff_of_true (nonneighbor_clique G discon claw rv ua va)
      (nonneighbor_clique G discon claw rv ub vb)

omit [Fintype V] [DecidableRel G.Adj] in
theorem two_centers {S : Finset V} {a b : V} (ha : a∈S) (hb : b∈S)
    (adj : G.Adj a b)
    (reach : ∀ c∈S,c=a ∨ G.Adj a c ∨ G.Adj b c) :
    (G.induce (S : Set V)).Connected := by
  let A : (S : Set V) := ⟨a,ha⟩
  let B : (S : Set V) := ⟨b,hb⟩
  have AB : (G.induce (S : Set V)).Adj A B := adj
  let _ : Nonempty (S : Set V) := ⟨A⟩
  have h (c : (S : Set V)) : (G.induce (S : Set V)).Reachable A c := by
    rcases reach c.val c.prop with eq|e|e
    · have h : c=A := Subtype.ext eq
      rw [h]
    · exact (show (G.induce (S : Set V)).Adj A c from e).reachable
    · exact AB.reachable.trans (show (G.induce (S : Set V)).Adj B c from e).reachable
  exact ⟨fun x y=>(h x).symm.trans (h y)⟩

theorem two_white_schedule {a b d v : V} (ab : a≠b) (ad : G.Adj a d)
    (bd : b≠d) (off : ¬G.Adj a b)
    (vb : G.Adj v b)
    (blueV : v≠d → v≠b → v∈(univ : Finset V)\{b,d})
    (conn : (G.induce (((univ : Finset V)\{b,d} : Finset V) : Set V)).Connected) :
    ∃ S : Finset V,ConnectedForces G S ∧ S.card=Fintype.card V-2 := by
  classical
  let S := (univ : Finset V)\{b,d}
  have mem (x : V) : x∈S ↔ x≠b∧x≠d := by simp [S]
  have first : Blue G S 1 d :=
    Or.inr ⟨a,(mem a).mpr ⟨ab,ad.ne⟩,ad,fun w aw nw=>by
      by_contra e
      have wb : w≠b := fun f=>off (f ▸ aw)
      exact nw ((mem w).mpr ⟨wb,e⟩)⟩
  have vBlue : Blue G S 1 v := by
    by_cases q : v=d
    · exact q.symm ▸ first
    · exact Or.inl (blueV q vb.ne)
  have second : Blue G S 2 b :=
    Or.inr ⟨v,vBlue,vb,fun w _ nw=>by
      by_contra e
      by_cases q : w=d
      · exact nw (q.symm ▸ first)
      · exact nw (Or.inl ((mem w).mpr ⟨e,q⟩))⟩
  have card : S.card=Fintype.card V-2 := by
    simp [S,card_sdiff_of_subset (subset_univ _),card_pair bd]
  refine ⟨S,⟨conn,?_⟩,card⟩
  intro w
  by_cases h : w=b
  · exact ⟨2,h.symm ▸ second⟩
  · by_cases j : w=d
    · exact ⟨1,j.symm ▸ first⟩
    · exact ⟨0,(mem w).mpr ⟨h,j⟩⟩

theorem noncomplete_upper (discon : ∃ a b,¬Gᶜ.Reachable a b) (claw : ClawFree G)
    (notComplete : ∃ a b,Gᶜ.Adj a b) :
    ∃ S : Finset V,ConnectedForces G S ∧ S.card=Fintype.card V-2 := by
  classical
  obtain ⟨a,b,ab⟩ := notComplete
  obtain ⟨x,ax⟩ := outside_at G discon a
  have axG := cross_adj G ax
  have bxG := cross_adj G (fun r=>ax (ab.reachable.trans r))
  have create {u w : V} {S : Finset V} (hu : u∈S) (hw : w∈S)
      (uC : Gᶜ.Reachable a u) (wO : ¬Gᶜ.Reachable a w) :
      (G.induce (S : Set V)).Connected := by
    apply two_centers G hu hw (cross_adj G (fun p=>wO (uC.trans p)))
    intro z _
    by_cases ins : Gᶜ.Reachable a z
    · exact Or.inr (Or.inr (cross_adj G (fun h=>wO (ins.trans h.symm))))
    · exact Or.inr (Or.inl (cross_adj G (fun h=>ins (uC.trans h))))
  by_cases others : ∃ c,c≠a ∧ c≠b ∧ Gᶜ.Adj a c
  · obtain ⟨c,ca,cb,ac⟩ := others
    let S := (univ : Finset V)\{a,c}
    have hs (z : V) : z∈S ↔ z≠a∧z≠c := by simp [S]
    have bS : b∈S := (hs b).mpr ⟨ab.1.symm,cb.symm⟩
    have xS : x∈S := (hs x).mpr ⟨axG.ne.symm,(cross_adj G (fun r=>ax (ac.reachable.trans r))).ne.symm⟩
    have conn := create bS xS ab.reachable ax
    have bc := nonneighbor_clique G discon claw ab ac cb.symm
    exact two_white_schedule G ab.1.symm bc ca.symm (fun e=>ab.2 e.symm) axG.symm (fun _ _=>xS) conn
  · push Not at others
    let S := (univ : Finset V)\{b,x}
    have ha : a∈S := by simp [S,ab.1,axG.ne]
    have con : (G.induce (S : Set V)).Connected := by
      apply center_connected G ha
      intro z hz za
      have zb : z≠b := fun h=>((mem_sdiff.mp hz).2) (mem_insert.mpr (Or.inl h))
      by_contra h
      exact others z za zb ⟨za.symm,h⟩
    exact two_white_schedule G ab.1 axG bxG.ne ab.2 bxG.symm (fun h _=>(h rfl).elim) con

#print axioms nonneighbor_twins
#print axioms noncomplete_upper
end PlanarComplementForcing
