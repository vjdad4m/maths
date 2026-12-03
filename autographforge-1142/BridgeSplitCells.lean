import MarkedInternalBridges
import Mathlib.Data.List.Pairwise

/-! Simultaneously cutting a finite marked bridge set yields an exact cell accounting. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem divide_marked_with_subsets {A : Finset V} {u v : V} (S : Cut G A u v)
    {E : Finset (Sym2 V)} (marks : ∀ e∈E,Marked G A e) (eIn : s(u,v)∈E) :
    ∃ L R : Finset (Sym2 V), L.card+R.card+1=E.card ∧ L⊆E ∧ R⊆E ∧
      (∀ e∈L,Marked G S.left e) ∧ (∀ e∈R,Marked G (A\S.left) e) := by
  let O := E.erase s(u,v)
  let L := O.filter (inside S.left)
  let R := O.filter (fun x=>¬inside S.left x)
  have sizes : L.card+R.card+1=E.card := by
    change (O.filter (inside S.left)).card+(O.filter (fun x=>¬inside S.left x)).card+1=E.card
    rw [Finset.card_filter_add_card_filter_not,card_erase_add_one eIn]
  refine ⟨L,R,sizes,?_,?_,?_,?_⟩
  · intro e h
    exact mem_of_mem_erase (mem_filter.mp h).1
  · intro e h
    exact mem_of_mem_erase (mem_filter.mp h).1
  · intro x t
    have m := mem_filter.mp t
    exact marked_restrict G S.sub (marks x (mem_of_mem_erase m.1)) m.2
  · intro x t
    have m := mem_filter.mp t
    have m0 := marks x (mem_of_mem_erase m.1)
    have ne : x≠s(u,v) := ne_of_mem_erase m.1
    have r := (other_inside_one_shore G S m0 ne).resolve_left m.2
    exact marked_restrict G (fun _ h=>(mem_sdiff.mp h).1) m0 r

structure Cells (A : Finset V) (E : Finset (Sym2 V)) where
  pieces : List (Finset V)
  length_eq : pieces.length=E.card+1
  size_sum : (pieces.map Finset.card).sum=A.card
  port_sum : (pieces.map (crossing G)).sum=crossing G A+2*E.card
  positive : ∀ B∈pieces,B.Nonempty ∧ 0<crossing G B
  cover : ∀ a,a∈A ↔ ∃ B∈pieces,a∈B
  disjoint : pieces.Pairwise Disjoint
  glues : (∀ B∈pieces,(G.induce (B : Set V)).Connected) → (G.induce (A : Set V)).Connected
  stays : ∀ a∈A,∀ b∈A,G.Adj a b→s(a,b)∉E→∃ B∈pieces,a∈B ∧ b∈B

theorem Cells.subset {A : Finset V} {E : Finset (Sym2 V)} (C : Cells G A E) {B : Finset V} (b : B∈C.pieces) :
    B⊆A := fun a ha => (C.cover a).mpr ⟨B,b,ha⟩

theorem split_cells {A : Finset V} (has : A.Nonempty) (pos : 0<crossing G A)
    {E : Finset (Sym2 V)} (marks : ∀ e∈E,Marked G A e) : Nonempty (Cells G A E) := by
  have build (n : ℕ) : ∀ {A : Finset V} {E : Finset (Sym2 V)}, E.card=n→
      A.Nonempty→0<crossing G A→(∀ e∈E,Marked G A e)→Nonempty (Cells G A E) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A E en has pos marks
      by_cases nonempty : E.Nonempty
      · obtain ⟨e,ee⟩ := nonempty
        obtain ⟨u,v,uv,br,rfl⟩ := marks e ee
        obtain ⟨B⟩ := split G uv br
        obtain ⟨pL,pR,ports⟩ := crossing_split G B
        obtain ⟨L,R,eqCount,subL,subR,mL,mR⟩ := divide_marked_with_subsets G B marks ee
        obtain ⟨CL⟩ := ih L.card (by omega) rfl ⟨u.val,B.xLeft⟩ pL mL
        obtain ⟨CR⟩ := ih R.card (by omega) rfl ⟨v.val,B.yRight⟩ pR mR
        refine ⟨⟨CL.pieces++CR.pieces,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
        · simp only [List.length_append,CL.length_eq,CR.length_eq]; omega
        · simp only [List.map_append,List.sum_append,CL.size_sum,CR.size_sum]
          have h := card_sdiff_add_card_eq_card B.sub
          omega
        · simp only [List.map_append,List.sum_append,CL.port_sum,CR.port_sum]
          omega
        · intro Q q
          rcases List.mem_append.mp q with h|h
          · exact CL.positive Q h
          · exact CR.positive Q h
        · intro a
          constructor
          · intro aA
            by_cases ab : a∈B.left
            · obtain ⟨Q,q,aq⟩ := (CL.cover a).mp ab
              exact ⟨Q,List.mem_append_left _ q,aq⟩
            · obtain ⟨Q,q,aq⟩ := (CR.cover a).mp (mem_sdiff.mpr ⟨aA,ab⟩)
              exact ⟨Q,List.mem_append_right _ q,aq⟩
          · rintro ⟨Q,q,aq⟩
            rcases List.mem_append.mp q with h|h
            · exact B.sub ((CL.cover a).mpr ⟨Q,h,aq⟩)
            · exact (mem_sdiff.mp ((CR.cover a).mpr ⟨Q,h,aq⟩)).1
        · apply List.pairwise_append.mpr
          refine ⟨CL.disjoint,CR.disjoint,?_⟩
          intro l hl r hr
          apply Finset.disjoint_left.mpr
          intro a al ar
          exact (mem_sdiff.mp (CR.subset G hr ar)).2 (CL.subset G hl al)
        · intro all
          have lc := CL.glues (fun Q h=>all Q (List.mem_append_left _ h))
          have rc := CR.glues (fun Q h=>all Q (List.mem_append_right _ h))
          let ln (x : (B.left : Set V)) : (A : Set V) := ⟨x.val,B.sub x.prop⟩
          let rn (x : ((A\B.left : Finset V) : Set V)) : (A : Set V) :=
            ⟨x.val,(mem_sdiff.mp x.prop).1⟩
          let Lf : G.induce (B.left : Set V) →g G.induce (A : Set V) :=
            ⟨ln,fun h=>h⟩
          let Rf : G.induce ((A\B.left : Finset V) : Set V) →g G.induce (A : Set V) :=
            ⟨rn,fun h=>h⟩
          have fromU (x : (A : Set V)) : (G.induce (A : Set V)).Reachable u x := by
            by_cases h : x.val∈B.left
            · exact (lc ⟨u.val,B.xLeft⟩ ⟨x.val,h⟩).map Lf
            · have xx : x.val∈A\B.left := mem_sdiff.mpr ⟨x.prop,h⟩
              have p : (G.induce (A : Set V)).Reachable v x :=
                (rc ⟨v.val,B.yRight⟩ ⟨x.val,xx⟩).map Rf
              exact uv.reachable.trans p
          let _ : Nonempty (A : Set V) := ⟨u⟩
          exact ⟨fun a b=>(fromU a).symm.trans (fromU b)⟩
        · intro a aA b bA ab leave
          by_cases la : a∈B.left
          · by_cases lb : b∈B.left
            · obtain ⟨Q,h,Qa,Qb⟩ := CL.stays a la b lb ab (fun h=>leave (subL h))
              exact ⟨Q,List.mem_append_left _ h,Qa,Qb⟩
            · obtain ⟨ea,eb⟩ := B.uniqueCross a la b (mem_sdiff.mpr ⟨bA,lb⟩) ab
              exact False.elim (leave (by rwa [ea,eb]))
          · by_cases lb : b∈B.left
            · obtain ⟨eb,ea⟩ := B.uniqueCross b lb a (mem_sdiff.mpr ⟨aA,la⟩) ab.symm
              exact False.elim (leave (by rwa [ea,eb,Sym2.eq_swap]))
            · obtain ⟨Q,h,Qa,Qb⟩ := CR.stays a (mem_sdiff.mpr ⟨aA,la⟩)
                b (mem_sdiff.mpr ⟨bA,lb⟩) ab (fun h=>leave (subR h))
              exact ⟨Q,List.mem_append_right _ h,Qa,Qb⟩
      · have e : E=∅ := not_nonempty_iff_eq_empty.mp nonempty
        subst E
        refine ⟨⟨[A],?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
        · simp
        · simp
        · simp
        · simpa using And.intro has pos
        · intro a
          simp
        · simp
        · intro all; exact all A (by simp)
        · intro a aA b bA _ _; exact ⟨A,by simp,aA,bA⟩
  exact build E.card rfl has pos marks

#print axioms split_cells
end CubicAttachment.BridgeWeight
