import BridgeShoreSplit

/-! Splitting any region, not necessarily a one-exit region, at an internal bridge. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut BridgeShore
open scoped Sym2
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Cut (A : Finset V) (x y : V) where
  left : Finset V
  sub : left⊆A
  xLeft : x∈left
  yRight : y∈A\left
  adj : G.Adj x y
  uniqueCross : ∀ a∈left,∀ b∈A\left,G.Adj a b→a=x∧b=y

theorem split {A : Finset V} {u v : (A : Set V)} (uv : (G.induce (A : Set V)).Adj u v)
    (br : (G.induce (A : Set V)).IsBridge s(u,v)) : Nonempty (Cut G A u.val v.val) := by
  classical
  let H := G.induce (A : Set V)
  let J := H.deleteEdges {s(u,v)}
  let pool := (univ : Finset ↥(A:Set V)).filter (J.Reachable u)
  let B := pool.image Subtype.val
  have sub : B⊆A := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact b.prop
  have equiv (a : (A : Set V)) : a.val∈B ↔ J.Reachable u a := by
    constructor
    · intro hv
      obtain ⟨b,hm,eq⟩ := mem_image.mp hv
      exact (Subtype.ext eq) ▸ (mem_filter.mp hm).2
    · intro r
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,r⟩,rfl⟩
  have xB : u.val∈B := (equiv u).mpr .rfl
  have yB : v.val∉B := fun h=>(SimpleGraph.isBridge_iff.mp br) ((equiv v).mp h)
  refine ⟨⟨B,sub,xB,mem_sdiff.mpr ⟨v.prop,yB⟩,uv,?_⟩⟩
  intro a aB b hb ab
  obtain ⟨bA,bB⟩ := mem_sdiff.mp hb
  let a' : (A : Set V) := ⟨a,sub aB⟩
  let b' : (A : Set V) := ⟨b,bA⟩
  have ha := (equiv a').mp aB
  have E : s(a',b')=s(u,v) := by
    by_contra noEdge
    have step : J.Adj a' b' := deleteEdges_adj.mpr ⟨ab,fun h=>noEdge (Set.mem_singleton_iff.mp h)⟩
    exact bB ((equiv b').mpr (ha.trans step.reachable))
  rcases (Sym2.mk_eq_mk_iff (p:=(a',b')) (q:=(u,v))).mp E with e|e
  · exact ⟨congrArg Subtype.val (congrArg Prod.fst e),congrArg Subtype.val (congrArg Prod.snd e)⟩
  · have P : a=v.val := congrArg Subtype.val (congrArg Prod.fst e)
    exact (yB (P ▸ aB)).elim

theorem crossing_split {A : Finset V} {u v : V} (S : Cut G A u v) :
    0<crossing G S.left ∧ 0<crossing G (A\S.left) ∧
    crossing G S.left + crossing G (A\S.left)=crossing G A+2 := by
  let B := S.left
  let C := A\B
  have b_uv : (u,v)∈exitPairs G B := (mem_exitPairs G B u v).mpr
    ⟨S.xLeft,(mem_sdiff.mp S.yRight).2,S.adj⟩
  have c_vu : (v,u)∈exitPairs G C := (mem_exitPairs G C v u).mpr
    ⟨S.yRight,fun h=>(mem_sdiff.mp h).2 S.xLeft,S.adj.symm⟩
  have dlr : Disjoint (exitPairs G B) (exitPairs G C) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ hB hC
    exact (mem_sdiff.mp ((mem_exitPairs G C _ _).mp hC).1).2
      ((mem_exitPairs G B _ _).mp hB).1
  let pair : Finset (V × V) := {(u,v),(v,u)}
  have ne : (u,v)≠(v,u) := fun h=>S.adj.ne (congrArg Prod.fst h)
  have cPair : pair.card=2 := card_pair ne
  have dR : Disjoint (exitPairs G A) pair := by
    apply Finset.disjoint_left.mpr
    intro e hA hP
    rcases mem_insert.mp hP with rfl|e
    · exact ((mem_exitPairs G A _ _).mp hA).2.1 (mem_sdiff.mp S.yRight).1
    · obtain rfl := mem_singleton.mp e
      exact ((mem_exitPairs G A _ _).mp hA).2.1 (S.sub S.xLeft)
  have E : exitPairs G B∪exitPairs G C=exitPairs G A∪pair := by
    ext e
    obtain ⟨a,b⟩ := e
    simp only [mem_union]
    constructor
    · rintro (L|R)
      · obtain ⟨aB,bB,ab⟩ := (mem_exitPairs G B a b).mp L
        by_cases bA : b∈A
        · obtain ⟨rfl,rfl⟩ := S.uniqueCross a aB b (mem_sdiff.mpr ⟨bA,bB⟩) ab
          exact Or.inr (mem_insert_self _ _)
        · exact Or.inl ((mem_exitPairs G A _ _).mpr ⟨S.sub aB,bA,ab⟩)
      · obtain ⟨aC,bC,ab⟩ := (mem_exitPairs G C a b).mp R
        by_cases bA : b∈A
        · have bB : b∈B := by by_contra no; exact bC (mem_sdiff.mpr ⟨bA,no⟩)
          obtain ⟨rfl,rfl⟩ := S.uniqueCross b bB a aC ab.symm
          exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
        · exact Or.inl ((mem_exitPairs G A _ _).mpr ⟨(mem_sdiff.mp aC).1,bA,ab⟩)
    · rintro (out|inPair)
      · obtain ⟨aA,bA,ab⟩ := (mem_exitPairs G A a b).mp out
        by_cases aB : a∈B
        · exact Or.inl ((mem_exitPairs G B _ _).mpr ⟨aB,fun h=>bA (S.sub h),ab⟩)
        · exact Or.inr ((mem_exitPairs G C _ _).mpr
            ⟨mem_sdiff.mpr ⟨aA,aB⟩,fun h=>bA (mem_sdiff.mp h).1,ab⟩)
      · rcases mem_insert.mp inPair with e|e
        · exact Or.inl (e.symm ▸ b_uv)
        · exact Or.inr ((mem_singleton.mp e).symm ▸ c_vu)
  have n := congrArg Finset.card E
  rw [card_union_of_disjoint dlr,card_union_of_disjoint dR,cPair,exit_count,exit_count,exit_count] at n
  have cb := card_pos.mpr ⟨(u,v),b_uv⟩
  have cc := card_pos.mpr ⟨(v,u),c_vu⟩
  rw [exit_count] at cb cc
  exact ⟨cb,cc,n⟩

#print axioms split
#print axioms crossing_split
end CubicAttachment.BridgeWeight
