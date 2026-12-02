import CubicLocalCut

/-! Extract the two shores behind an internal bridge of a one-exit induced piece.
Adapted from the lower-bound argument in cubic-bridge-extrema/ShortLeafBridges.lean. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def exitPairs (S : Finset V) : Finset (V×V) :=
  S.biUnion (fun x=>(boundary G S x).image (Prod.mk x))

theorem mem_exitPairs (S : Finset V) (x y : V) :
    (x,y)∈exitPairs G S ↔ x∈S ∧ y∉S ∧ G.Adj x y := by
  constructor
  · intro h
    obtain ⟨a,hs,h⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,e⟩ := mem_image.mp h
    have H := Prod.mk.inj e
    simpa [H.1,H.2,boundary,mem_sdiff,mem_neighborFinset,and_comm,and_left_comm] using And.intro hs hb
  · rintro ⟨xs,ys,xy⟩
    exact mem_biUnion.mpr ⟨x,xs,mem_image.mpr ⟨y,
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,ys⟩,rfl⟩⟩

theorem exit_count (S : Finset V) : (exitPairs G S).card=crossing G S := by
  unfold exitPairs crossing
  rw [card_biUnion]
  · exact sum_congr rfl fun x _=>card_image_of_injective _ fun _ _ h=>congrArg Prod.snd h
  · intro x _ y _ ne
    change Disjoint ((boundary G S x).image (Prod.mk x)) ((boundary G S y).image (Prod.mk y))
    rw [Finset.disjoint_left]
    intro p xp yp
    obtain ⟨a,_,h⟩ := mem_image.mp xp
    obtain ⟨b,_,g⟩ := mem_image.mp yp
    exact ne (congrArg Prod.fst (h.trans g.symm))

private theorem crossings_of_split {A B : Finset V} (sub : B⊆A)
    {p q a b : V} (pA : p∈A) (qout : q∉A) (pB : p∉B) (pq : G.Adj p q)
    (external : ∀ x∈A,∀ y∉A,G.Adj x y→x=p ∧ y=q)
    (aB : a∈B) (bA : b∈A) (bB : b∉B) (ab : G.Adj a b)
    (internal : ∀ x∈B,∀ y∉B,G.Adj x y→x=a∧y=b) :
    crossing G B=1 ∧ crossing G (A\B)=2 := by
  classical
  have be : exitPairs G B = {(a,b)} := by
    ext z
    obtain ⟨u,v⟩ := z
    rw [mem_exitPairs,mem_singleton,Prod.mk.injEq]
    exact ⟨fun ⟨e,f,h⟩=>internal u e v f h,fun ⟨rfl,rfl⟩=>⟨aB,bB,ab⟩⟩
  have one : crossing G B=1 := by rw [←exit_count,be,card_singleton]
  let C := A\B
  have subC : exitPairs G C⊆{(p,q),(b,a)} := by
    rintro ⟨x,y⟩ hv
    obtain ⟨xC,notC,xy⟩ := (mem_exitPairs G C x y).mp hv
    obtain ⟨xA,xB⟩ := mem_sdiff.mp xC
    by_cases yA : y∈A
    · have yB : y∈B := by by_contra yB; exact notC (mem_sdiff.mpr ⟨yA,yB⟩)
      obtain ⟨rfl,rfl⟩ := internal y yB x xB xy.symm
      exact mem_insert_of_mem (mem_singleton_self _)
    · obtain ⟨rfl,rfl⟩ := external x xA y yA xy
      exact mem_insert_self _ _
  have eqC : exitPairs G C={(p,q),(b,a)} := by
    refine Subset.antisymm subC ?_
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact (mem_exitPairs G C p q).mpr
        ⟨mem_sdiff.mpr ⟨pA,pB⟩,fun h=>qout (mem_sdiff.mp h).1,pq⟩
    · obtain rfl := mem_singleton.mp hz
      exact (mem_exitPairs G C b a).mpr
        ⟨mem_sdiff.mpr ⟨bA,bB⟩,fun h=>(mem_sdiff.mp h).2 aB,ab.symm⟩
  have ne : (p,q)∉({(b,a)} : Finset (V×V)) := by
    intro h
    have eq : q=a := congrArg Prod.snd (mem_singleton.mp h)
    exact qout (eq.symm ▸ sub aB)
  have exactC : crossing G C=2 := by rw [←exit_count,eqC,card_insert_of_notMem ne,card_singleton]
  exact ⟨one,exactC⟩

structure Split (A : Finset V) where
  B : Finset V
  subset : B⊆A
  a : V
  b : V
  outer : V
  exterior : V
  aB : a∈B
  bRest : b∈A\B
  portRest : outer∈A\B
  exteriorOut : exterior∉A
  bridgeAdj : G.Adj a b
  exteriorAdj : G.Adj outer exterior
  onlyBridge : ∀ x∈B,∀ y∉B,G.Adj x y→x=a∧y=b
  onlyExterior : ∀ x∈A,∀ y∉A,G.Adj x y→x=outer∧y=exterior
  oneExit : crossing G B=1
  twoExits : crossing G (A\B)=2

theorem internal_bridge_splits_one_exit {A : Finset V} (one : crossing G A=1)
    {u v : (A : Set V)} (uv : (G.induce (A : Set V)).Adj u v)
    (br : (G.induce (A : Set V)).IsBridge s(u,v)) : Nonempty (Split G A) := by
  rw [SimpleGraph.isBridge_iff] at br
  classical
  obtain ⟨p,pA,q,qout,pq,_,unique⟩ := single_crossing_is_bridge G one
  let H := G.induce (A : Set V)
  let pt : (A : Set V) := ⟨p,pA⟩
  have oriented {x y : (A : Set V)} (xy : H.Adj x y)
      (no : ¬(H.deleteEdges {s(x,y)}).Reachable x y)
      (noP : ¬(H.deleteEdges {s(x,y)}).Reachable x pt) : Nonempty (Split G A) := by
    let J := H.deleteEdges {s(x,y)}
    let pool := (univ : Finset ↥(A:Set V)).filter (J.Reachable x)
    let B := pool.image Subtype.val
    have sub : B⊆A := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact b.prop
    have equiv (a : (A : Set V)) : a.val∈B ↔ J.Reachable x a := by
      constructor
      · intro hv
        obtain ⟨b,hm,eq⟩ := mem_image.mp hv
        exact (Subtype.ext eq) ▸ (mem_filter.mp hm).2
      · intro r
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,r⟩,rfl⟩
    have pB : p∉B := fun h=>noP ((equiv pt).mp h)
    have xB : x.val∈B := (equiv x).mpr .rfl
    have yB : y.val∉B := fun h=>no ((equiv y).mp h)
    have every (a : V) (aB : a∈B) (b : V) (bB : b∉B) (ab : G.Adj a b) :
        a=x.val ∧ b=y.val := by
      have aA := sub aB
      have bA : b∈A := by
        by_contra h
        have r := (unique a aA b h ab).1
        exact pB (r ▸ aB)
      let a' : (A : Set V) := ⟨a,aA⟩
      let b' : (A : Set V) := ⟨b,bA⟩
      have ha := (equiv a').mp aB
      have e : s(a',b')=s(x,y) := by
        by_contra noEdge
        have step : J.Adj a' b' := deleteEdges_adj.mpr ⟨ab,fun h=>noEdge (Set.mem_singleton_iff.mp h)⟩
        exact bB ((equiv b').mpr (ha.trans step.reachable))
      rcases (Sym2.mk_eq_mk_iff (p:=(a',b')) (q:=(x,y))).mp e with e|e
      · exact ⟨congrArg Subtype.val (congrArg Prod.fst e),congrArg Subtype.val (congrArg Prod.snd e)⟩
      · have P : a=y.val := congrArg Subtype.val (congrArg Prod.fst e)
        exact (yB (P ▸ aB)).elim
    have D := crossings_of_split G sub pA qout pB pq unique xB y.prop yB xy every
    exact ⟨{
      B := B
      subset := sub
      a := x.val
      b := y.val
      outer := p
      exterior := q
      aB := xB
      bRest := mem_sdiff.mpr ⟨y.prop,yB⟩
      portRest := mem_sdiff.mpr ⟨pA,pB⟩
      exteriorOut := qout
      bridgeAdj := xy
      exteriorAdj := pq
      onlyBridge := every
      onlyExterior := unique
      oneExit := D.1
      twoExits := D.2 }⟩
  by_cases P : (H.deleteEdges {s(u,v)}).Reachable u pt
  · apply oriented uv.symm
    · intro R
      apply br
      rw [Sym2.eq_swap] at R
      exact R.symm
    · intro R
      apply br
      rw [Sym2.eq_swap] at R
      exact P.trans R.symm
  · exact oriented uv br P


#print axioms internal_bridge_splits_one_exit
end CubicAttachment.BridgeShore
