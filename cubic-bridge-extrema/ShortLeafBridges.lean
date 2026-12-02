import ExtremalBridgeCounts

/-! Any internal bridge in an odd one-exit region requires a second
one-exit piece and another six vertices. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicLocalCut CubicAttachment
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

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

theorem two_exits_needs_four (cub : ∀x,G.degree x=3) {S : Finset V}
    (non : S.Nonempty) (two : crossing G S≤2) : 4≤S.card := by
  classical
  have pos := card_pos.mpr non
  have one (x : V) (xS : x∈S) : S.card+(boundary G S x).card≥4 := by
    have sub : (G.neighborFinset x)∩S⊆S.erase x := by
      intro y mem
      obtain ⟨nb,ys⟩ := mem_inter.mp mem
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp nb).ne.symm,ys⟩
    have h := card_le_card sub
    rw [card_erase_of_mem xS] at h
    have T := card_sdiff_add_card_inter (G.neighborFinset x) S
    rw [card_neighborFinset_eq_degree,cub] at T
    change (boundary G S x).card+((G.neighborFinset x)∩S).card=3 at T
    omega
  have small : S.card*(4-S.card)≤crossing G S := by
    have h : (∑ _x∈S,(4-S.card))≤∑ x∈S,(boundary G S x).card :=
      sum_le_sum (fun x hx=>by have := one x hx; omega)
    simpa [crossing] using h
  by_contra! h
  have E : S.card=1∨S.card=2∨S.card=3 := by omega
  rcases E with h|h|h <;> rw [h] at small <;> omega

theorem two_exits_needs_six (cub : ∀x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {S : Finset V} (non : S.Nonempty) (two : crossing G S=2) : 6≤S.card := by
  classical
  have min := two_exits_needs_four G cub non (by omega : crossing G S≤2)
  have parity := crossing_parity G cub S
  by_contra! h
  have card : S.card=4 := by omega
  have existsZero : ∃ x∈S,(boundary G S x).card=0 := by
    by_contra! z
    have low : (∑ _x∈S,1)≤∑ x∈S,(boundary G S x).card :=
      sum_le_sum (fun x hx=>by have := z x hx; omega)
    rw [←show crossing G S=∑ x∈S,(boundary G S x).card from rfl, two] at low
    simp [card] at low
  obtain ⟨x,xS,zero⟩ := existsZero
  have degInside (y : V) : (boundary G S y).card+((G.neighborFinset y)∩S).card=3 := by
    have T := card_sdiff_add_card_inter (G.neighborFinset y) S
    rw [card_neighborFinset_eq_degree,cub] at T
    exact T
  have covers : (G.neighborFinset x)∩S=S.erase x := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y mem
      obtain ⟨nb,ys⟩ := mem_inter.mp mem
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp nb).ne.symm,ys⟩
    · rw [card_erase_of_mem xS,card]
      have D := degInside x
      omega
  have many (y : V) (hy : y∈S.erase x) : 2≤(boundary G S y).card := by
    have xy : G.Adj x y := (G.mem_neighborFinset _ _).mp (mem_inter.mp (covers.symm ▸ hy)).1
    have only : (G.neighborFinset y)∩S⊆{x} := by
      intro z hz
      obtain ⟨nb,zS⟩ := mem_inter.mp hz
      apply mem_singleton.mpr
      by_contra zn
      have xz : G.Adj x z := (G.mem_neighborFinset _ _).mp
        (mem_inter.mp (covers.symm ▸ mem_erase.mpr ⟨zn,zS⟩)).1
      exact tri x y z xy xz ((G.mem_neighborFinset _ _).mp nb)
    have C := card_le_card only
    rw [card_singleton] at C
    have D := degInside y
    omega
  have low : (∑ _y∈S.erase x,2)≤∑ y∈S.erase x,(boundary G S y).card :=
    sum_le_sum (fun y hy=>many y hy)
  have hi : (∑ y∈S.erase x,(boundary G S y).card)≤crossing G S :=
    sum_le_sum_of_subset (erase_subset _ _)
  have z := low.trans hi
  simp [card_erase_of_mem xS,card,two] at z

private theorem pieces_from_split (cub : ∀x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) {A B : Finset V} (sub : B⊆A)
    {p q a b : V} (pA : p∈A) (qout : q∉A) (pB : p∉B) (pq : G.Adj p q)
    (external : ∀ x∈A,∀ y∉A,G.Adj x y→x=p ∧ y=q)
    (aB : a∈B) (bA : b∈A) (bB : b∉B) (ab : G.Adj a b)
    (internal : ∀ x∈B,∀ y∉B,G.Adj x y→x=a∧y=b) :
    crossing G B=1 ∧ Odd B.card ∧ B.card+6≤A.card := by
  classical
  have be : exitPairs G B = {(a,b)} := by
    ext z
    obtain ⟨u,v⟩ := z
    rw [mem_exitPairs,mem_singleton,Prod.mk.injEq]
    exact ⟨fun ⟨e,f,h⟩=>internal u e v f h,fun ⟨rfl,rfl⟩=>⟨aB,bB,ab⟩⟩
  have one : crossing G B=1 := by rw [←exit_count,be,card_singleton]
  let C := A\B
  have nC : C.Nonempty := ⟨p,mem_sdiff.mpr ⟨pA,pB⟩⟩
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
  have qC : 6≤C.card := two_exits_needs_six G cub tri nC exactC
  have r := card_sdiff_add_card_eq_card sub
  change C.card+B.card=A.card at r
  have P := crossing_parity G cub B
  exact ⟨one,⟨B.card/2,by omega⟩,by omega⟩

theorem small_one_exit_has_no_bridge (cub : ∀x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) {L : ℕ}
    (low : ∀ B : Finset V,B.Nonempty→B≠univ→Odd B.card→crossing G B=1→L≤B.card)
    {A : Finset V} (one : crossing G A=1) (small : A.card<L+6) :
    NoBridges (G.induce (A : Set V)) := by
  classical
  obtain ⟨p,pA,q,qout,pq,_,unique⟩ := single_crossing_is_bridge G one
  let H := G.induce (A : Set V)
  let pt : (A : Set V) := ⟨p,pA⟩
  intro u v uv br
  have oriented {x y : (A : Set V)} (xy : H.Adj x y)
      (no : ¬(H.deleteEdges {s(x,y)}).Reachable x y)
      (noP : ¬(H.deleteEdges {s(x,y)}).Reachable x pt) : False := by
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
    have D := pieces_from_split G cub tri sub pA qout pB pq unique xB y.prop yB xy every
    have Z := low B ⟨x.val,xB⟩ (fun e=>qout (sub (e.symm ▸ mem_univ q))) D.2.1 D.1
    omega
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

theorem planar_small_leaf_no_bridge (cub : ∀x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) (size : A.card<15) :
    NoBridges (G.induce (A : Set V)) := by
  apply small_one_exit_has_no_bridge G cub tri (L:=9) _ one size
  intro B _ _ odd cross
  have mn := seven_of_single_crossing G cub tri odd cross
  have ne : B.card≠7 := by
    intro eq
    obtain ⟨f⟩ := PlanarCutBound.seven_cut_subdivision G cub tri eq cross
    exact (PlanarTheorem.geometric_exclusion plane).false f
  obtain ⟨k,hk⟩ := odd
  omega

theorem triangle_free_small_leaf_no_bridge (cub : ∀x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (one : crossing G A=1) (size : A.card<13) :
    NoBridges (G.induce (A : Set V)) := by
  apply small_one_exit_has_no_bridge G cub tri (L:=7) _ one size
  intro B _ _ odd cross
  exact seven_of_single_crossing G cub tri odd cross

#print axioms two_exits_needs_six
#print axioms triangle_free_small_leaf_no_bridge
#print axioms small_one_exit_has_no_bridge
#print axioms planar_small_leaf_no_bridge
end CubicExtremalCut
