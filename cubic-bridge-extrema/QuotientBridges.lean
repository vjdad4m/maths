import CutSimpleQuotient

/-! Edges between fibers lift quotient bridges when there is a unique
underlying edge in each of the relevant fibers. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicCutQuotient CubicOddDeficiency CubicLocalCut
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

theorem lift_bridge {V W : Type*} (G : SimpleGraph V) (f : V→W) {a b : V}
    (unique : ∀ x y,G.Adj x y → s(f x,f y)=s(f a,f b) → s(x,y)=s(a,b))
    (hQ : (Collapse G f).IsBridge s(f a,f b)) : G.IsBridge s(a,b) := by
  intro r
  obtain ⟨p⟩ := r
  have move {x y : V} (q : (G.deleteEdges {s(a,b)}).Walk x y) :
      ((Collapse G f).deleteEdges {s(f a,f b)}).Reachable (f x) (f y) := by
    induction q with
    | nil => exact .rfl
    | @cons u v w e _ ih =>
      by_cases obs : f u=f v
      · exact obs ▸ ih
      · have ge := (deleteEdges_adj.mp e).1
        have edge : (Collapse G f).Adj (f u) (f v) := ⟨obs,u,v,ge,rfl,rfl⟩
        have de : ((Collapse G f).deleteEdges {s(f a,f b)}).Adj (f u) (f v) :=
          deleteEdges_adj.mpr ⟨edge,fun z=>
            (deleteEdges_adj.mp e).2 (Set.mem_singleton_iff.mpr (unique _ _ ge (Set.mem_singleton_iff.mp z)))⟩
        exact de.reachable.trans ih
  exact hQ (move p)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem out_region' (S : Set V) {v : V} (out : v∉S) :
    v∈region G S ((Deleted G S).coe.connectedComponentMk ⟨v,⟨by simp,out⟩⟩) :=
  (region_spec G S _ v).mpr ⟨⟨v,⟨by simp,out⟩⟩,by simp,rfl⟩

private theorem projection_unique (S : Set V)
    (pieces : ∀ c : CC G S, (region G S c).card=1∨crossing G (region G S c)=1)
    {a b x y : V} (as : a∈S) (bs : b∉S) (xs : x∈S) (ys : y∉S)
    (ab : G.Adj a b) (xy : G.Adj x y)
    (same : s(cutMap G S a,cutMap G S b)=s(cutMap G S x,cutMap G S y)) : s(a,b)=s(x,y) := by
  have cut_in {v : V} (hv : v∈S) : cutMap G S v=Sum.inl ⟨v,hv⟩ := by simp [cutMap,hv]
  have cut_out {v : V} (hv : v∉S) :
      cutMap G S v=Sum.inr ((Deleted G S).coe.connectedComponentMk ⟨v,⟨by simp,hv⟩⟩) := by
    simp [cutMap,hv]
  rcases (Sym2.mk_eq_mk_iff (p:=(cutMap G S a,cutMap G S b))
      (q:=(cutMap G S x,cutMap G S y))).mp same with e|e
  · have e1 : cutMap G S a=cutMap G S x := congrArg Prod.fst e
    rw [cut_in as,cut_in xs] at e1
    have ax : a=x := congrArg Subtype.val (Sum.inl.inj e1)
    subst x
    have e2 : cutMap G S b=cutMap G S y := congrArg Prod.snd e
    rw [cut_out bs,cut_out ys] at e2
    let c := (Deleted G S).coe.connectedComponentMk ⟨b,⟨by simp,bs⟩⟩
    have bC : b∈region G S c := out_region' G S bs
    have ey : c=(Deleted G S).coe.connectedComponentMk ⟨y,⟨by simp,ys⟩⟩ := Sum.inr.inj e2
    have yC : y∈region G S c := by rw [ey]; exact out_region' G S ys
    have by' : b=y := by
      rcases pieces c with h|h
      · obtain ⟨q,hq⟩ := card_eq_one.mp h
        rw [hq,mem_singleton] at bC yC
        exact bC.trans yC.symm
      · have ao : a∉region G S c := fun h=>region_out G S c h as
        obtain ⟨_,_,_,_,_,_,unique⟩ := single_crossing_is_bridge G h
        exact (unique b bC a ao ab.symm).1.trans (unique y yC a ao xy.symm).1.symm
    rw [by']
  · have h : cutMap G S a=cutMap G S y := congrArg Prod.fst e
    rw [cut_in as,cut_out ys] at h
    exact (Sum.inl_ne_inr h).elim

theorem cut_bridge_of_quotient_bridge (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b)
    (pieces : ∀ c : CC G S, (region G S c).card=1∨crossing G (region G S c)=1)
    {a b : V} (as : a∈S) (ab : G.Adj a b)
    (qb : (Collapse G (cutMap G S)).IsBridge s(cutMap G S a,cutMap G S b)) :
    G.IsBridge s(a,b) := by
  let f := cutMap G S
  have bs : b∉S := fun t=>indep a as b t ab
  apply lift_bridge G f _ qb
  intro x y xy same
  have fne : f a≠f b := by simp [f,cutMap,as,bs]
  have ne : f x≠f y := by
    intro e
    have h := (Sym2.mk_eq_mk_iff (p:=(f x,f y)) (q:=(f a,f b))).mp same
    rcases h with l|r
    · exact fne ((congrArg Prod.fst l).symm.trans (e.trans (congrArg Prod.snd l)))
    · exact fne ((congrArg Prod.snd r).symm.trans (e.symm.trans (congrArg Prod.fst r)))
  rcases cutMap_touch (G:=G) S xy ne with xs|ys
  · exact (projection_unique G S pieces as bs xs (fun u=>indep x xs y u xy) ab xy same.symm).symm
  · have z : s(f a,f b)=s(f y,f x) := same.symm.trans (Sym2.eq_swap ..)
    exact (Sym2.eq_swap ..).trans
      ((projection_unique G S pieces as bs ys (fun u=>indep y ys x u xy.symm) ab xy.symm z).symm)

theorem cut_edge_bridge_in_tree (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b)
    (pieces : ∀ c : CC G S, (region G S c).card=1∨crossing G (region G S c)=1)
    (tree : (Collapse G (cutMap G S)).IsTree) {a b : V} (as : a∈S) (ab : G.Adj a b) :
    G.IsBridge s(a,b) := by
  let Q := Collapse G (cutMap G S)
  have bs : b∉S := fun u=>indep a as b u ab
  have neq : cutMap G S a≠cutMap G S b := by simp [cutMap,as,bs]
  have adj : Q.Adj (cutMap G S a) (cutMap G S b) := ⟨neq,a,b,ab,rfl,rfl⟩
  have H := (isAcyclic_iff_forall_adj_isBridge (G:=Q)).mp tree.isAcyclic adj
  exact cut_bridge_of_quotient_bridge G S indep pieces as ab H

theorem bridge_count_tree_cut (hG : ∀x,G.degree x=3) (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b)
    (pieces : ∀ c : CC G S, (region G S c).card=1∨crossing G (region G S c)=1)
    (tree : (Collapse G (cutMap G S)).IsTree)
    (inner : ∀ a b,a∉S→b∉S→G.Adj a b→¬G.IsBridge s(a,b)) :
    bridgeCount G=3*S.ncard := by
  classical
  let T (a : V) := (G.neighborFinset a).image (fun b=>s(a,b))
  let C := (vertices S).biUnion T
  have memT (a : V) (e : Sym2 V) : e∈T a ↔ ∃ b,G.Adj a b ∧ e=s(a,b) := by
    constructor
    · intro he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      exact ⟨b,(G.mem_neighborFinset _ _).mp hb,rfl⟩
    · rintro ⟨b,ab,rfl⟩
      exact mem_image_of_mem _ ((G.mem_neighborFinset _ _).mpr ab)
  have fInj (a : V) : Function.Injective (fun b=>s(a,b)) := by
    intro b c e
    rcases (Sym2.mk_eq_mk_iff (p:=(a,b)) (q:=(a,c))).mp e with h|h
    · exact congrArg Prod.snd h
    · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)
  have ct (a : V) : (T a).card=3 := by
    dsimp [T]
    rw [card_image_of_injective _ (fInj a),card_neighborFinset_eq_degree,hG]
  have dj (a b : V) (as : a∈vertices S) (bs : b∈vertices S) (ne : a≠b) : Disjoint (T a) (T b) := by
    rw [Finset.disjoint_left]
    intro e x y
    obtain ⟨c,ac,E⟩ := (memT a e).mp x
    obtain ⟨d,bd,F⟩ := (memT b e).mp y
    rcases (Sym2.mk_eq_mk_iff (p:=(a,c)) (q:=(b,d))).mp (E.symm.trans F) with l|r
    · exact ne (congrArg Prod.fst l)
    · have h : c=b := congrArg Prod.snd r
      exact indep a ((mem_vertices S _).mp as) b ((mem_vertices S _).mp bs) (h ▸ ac)
  have cn : C.card=3*S.ncard := by
    change ((vertices S).biUnion T).card=_
    rw [card_biUnion (fun a as b bs ne=>dj a b as bs ne)]
    simp [ct,Nat.mul_comm]
  have eq : G.edgeFinset.filter G.IsBridge=C := by
    ext e
    constructor
    · intro h
      obtain ⟨ee,be⟩ := mem_filter.mp h
      induction e using Sym2.inductionOn with
      | _ a b =>
        have adj := G.mem_edgeFinset.mp ee
        by_cases as : a∈S
        · exact mem_biUnion.mpr ⟨a,(mem_vertices S _).mpr as,(memT a _).mpr ⟨b,adj,rfl⟩⟩
        by_cases bs : b∈S
        · exact mem_biUnion.mpr ⟨b,(mem_vertices S _).mpr bs,(memT b _).mpr ⟨a,adj.symm,Sym2.eq_swap ..⟩⟩
        exact (inner a b as bs adj be).elim
    · intro h
      obtain ⟨a,ha,eh⟩ := mem_biUnion.mp h
      obtain ⟨b,ab,rfl⟩ := (memT a e).mp eh
      exact mem_filter.mpr ⟨G.mem_edgeFinset.mpr ab,
        cut_edge_bridge_in_tree G S indep pieces tree ((mem_vertices S _).mp ha) ab⟩
  unfold bridgeCount
  rw [eq,cn]

#print axioms bridge_count_tree_cut
end CubicExtremalCut
