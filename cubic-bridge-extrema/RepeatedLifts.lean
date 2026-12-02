import BridgeQuotientExact

/-! A collapsing edge is a bridge precisely when its image is a quotient
bridge and it is the only original edge with that image. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicCutQuotient CubicOddDeficiency CubicLocalCut
open scoped Sym2 Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

theorem bridge_iff_quotient_unique {V W : Type*}
    (G : SimpleGraph V) (f : V→W) {a b : V}
    (fibers : ∀ x y,f x=f y→(G.deleteEdges {s(a,b)}).Reachable x y) :
    G.IsBridge s(a,b) ↔
      (Collapse G f).IsBridge s(f a,f b) ∧
        ∀ x y,G.Adj x y→s(f x,f y)=s(f a,f b)→s(x,y)=s(a,b) := by
  constructor
  · intro br
    refine ⟨quotient_bridge_from_fibers G f fibers br,?_⟩
    intro x y xy same
    by_contra nk
    have e : (G.deleteEdges {s(a,b)}).Adj x y :=
      deleteEdges_adj.mpr ⟨xy,fun z=>nk (Set.mem_singleton_iff.mp z)⟩
    apply br
    rcases (Sym2.mk_eq_mk_iff (p:=(f x,f y)) (q:=(f a,f b))).mp same with h|h
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact (fibers a x h₁.symm).trans (e.reachable.trans (fibers y b h₂))
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact (fibers a y h₂.symm).trans (e.symm.reachable.trans (fibers x b h₁))
  · rintro ⟨br,un⟩
    exact lift_bridge G f un br

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def UniqueProjection (S : Set V) (e : Sym2 V) : Prop :=
  ∀ d ∈ G.edgeSet, Sym2.map (cutMap G S) d=Sym2.map (cutMap G S) e→d=e

def MeetCut (S : Set V) (e : Sym2 V) : Prop := ∃ x∈S,x∈e

theorem meet_cut_pair (S : Set V) (a b : V) :
    MeetCut S s(a,b) ↔ a∈S ∨ b∈S := by
  constructor
  · rintro ⟨x,xS,h⟩
    rcases Sym2.mem_iff.mp h with rfl|rfl
    · exact Or.inl xS
    · exact Or.inr xS
  · rintro (aS|bS)
    · exact ⟨a,aS,Sym2.mem_iff.mpr (Or.inl rfl)⟩
    · exact ⟨b,bS,Sym2.mem_iff.mpr (Or.inr rfl)⟩

theorem tree_cut_bridge_edges (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b)
    (tree : (Collapse G (cutMap G S)).IsTree)
    (inner : ∀ a b,a∉S→b∉S→G.Adj a b→¬G.IsBridge s(a,b)) :
    (G.edgeFinset.filter G.IsBridge) =
      (G.edgeFinset.filter fun e => MeetCut S e ∧ UniqueProjection G S e) := by
  classical
  ext e
  simp only [mem_filter]
  induction e using Sym2.inductionOn with
  | _ a b =>
    by_cases ed : G.Adj a b
    · have E : s(a,b)∈G.edgeFinset := G.mem_edgeFinset.mpr ed
      simp only [E,true_and]
      have orient {x y : V} (xs : x∈S) (xy : G.Adj x y) :
          G.IsBridge s(x,y) ↔ UniqueProjection G S s(x,y) := by
        have ys : y∉S := fun t=>indep x xs y t xy
        have nz : cutMap G S x≠cutMap G S y := by simp [cutMap,xs,ys]
        have qe : (Collapse G (cutMap G S)).Adj (cutMap G S x) (cutMap G S y) :=
          ⟨nz,x,y,xy,rfl,rfl⟩
        have qb := (isAcyclic_iff_forall_isBridge).mp tree.isAcyclic ((Collapse G (cutMap G S)).mem_edgeSet.mpr qe)
        rw [bridge_iff_quotient_unique G (cutMap G S) (cut_fiber_avoids G S xs)]
        simp only [qb,true_and]
        constructor
        · intro un d he eq
          induction d using Sym2.inductionOn with
          | _ u v => exact un u v (G.mem_edgeSet.mp he) (by simpa only [Sym2.map_mk] using eq)
        · intro un x y he eq
          exact un s(x,y) (G.mem_edgeSet.mpr he) (by simpa only [Sym2.map_mk] using eq)
      by_cases aS : a∈S
      · have mem := (meet_cut_pair S a b).mpr (Or.inl aS)
        simpa only [mem,true_and] using orient aS ed
      · by_cases bS : b∈S
        · have mem := (meet_cut_pair S a b).mpr (Or.inr bS)
          simp only [mem,true_and]
          rw [show s(a,b)=s(b,a) from Sym2.eq_swap]
          exact orient bS ed.symm
        · have notMem : ¬MeetCut S s(a,b) := fun h=>((meet_cut_pair S a b).mp h).elim aS bS
          simp [notMem,inner a b aS bS ed]
    · have E : s(a,b)∉G.edgeFinset := fun h=>ed (G.mem_edgeFinset.mp h)
      simp [E]

theorem meet_cut_count (cub : ∀u,G.degree u=3) (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b) :
    (G.edgeFinset.filter (MeetCut S)).card=3*S.ncard := by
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
    rw [card_image_of_injective _ (fInj a),card_neighborFinset_eq_degree,cub]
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
  have eq : G.edgeFinset.filter (MeetCut S)=C := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      constructor
      · intro h
        obtain ⟨ee,me⟩ := mem_filter.mp h
        have adj := G.mem_edgeFinset.mp ee
        rcases (meet_cut_pair S a b).mp me with as|bs
        · exact mem_biUnion.mpr ⟨a,(mem_vertices S _).mpr as,(memT a _).mpr ⟨b,adj,rfl⟩⟩
        · exact mem_biUnion.mpr ⟨b,(mem_vertices S _).mpr bs,(memT b _).mpr ⟨a,adj.symm,Sym2.eq_swap ..⟩⟩
      · intro h
        obtain ⟨a',as,h'⟩ := mem_biUnion.mp h
        obtain ⟨b',ab,e⟩ := (memT a' _).mp h'
        rw [e]
        exact mem_filter.mpr ⟨G.mem_edgeFinset.mpr ab,(meet_cut_pair S _ _).mpr
          (Or.inl ((mem_vertices S _).mp as))⟩
  rw [eq,cn]

theorem tree_cut_bridge_count (cub : ∀u,G.degree u=3) (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b)
    (tree : (Collapse G (cutMap G S)).IsTree)
    (inner : ∀ a b,a∉S→b∉S→G.Adj a b→¬G.IsBridge s(a,b)) :
    bridgeCount G + (G.edgeFinset.filter fun e=>MeetCut S e ∧ ¬UniqueProjection G S e).card =
      3*S.ncard := by
  classical
  unfold bridgeCount
  rw [tree_cut_bridge_edges G S indep tree inner,←meet_cut_count G cub S indep]
  simp only [←filter_filter]
  exact card_filter_add_card_filter_not ..

theorem quotient_edges_are_projected_cut_edges (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b) :
    let _ := quotientFintype G S
    let Q := Collapse G (cutMap G S)
    (G.edgeFinset.filter (MeetCut S)).image (Sym2.map (cutMap G S))=Q.edgeFinset := by
  classical
  let : Fintype (Quot G S) := quotientFintype G S
  let f := cutMap G S
  let Q := Collapse G f
  ext e
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    obtain ⟨adj,hit⟩ := mem_filter.mp hd
    induction d using Sym2.inductionOn with
    | _ a b =>
      have ab := G.mem_edgeFinset.mp adj
      have ne : f a≠f b := by
        rcases (meet_cut_pair S a b).mp hit with aS|bS
        · have nb : b∉S := fun t=>indep a aS b t ab
          simp [f,cutMap,aS,nb]
        · have na : a∉S := fun t=>indep a t b bS ab
          simp [f,cutMap,na,bS]
      rw [Sym2.map_mk]
      exact Q.mem_edgeFinset.mpr ⟨ne,a,b,ab,rfl,rfl⟩
  · intro h
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ne,x,y,xy,ex,ey⟩ := Q.mem_edgeFinset.mp h
      have n : f x≠f y := by simpa only [ex,ey] using ne
      have meet := (meet_cut_pair S x y).mpr (cutMap_touch (G:=G) S xy n)
      change f x=a at ex
      change f y=b at ey
      refine mem_image.mpr ⟨s(x,y),mem_filter.mpr ⟨G.mem_edgeFinset.mpr xy,meet⟩,?_⟩
      change Sym2.map f s(x,y)=s(a,b)
      rw [Sym2.map_mk,ex,ey]

theorem tree_cut_injective_of_count (cub : ∀u,G.degree u=3) (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b)
    (tree : (Collapse G (cutMap G S)).IsTree)
    (size : Nat.card (Quot G S)=3*S.ncard+1) :
    ∀ e∈G.edgeFinset.filter (MeetCut S),UniqueProjection G S e := by
  classical
  let : Fintype (Quot G S) := quotientFintype G S
  let f := cutMap G S
  let Q := Collapse G f
  let A := G.edgeFinset.filter (MeetCut S)
  have sizeQ := (isTree_iff_connected_and_card.mp tree).2
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←edgeFinset_card] at sizeQ
  rw [Nat.card_eq_fintype_card] at size
  change Q.edgeFinset.card+1=Fintype.card (Quot G S) at sizeQ
  rw [size] at sizeQ
  have E : Q.edgeFinset.card=A.card := by
    change Q.edgeFinset.card=(G.edgeFinset.filter (MeetCut S)).card
    rw [meet_cut_count G cub S indep]
    omega
  have J : Set.InjOn (Sym2.map f) A := by
    apply card_image_iff.mp
    rw [quotient_edges_are_projected_cut_edges G S indep]
    exact E
  intro e he d ded same
  have ed := G.mem_edgeFinset.mp (mem_filter.mp he).1
  have em := (mem_filter.mp he).2
  have dm : MeetCut S d := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      induction d using Sym2.inductionOn with
      | _ x y =>
        have ne : f a≠f b := by
          rcases (meet_cut_pair S a b).mp em with aS|bS
          · have nb : b∉S := fun t=>indep a aS b t ed
            simp [f,cutMap,aS,nb]
          · have na : a∉S := fun t=>indep a t b bS ed
            simp [f,cutMap,na,bS]
        have ne' : f x≠f y := by
          intro h
          rcases (Sym2.mk_eq_mk_iff (p:=(f x,f y)) (q:=(f a,f b))).mp (by simpa only [Sym2.map_mk] using same) with l|r
          · exact ne ((congrArg Prod.fst l).symm.trans (h.trans (congrArg Prod.snd l)))
          · exact ne ((congrArg Prod.snd r).symm.trans (h.symm.trans (congrArg Prod.fst r)))
        exact (meet_cut_pair S x y).mpr (cutMap_touch (G:=G) S (G.mem_edgeSet.mp ded) ne')
  exact J (mem_filter.mpr ⟨G.mem_edgeFinset.mpr ded,dm⟩) he same

#print axioms tree_cut_injective_of_count
#print axioms tree_cut_bridge_count
#print axioms bridge_iff_quotient_unique
#print axioms tree_cut_bridge_edges
end CubicExtremalCut
