import Shape30

/-! No boundary edges disappear by contraction when every piece is a
singleton or has a unique exit. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicCutQuotient CubicOddDeficiency CubicLocalCut
open scoped Sym2

set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem out_region (S : Set V) {v : V} (out : v∉S) :
    v∈region G S ((Deleted G S).coe.connectedComponentMk ⟨v,⟨by simp,out⟩⟩) := by
  apply (region_spec G S _ v).mpr
  exact ⟨⟨v,⟨by simp,out⟩⟩,by simp,rfl⟩

theorem quotient_card_edges (hG : ∀u,G.degree u=3) (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b)
    (pieces : ∀ c : CC G S, (region G S c).card=1∨crossing G (region G S c)=1) :
    Nat.card (Collapse G (cutMap G S)).edgeSet=3*S.ncard := by
  classical
  let Q := Collapse G (cutMap G S)
  let A (a : V) := (G.neighborFinset a).image (Prod.mk a)
  let P := (vertices S).biUnion A
  have Pmem (p : V×V) : p∈P ↔ p.1∈S ∧ G.Adj p.1 p.2 := by
    refine ⟨fun h=>?_,fun h=>?_⟩
    · obtain ⟨a,hs,h⟩ := mem_biUnion.mp h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact ⟨(mem_vertices S a).mp hs,(G.mem_neighborFinset a b).mp hb⟩
    · exact mem_biUnion.mpr ⟨p.1,(mem_vertices S _).mpr h.1,
        mem_image.mpr ⟨p.2,(G.mem_neighborFinset _ _).mpr h.2,by cases p; rfl⟩⟩
  have Xcard : P.card=3*S.ncard := by
    dsimp only [P]
    rw [card_biUnion]
    · have h (a : V) : (A a).card=3 := by
        dsimp only [A]
        rw [card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h),
          card_neighborFinset_eq_degree,hG]
      simp [h,Nat.mul_comm]
    · intro a _ b _ ne
      change Disjoint (A a) (A b)
      rw [Finset.disjoint_left]
      intro p ap bp
      obtain ⟨x,_,e⟩ := mem_image.mp ap
      obtain ⟨y,_,f⟩ := mem_image.mp bp
      exact ne (congrArg Prod.fst (e.trans f.symm))
  let M (p : V×V) : Sym2 (Quot G S) := s(cutMap G S p.1,cutMap G S p.2)
  have cut_in {v : V} (hv : v∈S) : cutMap G S v=Sum.inl ⟨v,hv⟩ := by simp [cutMap,hv]
  have cut_out {v : V} (hv : v∉S) :
      cutMap G S v=Sum.inr ((Deleted G S).coe.connectedComponentMk ⟨v,⟨by simp,hv⟩⟩) := by
    simp [cutMap,hv]
  have disconnect {a b : V} (ha : a∈S) (hb : b∉S) : cutMap G S a≠cutMap G S b := by
    rw [cut_in ha,cut_out hb]
    exact Sum.inl_ne_inr
  have image : P.image M=Q.edgeFinset := by
    ext z
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨a,adj⟩ := (Pmem _).mp hp
      have b : p.2∉S := fun eb=>indep p.1 a p.2 eb adj
      exact Q.mem_edgeFinset.mpr ⟨disconnect a b,p.1,p.2,adj,rfl,rfl⟩
    · intro h
      induction z using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨ne,a,b,ab,ea,eb⟩ := Q.mem_edgeFinset.mp h
        have touch := cutMap_touch (G:=G) S ab (by simpa only [ea,eb] using ne)
        rcases touch with aS|bS
        · exact mem_image.mpr ⟨(a,b),(Pmem _).mpr ⟨aS,ab⟩,by simp [M,ea,eb]⟩
        · exact mem_image.mpr ⟨(b,a),(Pmem _).mpr ⟨bS,ab.symm⟩,by simp [M,ea,eb,Sym2.eq_swap]⟩
  have inject : Set.InjOn M P := by
    rintro ⟨a,b⟩ ha ⟨x,y⟩ hx same
    obtain ⟨aS,ab⟩ := (Pmem (a,b)).mp ha
    obtain ⟨xS,xy⟩ := (Pmem (x,y)).mp hx
    have B : b∉S := fun t=>indep a aS b t ab
    have Y : y∉S := fun t=>indep x xS y t xy
    rcases (Sym2.mk_eq_mk_iff (p:=(cutMap G S a,cutMap G S b)) (q:=(cutMap G S x,cutMap G S y))).mp same with e|e
    · have e1 : cutMap G S a=cutMap G S x := congrArg Prod.fst e
      rw [cut_in aS,cut_in xS] at e1
      have ax : a=x := congrArg Subtype.val (Sum.inl.inj e1)
      subst x
      have e2 : cutMap G S b=cutMap G S y := congrArg Prod.snd e
      rw [cut_out B,cut_out Y] at e2
      let c := (Deleted G S).coe.connectedComponentMk ⟨b,⟨by simp,B⟩⟩
      have bC : b∈region G S c := out_region G S B
      have ey : c=(Deleted G S).coe.connectedComponentMk ⟨y,⟨by simp,Y⟩⟩ := Sum.inr.inj e2
      have yC : y∈region G S c := by rw [ey]; exact out_region G S Y
      have by' : b=y := by
        rcases pieces c with h|h
        · obtain ⟨q,hq⟩ := card_eq_one.mp h
          rw [hq,mem_singleton] at bC yC
          exact bC.trans yC.symm
        · have ao : a∉region G S c := fun h=>region_out G S c h aS
          obtain ⟨z,_,w,_,_,_,unique⟩ := single_crossing_is_bridge G h
          exact (unique b bC a ao ab.symm).1.trans (unique y yC a ao xy.symm).1.symm
      rw [by']
    · have h : cutMap G S a=cutMap G S y := congrArg Prod.fst e
      exact (disconnect aS Y h).elim
  have Y := card_image_of_injOn (s:=P) inject
  rw [image,Xcard] at Y
  change Nat.card Q.edgeSet=3*S.ncard
  simpa only [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card] using Y

#print axioms quotient_card_edges
end CubicExtremalCut
