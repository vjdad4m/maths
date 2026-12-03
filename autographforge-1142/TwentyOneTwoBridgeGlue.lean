import ThreeCellGlue
import TwoBridgePorts
import TwentyOneTwoBridgeModels

/-! Recover a member of the finite splice catalog from the ordered partition. -/
namespace CubicAttachment.TwentyOneTwoBridge
open Finset SimpleGraph CubicLocalCut CubicExtremalCut ThreeCell BridgeWeight
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSectionVars false

private def slots (n r : ℕ) (h : Prisms.p1.size+(n+r)=21) : Fin Prisms.p1.size ⊕ (Fin n ⊕ Fin r) ≃ W :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr h))
private def L {n r : ℕ} (h : Prisms.p1.size+(n+r)=21) (x : Fin Prisms.p1.size) : W := slots n r h (.inl x)
private def M {n r : ℕ} (h : Prisms.p1.size+(n+r)=21) (x : Fin n) : W := slots n r h (.inr (.inl x))
private def R {n r : ℕ} (h : Prisms.p1.size+(n+r)=21) (x : Fin r) : W := slots n r h (.inr (.inr x))
private theorem hc : Prisms.p1.size+(6+6)=21 := rfl
private theorem hf : Prisms.p1.size+(11+1)=21 := rfl

def elevenIndex : Fin 3→ElevenPort.Model := ![3,8,9]
def forkIndex (i : Fin 3) : Model := i.succ

private theorem lchain : ∀ x y,(model 0).Adj (L hc x) (L hc y) ↔ Prisms.p1.G.Adj x y := by decide
private theorem mchain : ∀ x y,(model 0).Adj (M hc x) (M hc y) ↔ (SixTwoExit.model 62).Adj x y := by decide
private theorem rchain : ∀ x y,(model 0).Adj (R hc x) (R hc y) ↔ (SixTwoExit.model 62).Adj x y := by decide
private theorem lmchain : ∀ x y,(model 0).Adj (L hc x) (M hc y) ↔ x=Prisms.p1.port∧y=4 := by decide
private theorem lrchain : ∀ x y,¬(model 0).Adj (L hc x) (R hc y) := by decide
private theorem mrchain : ∀ x y,(model 0).Adj (M hc x) (R hc y) ↔ x=1∧y=4 := by decide

private theorem lfork (i : Fin 3) : ∀ x y,(model (forkIndex i)).Adj (L hf x) (L hf y) ↔ Prisms.p1.G.Adj x y := by
  fin_cases i <;> decide
private theorem mfork (i : Fin 3) : ∀ x y,(model (forkIndex i)).Adj (M hf x) (M hf y) ↔
    (ElevenPort.model (elevenIndex i)).Adj x y := by fin_cases i <;> decide
private theorem rfork (i : Fin 3) : ∀ x y,(model (forkIndex i)).Adj (R hf x) (R hf y) ↔
    (⊥ : SimpleGraph (Fin 1)).Adj x y := by fin_cases i <;> decide
private theorem lmfork (i : Fin 3) : ∀ x y,¬(model (forkIndex i)).Adj (L hf x) (M hf y) := by
  fin_cases i <;> decide
private theorem lrfork (i : Fin 3) : ∀ x y,(model (forkIndex i)).Adj (L hf x) (R hf y) ↔ x=Prisms.p1.port := by
  fin_cases i <;> decide
private theorem mrfork (i : Fin 3) : ∀ x y,(model (forkIndex i)).Adj (M hf x) (R hf y) ↔ x=10 := by
  fin_cases i <;> decide

private theorem eleven_degree (i : Fin 3) : ∀ u, (ElevenPort.model (elevenIndex i)).degree u=if u=10 then 2 else 3 := by
  fin_cases i <;> decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A a b c : Finset V}

private theorem link_iff {B C : Finset V} (h : nlinks G B C=1) :
    ∃ u : (B : Set V),∃ v : (C : Set V),G.Adj u.val v.val ∧
      ∀ x : (B : Set V),∀ y : (C : Set V),G.Adj x.val y.val ↔ x=u ∧ y=v := by
  obtain ⟨u,hu,v,hv,ad,only⟩ := (nlinks_eq_one_iff G B C).mp h
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,ad,fun x y=>?_⟩
  constructor
  · intro e
    obtain ⟨hx,hy⟩ := only x.val x.prop y.val y.prop e
    exact ⟨Subtype.ext hx,Subtype.ext hy⟩
  · rintro ⟨rfl,rfl⟩
    exact ad

private theorem one_vertex_iso {B : Finset V} (one : B.card=1) :
    ∃ _ : G.induce (B : Set V) ≃g (⊥ : SimpleGraph (Fin 1)),
      ∀ x y : (B : Set V),x=y := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp one
  have eq (x y : (({v} : Finset V) : Set V)) : x=y :=
    Subtype.ext ((mem_singleton.mp x.prop).trans (mem_singleton.mp y.prop).symm)
  let T : (({v} : Finset V) : Set V) ≃ Fin 1 :=
    Equiv.ofBijective (fun _=>0) ⟨fun x y _=>eq x y,fun n=>⟨⟨v,mem_singleton_self v⟩,Subsingleton.elim _ n⟩⟩
  refine ⟨{toEquiv:=T,map_rel_iff' := ?_},eq⟩
  intro x y
  have h := eq x y
  subst y
  have loops := ((G.induce (({v} : Finset V) : Set V)).loopless.irrefl x)
  exact ⟨False.elim,fun e=>loops e⟩

private theorem join_serial (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    (P : Partition A a b c) (Q : Serial G A a b c) :
    Nonempty (G.induce (A : Set V) ≃g model 0) := by
  obtain ⟨a0,b2,c2,ab,ac,bc,extn⟩ := Q
  obtain ⟨Fa⟩ := (cell_tag_shape G cub tri plane a0).1
  obtain ⟨Fb⟩ := (cell_tag_shape G cub tri plane b2).1
  obtain ⟨Fc⟩ := (cell_tag_shape G cub tri plane c2).1
  obtain ⟨u,v,uv,only_ab⟩ := link_iff G ab
  obtain ⟨x,y,xy,only_bc⟩ := link_iff G bc
  obtain ⟨z,zt,q,qo,zq,_⟩ := (nlinks_eq_one_iff G c (univ\A)).mp extn
  have ap : Fa u=Prisms.p1.port := any_single_port G _ cub Fa Prisms.p1.deg u
    (fun h=>(Finset.disjoint_left.mp P.ab) h v.prop) uv
  obtain ⟨J,jv,jx⟩ := ordered_six_ports G cub Fb v x
    (fun h=>(Finset.disjoint_left.mp P.ab) u.prop h)
    (fun h=>(Finset.disjoint_left.mp P.bc) h y.prop)
    (fun h=>(Finset.disjoint_left.mp P.ac) u.prop (h ▸ y.prop)) uv.symm xy
  have notA := (mem_sdiff.mp qo).2
  obtain ⟨K,ky,_⟩ := ordered_six_ports G cub Fc y ⟨z,zt⟩
    (fun h=>(Finset.disjoint_left.mp P.bc) x.prop h)
    (fun h=>notA (P.subC h))
    (fun h=>notA (h ▸ P.subB x.prop)) xy.symm zq
  apply glue_three G P (model 0) (slots 6 6 hc) Fa J K lchain mchain rchain
  · intro s t
    change (model 0).Adj (L hc (Fa s)) (M hc (J t)) ↔ _
    rw [only_ab s t,lmchain,←ap,←jv]
    exact and_congr Fa.injective.eq_iff J.injective.eq_iff
  · intro s t
    exact ⟨fun h=>(lrchain _ _ h).elim,fun h=>((nlinks_eq_zero_iff G a c).mp ac _ s.prop _ t.prop h).elim⟩
  · intro s t
    change (model 0).Adj (M hc (J s)) (R hc (K t)) ↔ _
    rw [only_bc s t,mrchain,←jx,←ky]
    exact and_congr J.injective.eq_iff K.injective.eq_iff

private theorem join_fork (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    (P : Partition A a b c) (Q : Forked G A a b c) :
    ∃ i : Fin 3,Nonempty (G.induce (A : Set V) ≃g model (forkIndex i)) := by
  obtain ⟨a0,b1,c3,ab,ac,bc,_⟩ := Q
  obtain ⟨Fa⟩ := (cell_tag_shape G cub tri plane a0).1
  obtain ⟨m,dist,⟨Fb⟩⟩ := (cell_tag_shape G cub tri plane b1).1
  have s : c.card=1 := c3.2
  obtain ⟨Fc,eqC⟩ := one_vertex_iso G s
  have index : ∃ i : Fin 3,m=elevenIndex i := by
    rcases dist with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  obtain ⟨i,rfl⟩ := index
  obtain ⟨u,v,uv,only_ac⟩ := link_iff G ac
  obtain ⟨x,y,xy,only_bc⟩ := link_iff G bc
  have ap : Fa u=Prisms.p1.port := any_single_port G _ cub Fa Prisms.p1.deg u
    (fun h=>(Finset.disjoint_left.mp P.ac) h v.prop) uv
  have bp : Fb x=10 := any_single_port G _ cub Fb (eleven_degree i) x
    (fun h=>(Finset.disjoint_left.mp P.bc) h y.prop) xy
  refine ⟨i,?_⟩
  apply glue_three G P (model (forkIndex i)) (slots 11 1 hf) Fa Fb Fc (lfork i) (mfork i) (rfork i)
  · intro s t
    exact ⟨fun h=>(lmfork i _ _ h).elim,fun h=>((nlinks_eq_zero_iff G a b).mp ab _ s.prop _ t.prop h).elim⟩
  · intro s t
    change (model (forkIndex i)).Adj (L hf (Fa s)) (R hf (Fc t)) ↔ _
    rw [only_ac s t,lrfork,←ap]
    exact Fa.injective.eq_iff.trans ⟨fun h=>⟨h,eqC t v⟩,And.left⟩
  · intro s t
    change (model (forkIndex i)).Adj (M hf (Fb s)) (R hf (Fc t)) ↔ _
    rw [only_bc s t,mrfork,←bp]
    exact Fb.injective.eq_iff.trans ⟨fun h=>⟨h,eqC t y⟩,And.left⟩

theorem belongs_to_catalog (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    (one : crossing G A=1) (size : A.card=21) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) (two : E.card=2) :
    ∃ m : Model,Nonempty (G.induce (A : Set V) ≃g model m) := by
  obtain ⟨a,b,c,P,Q⟩ := twenty_one_two_bridge_links G cub tri plane one size marks two
  rcases Q with chain|fork
  · exact ⟨0,join_serial G cub tri plane P chain⟩
  · obtain ⟨i,h⟩ := join_fork G cub tri plane P fork
    exact ⟨forkIndex i,h⟩

#print axioms belongs_to_catalog
end CubicAttachment.TwentyOneTwoBridge
