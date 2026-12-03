import DagEightThreeSinksSound

open Finset DagPathSquare DagArcCount DagDegreeDeck DagSourceLayer DagTwoTails DagUniversal
open DagEightDense

namespace DagEightTwoExtrema
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def TwoZeros (f : Fin 8→ℕ) : Prop :=
  ∃ a b,a≠b ∧ f a=0 ∧ f b=0

def TwoExtrema (G : Graph 8) :=
  TwoZeros (outdeg G) ∧ TwoZeros (outdeg (transpose G))

theorem extrema_deck {G H : Graph 8} (d : SameDeck G H) (h : TwoExtrema G) : TwoExtrema H := by
  have work {F K : Graph 8} (d : SameDeck F K) (h : TwoZeros (outdeg F)) : TwoZeros (outdeg K) := by
    obtain ⟨e,he⟩ := DagDegreeSignatures.full_outdegree_equiv (by decide : 4≤7) d
    obtain ⟨a,b,ab,ha,hb⟩ := h
    exact ⟨e a,e b,e.injective.ne ab,(he a).trans ha,(he b).trans hb⟩
  exact ⟨work d h.1,work (transpose_deck d) h.2⟩

private theorem edge_false {G : Graph 8} {i j : Fin 8} (h : outdeg G i=0) (ne : i≠j) :
    G i j=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have m : j∈univ.filter (fun v=>v≠i ∧ G i v=true) :=
    mem_filter.mpr ⟨mem_univ _,ne.symm,e⟩
  have z : (univ.filter (fun v=>v≠i ∧ G i v=true)).card=0 := h
  simp [card_eq_zero.mp z] at m

private theorem ordered {f : Fin 8→ℕ} (h : TwoZeros f) :
    ∃ a b,a<b ∧ f a=0 ∧ f b=0 := by
  obtain ⟨a,b,ab,ha,hb⟩ := h
  rcases lt_or_gt_of_ne ab with q|q
  · exact ⟨a,b,q,ha,hb⟩
  · exact ⟨b,a,q,hb,ha⟩

def force (a b c d : Fin 8) : Finset (Fin 28) :=
  univ.filter (fun p=>(pair p).1=a ∨ (pair p).1=b ∨ (pair p).2=c ∨ (pair p).2=d)

abbrev Shape := Fin 8 × Fin 8 × Fin 8 × Fin 8
def shapes : Fin 16→Shape :=
  ![(6,7,0,1),(5,7,0,1),(6,7,0,2),
    (4,7,0,1),(5,6,0,1),(5,7,0,2),(6,7,0,3),(6,7,1,2),
    (3,7,0,1),(4,6,0,1),(4,7,0,2),(5,6,0,2),
    (5,7,0,3),(5,7,1,2),(6,7,0,4),(6,7,1,3)]

def base (i : Fin 16) : Finset (Fin 28) :=
  let (a,b,c,d) := shapes i
  force a b c d

private theorem possible_shapes : ∀ a b c d : Fin 8,a<b → c<d → (force a b c d).card≤5 →
    (a,b,c,d)∈(univ : Finset (Fin 16)).image shapes := by decide +kernel

theorem base_subset_of_graph {G : Graph 8} (fg : Forward G) (ct : arcCount G univ=23)
    (ex : TwoExtrema G) : ∃ i : Fin 16,base i⊆missing G ∧ (missing G).card=5 := by
  have e : (missing G).card=5 := by have q := arcCount_complement G fg; omega
  obtain ⟨a,b,ab,ha,hb⟩ := ordered ex.1
  obtain ⟨c,d,cd,hc,hd⟩ := ordered ex.2
  have sub : force a b c d⊆missing G := by
    intro p hp
    have r := (mem_filter.mp hp).2
    have ne := (pair_lt p).ne
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases r with r|r|r|r
    · exact edge_false (r.symm ▸ ha) ne
    · exact edge_false (r.symm ▸ hb) ne
    · exact edge_false (G:=transpose G) (i:=(pair p).2) (j:=(pair p).1) (r.symm ▸ hc) ne.symm
    · exact edge_false (G:=transpose G) (i:=(pair p).2) (j:=(pair p).1) (r.symm ▸ hd) ne.symm
  have le : (force a b c d).card≤5 := e ▸ card_le_card sub
  obtain ⟨i,_,h⟩ := mem_image.mp (possible_shapes a b c d ab cd le)
  exact ⟨i,by unfold base; rw [h]; exact sub,e⟩

private theorem orderPair (F : Finset (Fin 28)) (h : F.card=2) :
    ∃ a b : Fin 28,a<b ∧ F={a,b} := by
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨a,b,l,eq⟩
  · exact ⟨b,a,l,eq.trans (by ext v; simp [or_comm])⟩

private theorem orderTriple (F : Finset (Fin 28)) (h : F.card=3) :
    ∃ a b c : Fin 28,a<b ∧ b<c ∧ F={a,b,c} := by
  let a := F.min' (card_pos.mp (show 0<F.card by omega))
  have aM : a∈F := min'_mem _ _
  let R := F.erase a
  have r : R.card=2 := by rw [show R=F.erase a from rfl,card_erase_of_mem aM,h]
  obtain ⟨b,c,bc,eq⟩ := orderPair R r
  have bR : b∈R := eq ▸ mem_insert_self _ _
  have ab : a<b := lt_of_le_of_ne (F.min'_le _ (mem_of_mem_erase bR)) (ne_of_mem_erase bR).symm
  have feas : insert a R=F := insert_erase aM
  exact ⟨a,b,c,ab,bc,by rw [←feas,eq]⟩

theorem reduceThree {B S : Finset (Fin 28)} (bc : B.card=2) (sub : B⊆S) (sc : S.card=5) :
    ∃ a b c : Fin 28,a<b ∧ b<c ∧ a∉B ∧ b∉B ∧ c∉B ∧
      S=insert a (insert b (insert c B)) := by
  have t : (S\B).card=3 := by rw [card_sdiff_of_subset sub,sc,bc]
  obtain ⟨a,b,c,ab,bc,eq⟩ := orderTriple _ t
  have ma : a∈S\B := eq ▸ mem_insert_self _ _
  have mb : b∈S\B := eq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have mc : c∈S\B := eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨a,b,c,ab,bc,(mem_sdiff.mp ma).2,(mem_sdiff.mp mb).2,(mem_sdiff.mp mc).2,?_⟩
  rw [←sdiff_union_of_subset sub,eq,insert_union,insert_union,singleton_union]
theorem reduceTwo {B S : Finset (Fin 28)} (bc : B.card=3) (sub : B⊆S) (sc : S.card=5) :
    ∃ a b : Fin 28,a<b ∧ a∉B ∧ b∉B ∧ S=insert a (insert b B) := by
  have t : (S\B).card=2 := by rw [card_sdiff_of_subset sub,sc,bc]
  obtain ⟨a,b,ab,eq⟩ := orderPair _ t
  have ma : a∈S\B := eq ▸ mem_insert_self _ _
  have mb : b∈S\B := eq ▸ mem_insert_of_mem (mem_singleton_self _)
  refine ⟨a,b,ab,(mem_sdiff.mp ma).2,(mem_sdiff.mp mb).2,?_⟩
  rw [←sdiff_union_of_subset sub,eq,insert_union,singleton_union]
theorem reduceOne {B S : Finset (Fin 28)} (bc : B.card=4) (sub : B⊆S) (sc : S.card=5) :
    ∃ a : Fin 28,a∉B ∧ S=insert a B := by
  have t : (S\B).card=1 := by rw [card_sdiff_of_subset sub,sc,bc]
  obtain ⟨a,eq⟩ := card_eq_one.mp t
  have ma : a∈S\B := eq ▸ mem_singleton_self _
  refine ⟨a,(mem_sdiff.mp ma).2,?_⟩
  rw [←sdiff_union_of_subset sub,eq,singleton_union]

#print axioms base_subset_of_graph
end DagEightTwoExtrema
