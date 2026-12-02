import CubicNearShape
import ExtremalCycle32

namespace CubicExtremalCut
open Finset SimpleGraph MatchingTotal SharpCoverTranslation TuttePadding
open CubicOddDeficiency CubicLocalCut CubicCutQuotient CubicAttachment
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cubic_cover_lower {m r : ℕ} (hm : 0<m) {S : Set V} (hs : CubicNear G m r S)
    (ord : Fintype.card V=24*m-2+2*r) {E : Family V} (hE : EdgeCover G E) : 13*m-1+r≤E.card := by
  classical
  let : Fintype (CC G S) := Fintype.ofFinite _
  let w (c : CC G S) := ((region G S c).card+1)/2
  have P (c : CC G S) : 2*w c=(region G S c).card+1 := by
    obtain (⟨h|h,_⟩|⟨h|h|h,_⟩) := hs.pieces c <;> simp [w,h]
  have low := cover_weighted_component_bound G S hE w (fun c=>(P c).le)
  have size := order_region G S
  have L : 2*(∑ c,w c)=∑ c : CC G S,((region G S c).card+1) := by
    rw [mul_sum]
    exact sum_congr rfl (fun x _=>P x)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,←Nat.card_eq_fintype_card,hs.count] at L
  omega

theorem cubic_near_characterized (hG : ∀u,G.degree u=3) (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    {m r : ℕ} (hm : 0<m) (hr : r≤2) (ord : Fintype.card V=24*m-2+2*r) :
    ((∃ E : Family V,EdgeCover G E ∧ E.card=13*m-1+r) ∧
       ∀ E : Family V,EdgeCover G E → 13*m-1+r≤E.card) ↔ ∃ S : Set V,CubicNear G m r S := by
  refine ⟨fun h=>?_,fun ⟨S,hs⟩=>?_⟩
  · obtain ⟨S,hS⟩ := cut_exists_even G hG hm ⟨12*m-1+r,by omega⟩
      (fun E e=>by have lo:=h.2 E e; omega)
    have boundD := deficiency G hG conn tri S
    change 12*(D G S).coe.oddComponents.ncard≤Fintype.card V+12*S.ncard+2 at boundD
    exact ⟨S,cubic_near_of_deficit G hG conn tri hm hr ord S (by omega)⟩
  · have L (E : Family V) (Ecover : EdgeCover G E) := cubic_cover_lower G hm hs ord Ecover
    obtain ⟨E,Ecover,up⟩ := CubicSharpUniversal.sharp_bound_by_order G hG conn tri
    refine ⟨⟨E,Ecover,le_antisymm ?_ (L E Ecover)⟩,L⟩
    rw [ord] at up
    omega

/-- In a near-extremal cut, the budget for larger pieces is determined
exactly by the cut size. -/
theorem cubic_near_budget {m r : ℕ} (hm : 0<m) {S : Set V} (hs : CubicNear G m r S)
    (ord : Fintype.card V=24*m-2+2*r) :
    2*(S.ncard+1)+4*pieceCount G S 5+2*pieceCount G S 9+4*pieceCount G S 11=4*m+2*r := by
  classical
  let : Fintype (CC G S) := Fintype.ofFinite _
  let f (n : ℕ) := {c : CC G S | (region G S c).card=n}.toFinset
  let L := {c : CC G S | crossing G (region G S c)=1}.toFinset
  let ind (A : Finset (CC G S)) (a : ℕ) (c : CC G S) := if c∈A then a else 0
  have addPiece (c : CC G S) :
      (region G S c).card = 1+ind L 6 c+ind (f 5) 4 c+ind (f 9) 2 c+ind (f 11) 4 c := by
    rcases hs.pieces c with ⟨h|h,k⟩|⟨h|h|h,k⟩ <;> simp [ind,L,f,h,k]
  have sumInd (A : Finset (CC G S)) (d : ℕ) : (∑ c,ind A d c)=d*A.card := by
    simp [ind,←sum_filter,filter_mem_eq_inter,Nat.mul_comm]
  have addUp : (∑ c : CC G S,(region G S c).card) =
      Nat.card (CC G S)+6*L.card+4*(f 5).card+2*(f 9).card+4*(f 11).card := by
    simp only [addPiece,sum_add_distrib,sumInd, sum_const,card_univ,smul_eq_mul,mul_one,
      Nat.card_eq_fintype_card]
  have hL : L.card=3*m := (Set.ncard_eq_toFinset_card' _).symm.trans hs.lightCount
  have hN := order_region G S
  rw [addUp,hs.count,hL,ord] at hN
  have hc (j : ℕ) : (f j).card=pieceCount G S j := (Set.ncard_eq_toFinset_card' _).symm
  rw [hc 5,hc 9,hc 11] at hN
  omega

theorem cubic_quotient_rank (hG : ∀u,G.degree u=3) (conn : G.Connected)
    {m r : ℕ} (hm : 0<m) (hr : r≤2) {S : Set V} (hs : CubicNear G m r S)
    (ord : Fintype.card V=24*m-2+2*r) :
    let Q := Collapse G (cutMap G S)
    ∃ B : Set (Sym2 (Quot G S)), B⊆Q.edgeSet ∧
      B.ncard=S.ncard+1-2*m ∧ (Q.deleteEdges B).IsTree := by
  classical
  let : Fintype S := Fintype.ofFinite _
  let : Fintype (CC G S) := Fintype.ofFinite _
  let : Finite (Quot G S) := by change Finite (S ⊕ CC G S); infer_instance
  let Q := Collapse G (cutMap G S)
  by_cases sm : S.ncard=2*m-1
  · refine ⟨∅,Set.empty_subset _,?_,?_⟩
    · simp [Set.ncard_empty,sm]; omega
    · simpa only [Q,deleteEdges_empty] using hs.smallTree sm
  have c : Q.Connected := collapse_connected conn (cutMap_surjective G S)
  have p := cubic_near_budget G hm hs ord
  have B := hs.cutSize.1
  have noFive : pieceCount G S 5=0 := by omega
  have no5 (i : CC G S) : (region G S i).card≠5 := by
    intro e
    unfold pieceCount at noFive
    rw [Set.ncard_eq_zero (Set.toFinite _)] at noFive
    exact (Set.eq_empty_iff_forall_notMem.mp noFive i) e
  have E : Nat.card Q.edgeSet=3*S.ncard :=
    quotient_card_edges G hG S hs.independent (fun z=>by
      rcases hs.pieces z with ⟨sz,_⟩|⟨_,re⟩
      · exact Or.inl (sz.resolve_right (no5 z))
      · exact Or.inr re)
  have qo : Nat.card (Quot G S)=S.ncard+(S.ncard+2*m) := by
    rw [Nat.card_sum,Nat.card_coe_set_eq,hs.count]
  apply connected_spanning_tree_deletion Q c
  rw [E,qo]
  omega

theorem cubic_seven_pieces (hG : ∀u,G.degree u=3)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    {m r : ℕ} {S : Set V} (hs : CubicNear G m r S)
    (c : CC G S) (seven : (region G S c).card=7) :
    Nonempty (G.induce ((region G S c) : Set V) ≃g Prisms.p0.G) := by
  have cross : crossing G (region G S c)=1 := by
    rcases hs.pieces c with ⟨z|z,_⟩|⟨_,h⟩
    · omega
    · omega
    · exact h
  let A := region G S c
  exact SevenBranch.normalize_seven (G.induce (A : Set V)) ((Fintype.card_coe A).trans seven)
    (fun u v w=>tri u.val v.val w.val) (one_edge_degree_profile G hG cross)

theorem cubic_nine_pieces (hG : ∀u,G.degree u=3)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    {m r : ℕ} {S : Set V} (hs : CubicNear G m r S)
    (c : CC G S) (nine : (region G S c).card=9) :
    ∃ j : Fin 4, Nonempty (G.induce ((region G S c) : Set V) ≃g NinePort.model j) := by
  have cross : crossing G (region G S c)=1 := by
    rcases hs.pieces c with ⟨z|z,_⟩|⟨_,h⟩
    · omega
    · omega
    · exact h
  let A := region G S c
  let H := G.induce (A : Set V)
  obtain ⟨p,hp⟩ := one_edge_degree_profile G hG cross
  obtain ⟨e,_,port,deg⟩ := NinePort.normalize H ((Fintype.card_coe A).trans nine) hp
  let E := SimpleGraph.Iso.comap e H
  obtain ⟨j,⟨F⟩⟩ := NinePort.finite_classification (H.comap e) port deg
    (fun a b c=>tri (e a).val (e b).val (e c).val)
  exact ⟨j,⟨E.symm.trans F⟩⟩

theorem cubic_five_pieces (hG : ∀u,G.degree u=3)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    {m r : ℕ} {S : Set V} (hs : CubicNear G m r S)
    (c : CC G S) (five : (region G S c).card=5) :
    let A := region G S c
    ∃ a∈A,∃ b∈A,a≠b ∧
      (∀ x∈A,∀ y∈A,G.Adj x y ↔
        ((x=a ∨ x=b) ∧ y≠a ∧ y≠b) ∨ ((y=a ∨ y=b) ∧ x≠a ∧ x≠b)) ∧
      (∀ x∈A,(boundary G A x).card=if x=a ∨ x=b then 0 else 1) := by
  have cross : crossing G (region G S c)=3 := by
    rcases hs.pieces c with ⟨_,re⟩|⟨z|z|z,_⟩
    · exact re
    · omega
    · omega
    · omega
  exact five_is_complete_two_three G hG tri five cross

#print axioms cubic_nine_pieces
#print axioms cubic_five_pieces
#print axioms cubic_near_characterized
#print axioms cubic_near_budget
#print axioms cubic_quotient_rank
#print axioms cubic_seven_pieces
end CubicExtremalCut
