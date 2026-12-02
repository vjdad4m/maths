import CutSimpleQuotient
import ExtremalPlanar30
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! The second extremal profile at order 30m has exactly one quotient cycle. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicCutQuotient CubicOddDeficiency CubicLocalCut
open scoped Sym2

set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem connected_equal_order_edges_has_tree_after_one_edge {W : Type*} [Finite W]
    (Q : SimpleGraph W) (conn : Q.Connected) (size : Nat.card Q.edgeSet=Nat.card W) :
    ∃ e∈Q.edgeSet,(Q.deleteEdges {e}).IsTree := by
  classical
  let : Fintype W := Fintype.ofFinite _
  obtain ⟨T,le,tr⟩ := conn.exists_isTree_le
  have E := (isTree_iff_connected_and_card.mp tr).2
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←edgeFinset_card] at E
  have Z : Q.edgeFinset.card=Fintype.card W := by
    simpa only [Nat.card_eq_fintype_card,edgeFinset_card] using size
  have c := card_sdiff_add_card_eq_card (edgeFinset_mono le)
  have c1 : (Q.edgeFinset\T.edgeFinset).card=1 := by omega
  obtain ⟨e,he⟩ := card_eq_one.mp c1
  have qe : e∈Q.edgeSet := by
    have g : e∈Q.edgeFinset\T.edgeFinset := he.symm ▸ mem_singleton_self e
    simpa using (mem_sdiff.mp g).1
  have es : Q.edgeSet\T.edgeSet={e} := by
    simpa using congrArg (fun D : Finset (Sym2 W)=>(D:Set (Sym2 W))) he
  refine ⟨e,qe,?_⟩
  rw [←es,deleteEdges_sdiff_eq_of_le le]
  exact tr

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem large_quotient_order {m : ℕ} (hm : 0<m) {S : Set V}
    (hs : Shape30 G m S) (large : S.ncard=2*m) :
    Nat.card (Quot G S)=6*m := by
  classical
  let : Fintype (CC G S) := Fintype.ofFinite _
  let f (i : ℕ) := {c : CC G S | (region G S c).card=i}.toFinset
  have notSmall : S.ncard≠2*m-1 := by omega
  have counts (i : ℕ) : (f i).card={c : CC G S | (region G S c).card=i}.ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have q1 : (f 1).card=m := (counts 1).trans (by simpa [notSmall] using hs.oneCount)
  have q9 : (f 9).card=3*m := (counts 9).trans (by simpa [notSmall] using hs.nineCount)
  have q11 : f 11=∅ := card_eq_zero.mp ((counts 11).trans (by simpa [notSmall] using hs.elevenCount))
  have exactly (i : ℕ) (c : CC G S) : c∈f i ↔ (region G S c).card=i := Set.mem_toFinset
  have union : f 1∪f 9=univ := by
    apply eq_univ_of_forall
    intro c
    rcases hs.pieces c with ⟨a,_⟩|⟨a|a,_⟩
    · exact mem_union_left _ ((exactly 1 c).mpr a)
    · exact mem_union_right _ ((exactly 9 c).mpr a)
    · exact False.elim (notMem_empty c (q11 ▸ (exactly 11 c).mpr a))
  have dis : Disjoint (f 1) (f 9) := by
    rw [Finset.disjoint_left]
    intro c one nine
    have a := (exactly 1 c).mp one
    have b := (exactly 9 c).mp nine
    omega
  have size := card_union_of_disjoint dis
  rw [union,card_univ,q1,q9] at size
  rw [Nat.card_sum,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,large,size]
  omega

theorem large_quotient_unicyclic (hG : ∀u,G.degree u=3) (conn : G.Connected)
    {m : ℕ} (hm : 0<m) {S : Set V} (hs : Shape30 G m S) (large : S.ncard=2*m) :
    let Q := Collapse G (cutMap G S)
    Q.Connected ∧ ∃ e∈Q.edgeSet,(Q.deleteEdges {e}).IsTree := by
  classical
  let : Fintype S := Fintype.ofFinite _
  let : Fintype (CC G S) := Fintype.ofFinite _
  let : Finite (Quot G S) := by change Finite (S ⊕ CC G S); infer_instance
  let Q := Collapse G (cutMap G S)
  have c : Q.Connected := collapse_connected conn (cutMap_surjective G S)
  have ord := large_quotient_order G hm hs large
  have E : Nat.card Q.edgeSet=3*S.ncard :=
    quotient_card_edges G hG S hs.independent (fun z=>(hs.pieces z).imp And.left And.right)
  have eq : Nat.card Q.edgeSet=Nat.card (Quot G S) := by rw [E,ord,large]; omega
  exact ⟨c,connected_equal_order_edges_has_tree_after_one_edge Q c eq⟩

#print axioms large_quotient_unicyclic
end CubicExtremalCut
