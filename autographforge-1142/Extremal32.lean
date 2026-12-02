import Shape32

namespace CubicExtremalCut
open Finset SimpleGraph MatchingTotal SharpCoverTranslation TuttePadding
open CubicOddDeficiency CubicLocalCut CubicCutQuotient CubicAttachment
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cover_lower_of_shape32 {m : ℕ} {S : Set V} (hs : Shape32 G m S)
    (ord : Fintype.card V=30*m+2) {E : Family V} (hE : EdgeCover G E) : 16*m+1≤E.card := by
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

theorem characterized_at_32 (hG : ∀u,G.degree u=3) (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m+2) :
    ((∃ E : Family V,EdgeCover G E ∧ E.card=16*m+1) ∧
       ∀ E : Family V,EdgeCover G E → 16*m+1≤E.card) ↔ ∃ S : Set V,Shape32 G m S := by
  refine ⟨fun h=>?_,fun ⟨S,hs⟩=>?_⟩
  · have small (s : Finset V) (_ : s.Nonempty) (_ : s≠univ) (odd : Odd s.card)
          (cross : crossing G s=1) : 9≤s.card := by
      have ge := seven_of_single_crossing G hG tri odd cross
      have ne : s.card≠7 := by
        intro eq
        obtain ⟨f⟩ := PlanarCutBound.seven_cut_subdivision G hG tri eq cross
        exact (PlanarTheorem.geometric_exclusion plane).false f
      obtain ⟨q,hq⟩ := odd
      omega
    obtain ⟨S,hS⟩ := cut_exists_even G hG hm ⟨15*m+1,by omega⟩
      (fun E e=>by have lo:=h.2 E e; omega)
    have boundD := deficiency_scaled G true hG conn small S
    change 15*(D G S).coe.oddComponents.ncard≤Fintype.card V+15*S.ncard+2 at boundD
    exact ⟨S,shape_at_32_of_deficit G hG conn tri small hm ord S (by omega)⟩
  · have L (E : Family V) (Ecover : EdgeCover G E) := cover_lower_of_shape32 G hs ord Ecover
    obtain ⟨E,Ecover,up⟩ := PlanarTheorem.planar_edge_cover G hG conn tri plane
    refine ⟨⟨E,Ecover,le_antisymm ?_ (L E Ecover)⟩,L⟩
    rw [ord] at up
    omega

noncomputable def pieceCount (S : Set V) (n : ℕ) : ℕ := {c : CC G S | (region G S c).card=n}.ncard

theorem five_portraits {m : ℕ} (hm : 0<m) {S : Set V} (hs : Shape32 G m S)
    (ord : Fintype.card V=30*m+2) :
    let a := pieceCount G S 5
    let b := pieceCount G S 11
    let c := pieceCount G S 13
    (S.ncard=2*m-1 ∧ ((a,b,c)=(1,0,0) ∨ (a,b,c)=(0,2,0) ∨ (a,b,c)=(0,0,1))) ∨
    (S.ncard=2*m ∧ (a,b,c)=(0,1,0)) ∨
    (S.ncard=2*m+1 ∧ (a,b,c)=(0,0,0)) := by
  classical
  let : Fintype (CC G S) := Fintype.ofFinite _
  let Č (r : ℕ) := {c : CC G S | (region G S c).card=r}.toFinset
  let L := {c : CC G S | crossing G (region G S c)=1}.toFinset
  let indicator (U : Finset (CC G S)) (a : ℕ) (c : CC G S) := if c∈U then a else 0
  have addPiece (c : CC G S) :
      (region G S c).card = 1+indicator L 8 c+indicator (Č 5) 4 c+
           indicator (Č 11) 2 c+indicator (Č 13) 4 c := by
    rcases hs.pieces c with ⟨h|h,k⟩|⟨h|h|h,k⟩ <;> simp [indicator,L,Č,h,k]
  have sumInd (U : Finset (CC G S)) (d : ℕ) : (∑ c,indicator U d c)=d*U.card := by
    simp [indicator,←sum_filter,filter_mem_eq_inter,Nat.mul_comm]
  have addUp : (∑ c : CC G S,(region G S c).card) =
      Nat.card (CC G S)+8*L.card+4*(Č 5).card+2*(Č 11).card+4*(Č 13).card := by
    simp only [addPiece,sum_add_distrib,sumInd, sum_const,card_univ,smul_eq_mul,mul_one,
      Nat.card_eq_fintype_card]
  have hL : L.card=3*m := (Set.ncard_eq_toFinset_card' _).symm.trans hs.lightCount
  have hN := order_region G S
  rw [addUp,hs.count,hL,ord] at hN
  have hc (j : ℕ) : (Č j).card=pieceCount G S j := (Set.ncard_eq_toFinset_card' _).symm
  rw [hc 5,hc 11,hc 13] at hN
  dsimp only
  simp only [Prod.mk.injEq]
  rcases hs.cutSize with h|h|h <;> omega

theorem every_nine_is_cube (hG : ∀u,G.degree u=3)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} {S : Set V} (hs : Shape32 G m S) (c : CC G S)
    (nine : (region G S c).card=9) :
    Nonempty (G.induce ((region G S c) : Set V) ≃g Prisms.p1.G) := by
  have cross : crossing G (region G S c)=1 := by
    rcases hs.pieces c with ⟨order,_⟩|⟨_,r⟩
    · rcases order with h|h <;> omega
    · exact r
  let A := region G S c
  apply NinePort.nine_planar_cube (G.induce (A : Set V))
  · exact (Fintype.card_coe A).trans nine
  · exact one_edge_degree_profile G hG cross
  · intro a b d
    exact tri a.val b.val d.val
  · exact NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (A : Set V))

#print axioms characterized_at_32
#print axioms five_portraits
#print axioms every_nine_is_cube
end CubicExtremalCut
