import AllOrders
import ProperDrawing
import GraftDrawing
import DrawnPrisms0
import DrawnPrisms1
import DrawnPrisms2
import DrawnPrisms3
import DrawnPrisms4
import DrawnPrisms5
import DrawnPrisms6
import DrawnPrisms7
import DrawnPrisms8

/-! The exact maximum minimum edge-cover number in the straight-line
planar triangle-free connected cubic class, for every even order ≥ 8. -/
namespace CubicAttachment.PlanarAllOrders
open Finset SimpleGraph MatchingTotal SharpCoverTranslation DrawnPrisms
open scoped Sym2
set_option linter.unnecessarySeqFocus false

theorem branch (i : Fin 16) (hi : 1 ≤ i.val) : Nonempty (DrawnKit (Prisms.atOffset i)) := by
  fin_cases i
  · change 1 ≤ 0 at hi; omega
  · exact ⟨sub1.drawn⟩
  · exact ⟨sub2.drawn⟩
  · exact ⟨sub3.drawn⟩
  · exact ⟨sub4.drawn⟩
  · exact ⟨sub5.drawn⟩
  · exact ⟨sub6.drawn⟩
  · exact ⟨sub7.drawn⟩
  · exact ⟨sub8.drawn⟩
  · exact ⟨sub9.drawn⟩
  · exact ⟨sub10.drawn⟩
  · exact ⟨sub11.drawn⟩
  · exact ⟨sub12.drawn⟩
  · exact ⟨sub13.drawn⟩
  · exact ⟨sub14.drawn⟩
  · exact ⟨sub15.drawn⟩

theorem regular (i : Fin 11) (hi : 1 ≤ i.val) :
    PlanarTheorem.HasIndependentEdgeDrawing (SmallCubic.atOffset i).G := by
  fin_cases i
  · change 1 ≤ 0 at hi; omega
  · exact ⟨_,std1.drawn⟩
  · exact ⟨_,std2.drawn⟩
  · exact ⟨_,std3.drawn⟩
  · exact ⟨_,std4.drawn⟩
  · exact ⟨_,std5.drawn⟩
  · exact ⟨_,std6.drawn⟩
  · exact ⟨_,std7.drawn⟩
  · exact ⟨_,std8.drawn⟩
  · exact ⟨_,std9.drawn⟩
  · exact ⟨_,std10.drawn⟩

private theorem edge_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Finset V} (he : e∈edges G) :
    e.card=2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  induction p using Sym2.inductionOn with
  | _ x y =>
    rw [Sym2.toFinset_mk_eq]
    exact card_pair (G.mem_edgeFinset.mp hp).ne

private theorem cover_at_least_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {E : Family V}
    (h : EdgeCover G E) : Fintype.card V≤2*E.card := by
  have P : (univ : Finset V)⊆E.biUnion id := by
    intro x _
    obtain ⟨e,he,hx⟩ := h.2 x
    exact mem_biUnion.mpr ⟨e,he,hx⟩
  have A := card_le_card P
  rw [card_univ] at A
  have B := card_biUnion_le_card_mul E id 2 (fun p hp=>(edge_card G (h.1 hp)).le)
  exact A.trans (by simpa [Nat.mul_comm] using B)

private theorem attained {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v,G.degree v=3) (conn : G.Connected)
    (tri : ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c)
    (D : PlanarTheorem.HasIndependentEdgeDrawing G)
    {n : ℕ} (h : Fintype.card V=n) (hn : 3≤n)
    (low : ∀ E : Family V,EdgeCover G E → n/2+(n+2)/30≤E.card) :
    ∃ W : AllOrders.Witness n (n/2+(n+2)/30), ProperDrawing.HasGeometricDrawing W.graph := by
  obtain ⟨E,hE,hi⟩ := PlanarTheorem.planar_edge_cover G cub conn tri D
  rw [h] at hi
  exact ⟨⟨V,inferInstance,inferInstance,G,inferInstance,h,conn,cub,tri,
    ⟨⟨E,hE,le_antisymm hi (low E hE)⟩,low⟩⟩,ProperDrawing.improve G (by omega) D⟩

theorem exact_at_every_even_order (n : ℕ) (hn : 8≤n) (even : Even n) :
    ∃ W : AllOrders.Witness n (n/2+(n+2)/30), ProperDrawing.HasGeometricDrawing W.graph := by
  obtain ⟨m,hm⟩ := even
  by_cases large : 28≤n
  · let k := (n+2)/30-1
    let j := ((n+2)%30)/2
    have jlt : j+1<16 := by dsimp [j]; omega
    let p : Fin 16 := ⟨j+1,jlt⟩
    let S := Prisms.p1
    let L := Prisms.atOffset p
    have hS : S.size=9 := rfl
    have hL : L.size=7+2*(j+1) := Prisms.size_offset p
    have N : n=30*k+28+2*j := by dsimp [k,j]; omega
    have ord : Fintype.card (Graft.VT S L k)=n := by
      rw [Graft.order_exact,hS,hL,N]
      omega
    obtain ⟨B⟩ := branch p (by dsimp [p]; omega)
    have D := GraftDrawing.graft_drawing sub1.drawn B k
    apply attained (Graft.net S L k) (Graft.cubic S L k) (Graft.connected S L k)
      (Graft.trianglefree S L k) D ord (by omega)
    intro C HC
    have H := Graft.cover_lower S L HC
    rw [hS,hL] at H
    omega
  · let j := (n-6)/2
    have jl : j<11 := by dsimp [j]; omega
    let p : Fin 11 := ⟨j,jl⟩
    let K := SmallCubic.atOffset p
    have hK : K.size=6+2*j := SmallCubic.size_offset p
    have N : K.size=n := by rw [hK]; dsimp [j]; omega
    have ord : Fintype.card (Fin K.size)=n := by rw [Fintype.card_fin,N]
    have D := regular p (by dsimp [p,j]; omega)
    apply attained K.G K.cubic K.connected K.trianglefree D ord (by omega)
    intro E hE
    have c := cover_at_least_half K.G hE
    rw [ord] at c
    omega

#print axioms exact_at_every_even_order
end CubicAttachment.PlanarAllOrders
