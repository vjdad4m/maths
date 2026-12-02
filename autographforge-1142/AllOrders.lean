import CubicGraft
import PortablePrisms
import SmallCubic
import CubicSharpUniversal

/-! Exact maximum edge-cover number at every feasible even order. -/
namespace CubicAttachment
namespace AllOrders
open Finset SimpleGraph MatchingTotal SharpCoverTranslation
open scoped Sym2

structure Witness (n cost : ℕ) where
  Vertex : Type
  finite : Fintype Vertex
  eqDec : DecidableEq Vertex
  graph : SimpleGraph Vertex
  adjDec : DecidableRel graph.Adj
  order : @Fintype.card Vertex finite=n
  conn : graph.Connected
  cubic : let _ := finite; let _ := adjDec; ∀ v,graph.degree v=3
  tri : ∀ a b c, graph.Adj a b → graph.Adj a c → ¬graph.Adj b c
  cover : let _ := finite; let _ := eqDec; let _ := adjDec
    (∃ E : Family Vertex, EdgeCover graph E ∧ E.card=cost) ∧
    ∀ E : Family Vertex,EdgeCover graph E → cost≤E.card

private theorem universal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ v,G.degree v=3) (conn : G.Connected)
    (tri : ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c)
    {n : ℕ} (h : Fintype.card V=n)
    (low : ∀ E : Family V,EdgeCover G E → (13*n+2)/24≤E.card) :
    Nonempty (Witness n ((13*n+2)/24)) := by
  obtain ⟨E,hE,hi⟩ := CubicSharpUniversal.sharp_bound_by_order G cub conn tri
  rw [h] at hi
  exact ⟨⟨V,inferInstance,inferInstance,G,inferInstance,h,conn,cub,tri,
    ⟨⟨E,hE,le_antisymm hi (low E hE)⟩,low⟩⟩⟩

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

theorem exact_at_every_even_order (n : ℕ) (hn : 6≤n) (even : Even n) :
    Nonempty (Witness n ((13*n+2)/24)) := by
  obtain ⟨m,hm⟩ := even
  by_cases large : 22≤n
  · let k := (n+2)/24-1
    let j := ((n+2)%24)/2
    have jlt : j<16 := by dsimp [j]; omega
    let p : Fin 16 := ⟨j,jlt⟩
    let S := Prisms.p0
    let L := Prisms.atOffset p
    have hS : S.size=7 := rfl
    have hL : L.size=7+2*j := Prisms.size_offset p
    have jsmall : j<12 := by dsimp [j]; omega
    have N : n=24*k+22+2*j := by dsimp [k,j]; omega
    have ord : Fintype.card (Graft.VT S L k)=n := by
      rw [Graft.order_exact,hS,hL,N]
      omega
    apply universal (Graft.net S L k) (Graft.cubic S L k) (Graft.connected S L k)
      (Graft.trianglefree S L k) ord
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
    apply universal K.G K.cubic K.connected K.trianglefree ord
    intro E hE
    have c := cover_at_least_half K.G hE
    rw [ord] at c
    omega

#print axioms exact_at_every_even_order
end AllOrders
end CubicAttachment
