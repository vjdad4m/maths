import CubicGraft
import PortablePrisms
import CubicSharpUniversal
import PlanarCertificates

/-! A connected planar triangle-free cubic counterexample to the original
two-times-residue bound. Three copies of the subdivided cube share a hub. -/
namespace CubicAttachment
namespace PlanarWitness28
open Finset SimpleGraph MatchingTotal SharpCoverTranslation PlanarCertificates
set_option maxHeartbeats 15000000
set_option maxRecDepth 18000

abbrev K := Prisms.p1
abbrev V := Graft.VT K K 0
abbrev G := Graft.net K K 0

def encode : V → Fin 28
  | .inl (.inl _) => 0
  | .inl (.inr (.inl i)) => Fin.elim0 i
  | .inl (.inr (.inr i)) => Fin.elim0 i
  | .inr (.inl v) => ⟨v.val+1,by have h:=v.isLt; change v.val<9 at h; omega⟩
  | .inr (.inr (.inl false,v)) => ⟨v.val+10,by have h:=v.isLt; change v.val<9 at h; omega⟩
  | .inr (.inr (.inl true,v)) => ⟨v.val+19,by have h:=v.isLt; change v.val<9 at h; omega⟩
  | .inr (.inr (.inr (.inl i),_)) => Fin.elim0 i
  | .inr (.inr (.inr (.inr (i,_)),_)) => Fin.elim0 i

def decode (j : Fin 28) : V :=
  if h : j.val=0 then Graft.coreV K K (Graft.pathSupport 0)
  else if h' : j.val<10 then Graft.largeV K K ⟨j.val-1,by change j.val-1<9; omega⟩
  else if h'' : j.val<19 then Graft.twigV K K (Graft.endTwig false)
    ⟨j.val-10,by change j.val-10<9; omega⟩
  else Graft.twigV K K (Graft.endTwig true) ⟨j.val-19,by change j.val-19<9; omega⟩

private def coords : Fin 28 → ℤ×ℤ := ![(-34, -99920),(-149983, -39),(-89973, 55),(-89937, 59965),(-149965, 59970),(-129992, 19958),(-109983, 19943),(-110058, 40066),(-130015, 39984),(-120085, -11),(-30065, 13),(30048, -44),(30079, 59965),(-29979, 59968),(-10014, 19918),(10049, 19991),(9924, 39928),(-9982, 40069),(-21, 2),(90074, 33),(149959, -1),(150084, 60047),(90086, 60082),(109939, 20073),(129971, 19978),(129915, 39929),(109984, 39988),(120038, 42)]
private def endCodes : Fin 42 → Fin 28×Fin 28 := ![(5, 6),(1, 5),(2, 3),(6, 7),(2, 6),(3, 4),(7, 8),(3, 7),(1, 4),(5, 8),(4, 8),(1, 9),(2, 9),(0, 9),(14, 15),(10, 14),(11, 12),(15, 16),(11, 15),(12, 13),(16, 17),(12, 16),(10, 13),(14, 17),(13, 17),(10, 18),(11, 18),(0, 18),(23, 24),(19, 23),(20, 21),(24, 25),(20, 24),(21, 22),(25, 26),(21, 25),(19, 22),(23, 26),(22, 26),(19, 27),(20, 27),(0, 27)]

def coordsV (v : V) : ℤ×ℤ := coords (encode v)
def endpoint (i : Fin 42) : V×V := (decode (endCodes i).1,decode (endCodes i).2)

theorem graph_edges : ∀ a b : V,G.Adj a b ↔ ∃ i : Fin 42,
    endpoint i=(a,b) ∨ endpoint i=(b,a) := by decide

private theorem nodes_distinct : Function.Injective coordsV := by decide
private theorem edge_ends_distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem edge_ends_injective : Function.Injective (ends endpoint) := by decide
private theorem no_vertex_on_line : ∀ i v,v∉ends endpoint i →
    zDet coordsV (endpoint i).1 (endpoint i).2 v≠0 := by decide
private theorem separate : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coordsV endpoint i j ∨ ZSide coordsV endpoint j i := by decide

theorem actual_drawing : StraightLinePlanar endpoint :=
  certify coordsV endpoint edge_ends_distinct edge_ends_injective no_vertex_on_line separate nodes_distinct

theorem exact_edge_cover_and_residue :
    Fintype.card V=28 ∧ G.Connected ∧ (∀ v,G.degree v=3) ∧
    (∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c) ∧
    (∃ E : Family V,EdgeCover G E ∧ E.card=15) ∧
    (∀ E : Family V,EdgeCover G E → 15≤E.card) ∧
    CubicResidue.Replay ((univ : Finset V).val.map (fun v=>G.degree v)) 7 := by
  have n : Fintype.card V=28 := by rw [Graft.order_exact]; decide
  have c := Graft.cubic K K 0
  have tn := Graft.trianglefree K K 0
  have conn := Graft.connected K K 0
  have low (E : Family V) (h : EdgeCover G E) : 15≤E.card :=
    Graft.cover_lower K K h
  obtain ⟨E,hE,e⟩ := CubicSharpUniversal.sharp_bound_by_order G c conn tn
  rw [n] at e
  have r := CubicResidue.degrees_of_cubic G c 7 n
  exact ⟨n,conn,c,tn,⟨E,hE,Nat.le_antisymm e (low E hE)⟩,low,r⟩

#print axioms graph_edges
#print axioms actual_drawing
#print axioms exact_edge_cover_and_residue
end PlanarWitness28
end CubicAttachment
