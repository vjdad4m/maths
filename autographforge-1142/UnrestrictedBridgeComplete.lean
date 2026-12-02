import BridgeShoreGenericGlue
import BridgeShoreRoot
import SevenNormalization
import ShortLeafBridges
import UnrestrictedBridgeWitness

/-! Exact classification at the first possible order of an internal bridge,
without the assumption of planarity. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut
open scoped Sym2

private abbrev L7 := Fin Prisms.p0.size
private abbrev R6 := SixTwoExit.V
private abbrev U13 := UnrestrictedBridge.V

private def leftSlot7 (x : L7) : U13 := ⟨x.val+6, by
  have h := x.isLt
  change x.val<7 at h
  omega⟩
private def rightSlot6 : R6→U13 := ![4,0,1,2,3,5]
private def slot13 : Sum L7 R6→U13 := Sum.elim leftSlot7 rightSlot6
private theorem inj13 : Function.Injective slot13 := by decide
private theorem surj13 : Function.Surjective slot13 := by decide
private noncomputable def slots13 : Sum L7 R6 ≃ U13 :=
  Equiv.ofBijective slot13 ⟨inj13,surj13⟩

private theorem left13 : ∀ a b : L7,
    UnrestrictedBridge.G.Adj (leftSlot7 a) (leftSlot7 b)↔Prisms.p0.G.Adj a b := by decide
private theorem right13 : ∀ a b : R6,
    UnrestrictedBridge.G.Adj (rightSlot6 a) (rightSlot6 b)↔(SixTwoExit.model 62).Adj a b := by decide
private theorem across13 : ∀ (a : L7) (b : R6),
    UnrestrictedBridge.G.Adj (leftSlot7 a) (rightSlot6 b)↔a=Prisms.p0.port∧b=4 := by decide

private def leftEmbedding13 : Prisms.p0.G ↪g UnrestrictedBridge.G where
  toEmbedding := ⟨leftSlot7,by decide⟩
  map_rel_iff' := left13 _ _

theorem unrestricted_canonical_nonplanar :
    ¬PlanarTheorem.HasIndependentEdgeDrawing UnrestrictedBridge.G :=
  fun h=>(PlanarTheorem.geometric_exclusion h).false leftEmbedding13

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem thirteen_unrestricted_shore_sizes (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (size : A.card=13) (S : Split G A) :
    S.B.card=7 ∧ (A\S.B).card=6 := by
  have P := crossing_parity G cub S.B
  rw [S.oneExit] at P
  have odd : Odd S.B.card := ⟨S.B.card/2, by omega⟩
  have seven := seven_of_single_crossing G cub tri odd S.oneExit
  have six := CubicExtremalCut.two_exits_needs_six G cub tri
    (show (A\S.B).Nonempty from ⟨S.b,S.bRest⟩) S.twoExits
  have e := card_sdiff_add_card_eq_card S.subset
  rw [size] at e
  omega

theorem thirteen_unrestricted_one_exit_internal_bridge_unique
    (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (size : A.card=13) (one : crossing G A=1)
    {u v : (A : Set V)} (uv : (G.induce (A : Set V)).Adj u v)
    (br : (G.induce (A : Set V)).IsBridge s(u,v)) :
    Nonempty (G.induce (A : Set V) ≃g UnrestrictedBridge.G) := by
  obtain ⟨S⟩ := internal_bridge_splits_one_exit G one uv br
  obtain ⟨bs,cs⟩ := thirteen_unrestricted_shore_sizes G cub tri size S
  obtain ⟨F⟩ := SevenBranch.normalize_seven (G.induce (S.B : Set V))
    ((Fintype.card_coe S.B).trans bs) (fun a b c=>tri a.val b.val c.val)
    (one_edge_degree_profile G cub S.oneExit)
  obtain ⟨E⟩ := SixTwoExit.six_with_two_exits_is_k33_minus_edge G cub tri cs S.twoExits
  obtain ⟨E',eb,_⟩ := rooted_k33minus_iso G S cub E
  have fa : F ⟨S.a,S.aB⟩=Prisms.p0.port := by
    have d := F.degree_eq ⟨S.a,S.aB⟩
    rw [detached_port_degree_two G S cub,Prisms.p0.deg] at d
    by_contra no
    simp [no] at d
  exact generic_gluing G S Prisms.p0.G (SixTwoExit.model 62) UnrestrictedBridge.G
    Prisms.p0.port 4 F E' fa eb slots13 leftSlot7 rightSlot6
    (fun _=>rfl) (fun _=>rfl) left13 right13 across13

#print axioms unrestricted_canonical_nonplanar
#print axioms thirteen_unrestricted_one_exit_internal_bridge_unique
end CubicAttachment.BridgeShore
