import ThirteenDrawings
import ThirteenDistinct
import GraftDrawing
import DrawnPrisms0

/-! Each of the eleven models can appear as a one-exit induced region in
a planar cubic edge-cover extremizer of every order 30m+2, m≥1. -/
namespace CubicAttachment.ThirteenPort
open Finset SimpleGraph MatchingTotal SharpCoverTranslation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

abbrev side := Prisms.p1
abbrev W (j : Model) (k : ℕ) := Graft.VT side (kit j) k
def net (j : Model) (k : ℕ) : SimpleGraph (W j k) := Graft.net side (kit j) k
instance (j : Model) (k : ℕ) : DecidableRel (net j k).Adj :=
  inferInstanceAs (DecidableRel (Graft.net side (kit j) k).Adj)

def largeEmbedding (j : Model) (k : ℕ) : model j ↪g net j k where
  toFun := Graft.largeV side (kit j)
  inj' := fun _ _ e=>Sum.inl.inj (Sum.inr.inj e)
  map_rel_iff' := Iff.rfl

theorem sole_exit (j : Model) (k : ℕ) (u : V) {v : W j k}
    (outside : v∉Set.range (largeEmbedding j k)) :
    (net j k).Adj (largeEmbedding j k u) v ↔
      u=12 ∧ v=Graft.coreV side (kit j) (Graft.pathSupport 0) := by
  rcases v with v|(v|⟨t,v⟩)
  · change (v=Graft.pathSupport 0 ∧ u=12) ↔
      (u=12 ∧ Sum.inl v=Sum.inl (Graft.pathSupport 0))
    simp [and_comm]
  · exact (outside ⟨v,rfl⟩).elim
  · have L : ¬(net j k).Adj (largeEmbedding j k u) (Sum.inr (Sum.inr (t,v))) := id
    simp [L,Graft.coreV]

theorem graft_extremal (j : Model) (k : ℕ) :
    Fintype.card (W j k)=30*(k+1)+2 ∧
    (net j k).Connected ∧ (∀ u,(net j k).degree u=3) ∧
    (∀ a b c,(net j k).Adj a b→(net j k).Adj a c→¬(net j k).Adj b c) ∧
    PlanarTheorem.HasIndependentEdgeDrawing (net j k) ∧
    (∃ E : Family (W j k),EdgeCover (net j k) E ∧ E.card=16*(k+1)+1) ∧
    ∀ E : Family (W j k),EdgeCover (net j k) E→16*(k+1)+1≤E.card := by
  have sideSize : side.size=9 := rfl
  have longSize : (kit j).size=13 := rfl
  have siz : Fintype.card (W j k)=30*(k+1)+2 := by
    rw [Graft.order_exact,sideSize,longSize]
    omega
  have conn : (net j k).Connected := Graft.connected side (kit j) k
  have deg : ∀ u,(net j k).degree u=3 := Graft.cubic side (kit j) k
  have tri : ∀ a b c,(net j k).Adj a b→(net j k).Adj a c→¬(net j k).Adj b c :=
    Graft.trianglefree side (kit j) k
  obtain ⟨drawnK⟩ := model_drawn j
  have plane : PlanarTheorem.HasIndependentEdgeDrawing (net j k) :=
    GraftDrawing.graft_drawing DrawnPrisms.sub1.drawn drawnK k
  have low (E : Family (W j k)) (valid : EdgeCover (net j k) E) :
      16*(k+1)+1≤E.card := by
    have H := Graft.cover_lower side (kit j) valid
    rw [sideSize,longSize] at H
    omega
  obtain ⟨E,valid,high⟩ := PlanarTheorem.planar_edge_cover (net j k) deg conn tri plane
  rw [siz] at high
  exact ⟨siz,conn,deg,tri,plane,⟨E,valid,le_antisymm (by omega) (low E valid)⟩,low⟩

#print axioms sole_exit
#print axioms graft_extremal
end CubicAttachment.ThirteenPort
