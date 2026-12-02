import CubicNearBridges

/-! The exact bridge profile stated directly for minimum edge-cover extremizers. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicLocalCut CubicAttachment CubicCutQuotient MatchingTotal
open CubicOddDeficiency SharpCoverTranslation
open scoped Sym2 Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem planar30_extremal_bridges (cub : ∀u,G.degree u=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G) (conn : G.Connected)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m)
    (low : (∃ E : Family V,EdgeCover G E ∧ E.card=16*m) ∧
       ∀ E : Family V,EdgeCover G E → 16*m≤E.card) :
    ∃ S : Set V,Shape30 G m S ∧
      (S.ncard=2*m-1 ∧ bridgeCount G=6*m-3 ∨ S.ncard=2*m ∧
        let Q := Collapse G (cutMap G S)
        ∃ (a b : Quot G S) (p : (Q.deleteEdges {s(a,b)}).Walk a b),
          Q.Adj a b ∧ (Q.deleteEdges {s(a,b)}).IsTree ∧ p.IsPath ∧
          bridgeCount G+(p.length+1)=6*m) := by
  obtain ⟨S,hs⟩ := (characterized_at_30 G cub conn tri plane hm ord).mp low
  refine ⟨S,hs,?_⟩
  rcases hs.cutSize with small|large
  · have C := shape30_small_bridges G cub tri plane hs small (hs.smallTree small)
    exact Or.inl ⟨small,by omega⟩
  · exact Or.inr ⟨large,shape30_large_bridges G cub tri plane conn hm hs large⟩

theorem planar32_extremal_bridges (cub : ∀u,G.degree u=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G) (conn : G.Connected)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m+2)
    (low : (∃ E : Family V,EdgeCover G E ∧ E.card=16*m+1) ∧
       ∀ E : Family V,EdgeCover G E → 16*m+1≤E.card) :
    ∃ S : Set V,Shape32 G m S ∧
      (S.ncard=2*m-1 ∧ bridgeCount G=6*m-3 ∨
      S.ncard≠2*m-1 ∧ CutBridgeProfile G S (if S.ncard=2*m then 1 else 2)) := by
  classical
  obtain ⟨S,hs⟩ := (characterized_at_32 G cub conn tri plane hm ord).mp low
  refine ⟨S,hs,?_⟩
  by_cases sm : S.ncard=2*m-1
  · exact Or.inl ⟨sm,shape32_small_exact_bridge_count G cub tri plane hm hs sm⟩
  · apply Or.inr
    refine ⟨sm,?_⟩
    let : Fintype (Quot G S) := quotientFintype G S
    let Q := Collapse G (cutMap G S)
    obtain ⟨D,sb,sz,tree,bridge⟩ := shape32_large_bridges G cub tri plane conn hm hs ord sm
    refine ⟨D,sb,sz,tree,?_⟩
    change bridgeCount G + (Q.edgeFinset.filter (FundamentalMember Q D)).card=3*S.ncard
    have eq : Q.edgeFinset.filter (FundamentalMember Q D) =
        Q.edgeFinset.filter (fun e => e∈D ∨ ∃ (a b : Quot G S) (w : (Q.deleteEdges D).Walk a b),
          s(a,b)∈D ∧ Q.Adj a b ∧ w.IsPath ∧ e∈w.edges) := by
      ext e
      simp only [mem_filter]
      constructor <;> exact fun ⟨a,b⟩=>⟨a,b⟩
    rw [eq]
    exact bridge

#print axioms planar30_extremal_bridges
#print axioms planar32_extremal_bridges
end CubicExtremalCut
