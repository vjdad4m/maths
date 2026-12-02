import ThreeSpan
import RainbowClique
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Any connected graph with a cover by t cliques has triameter ≤4t−1. -/
namespace ClawRegularTriameter
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem normalized_940 (G : SimpleGraph W) (conn : G.Connected) (a b c : W) :
    G.dist a b+G.dist b c+G.dist c a≤2*(Fintype.card W-1) := by
  classical
  obtain ⟨T,le,tree⟩ := conn.exists_isTree_le
  have K (a b : W) : G.dist a b≤T.dist a b := by
    obtain ⟨p,h⟩ := tree.connected.exists_walk_length_eq_dist a b
    simpa [h] using (SimpleGraph.dist_le (p.map (.ofLE le)))
  obtain ⟨_,m,S,_,_,_,_,D⟩ := TreeTriameter.span_budget tree.isAcyclic a b c
    (tree.connected a b) (tree.connected c a)
  have size := card_le_univ S
  have E := K a b
  have F := K b c
  have G := K c a
  omega

theorem normalized_938 (G : SimpleGraph W) [DecidableRel G.Adj]
    (conn : G.Connected) (a b c : W) :
    G.dist a b+G.dist b c+G.dist c a≤2*G.edgeFinset.card := by
  have K := normalized_940 G conn a b c
  have N := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←edgeFinset_card] at N
  omega

theorem clique_cover_bound (G : SimpleGraph W) (conn : G.Connected)
    (F : Finset (Finset W)) (h : RainbowClique.CliqueCover G F) (a b c : W) :
    G.dist a b+G.dist b c+G.dist c a+1≤4*F.card := by
  classical
  choose L FL ML using h.2
  let Q := (univ : Finset W).image L
  have sub : Q⊆F := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact FL u
  let color (u : W) : Q := ⟨L u,mem_image_of_mem _ (mem_univ _)⟩
  let H : SimpleGraph Q := {
    Adj X Y := X≠Y ∧ ∃ x y,color x=X ∧ color y=Y ∧ G.Adj x y
    symm := ⟨by
      intro X Y
      rintro ⟨ne,x,y,hx,hy,e⟩
      exact ⟨ne.symm,y,x,hy,hx,e.symm⟩⟩
    loopless := ⟨fun _ h=>h.1 rfl⟩
  }
  have surj (q : Q) : ∃ x,color x=q := by
    obtain ⟨x,_,e⟩ := mem_image.mp q.prop
    exact ⟨x,Subtype.ext e⟩
  have hconn : H.Connected := by
    have reduce {x y : W} (p : G.Walk x y) : H.Reachable (color x) (color y) := by
      induction p with
      | nil => exact .rfl
      | @cons x y z e p ih =>
        by_cases eq : color x=color y
        · exact eq.symm ▸ ih
        · have e' : H.Adj (color x) (color y) := ⟨eq,x,y,rfl,rfl,e⟩
          exact e'.reachable.trans ih
    refine @SimpleGraph.Connected.mk _ H ?_ ⟨color a⟩
    intro X Y
    obtain ⟨x,rfl⟩ := surj X
    obtain ⟨y,rfl⟩ := surj Y
    exact reduce (conn x y).some
  have near (x y : W) (eq : color x=color y) : G.dist x y≤1 := by
    have E : L x=L y := congrArg Subtype.val eq
    by_cases ne : x=y
    · simp [ne]
    · have act : y∈L x := E.symm ▸ ML y
      have e : G.Adj x y := h.1 (L x) (FL x) x (ML x) y act ne
      exact (dist_eq_one_iff_adj.mpr e).le
  have lift {A B : Q} (p : H.Walk A B) (x y : W) (hx : color x=A) (hy : color y=B) :
      G.dist x y≤2*p.length+1 := by
    induction p generalizing x y with
    | nil =>
      simp only [Walk.length_nil,Nat.mul_zero,zero_add]
      exact near x y (hx.trans hy.symm)
    | @cons U V Z edge p ih =>
      obtain ⟨_,s,t,hs,ht,e⟩ := edge
      have x_s := near x s (hx.trans hs.symm)
      have st : G.dist s t=1 := dist_eq_one_iff_adj.mpr e
      have t_y := ih t y ht hy
      have t₁ : G.dist x y≤G.dist x s+G.dist s y := conn.dist_triangle
      have t₂ : G.dist s y≤G.dist s t+G.dist t y := conn.dist_triangle
      rw [Walk.length_cons]
      omega
  have pairBound (x y : W) : G.dist x y≤2*H.dist (color x) (color y)+1 := by
    obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist (color x) (color y)
    simpa [hp] using lift p x y rfl rfl
  have sizeQ : Fintype.card Q≤F.card := by rw [Fintype.card_coe]; exact card_le_card sub
  have atLeast : 0<Fintype.card Q := Fintype.card_pos_iff.mpr ⟨color a⟩
  have D := normalized_940 H hconn (color a) (color b) (color c)
  have A := pairBound a b
  have B := pairBound b c
  have C := pairBound c a
  omega

theorem clique_cover_diameter (G : SimpleGraph W) (conn : G.Connected)
    (F : Finset (Finset W)) (h : RainbowClique.CliqueCover G F) (a b : W) :
    G.dist a b+1≤2*F.card := by
  have B := clique_cover_bound G conn F h a b a
  rw [show G.dist b a=G.dist a b from dist_comm,G.dist_self] at B
  omega

#print axioms clique_cover_diameter
#print axioms normalized_938
#print axioms normalized_940
#print axioms clique_cover_bound
end ClawRegularTriameter
