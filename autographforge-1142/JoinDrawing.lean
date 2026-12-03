import RootedBranchDrawing
import PlanarTheorem

/-! Join two rooted upper drawings by reflecting one into the lower half-plane. -/
namespace CubicAttachment.BranchAssembly
open PlaneDiagram PlanarCertificates SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

variable {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V} {p : U} {q : V}
variable (A : RootDraw G p) (B : RootDraw H q)

noncomputable def joinUp (a : U) : Point := aff 0 1 1 1 (A.pos a)
noncomputable def joinDown (a : V) : Point := aff 0 (-1) 1 (-1) (B.pos a)
noncomputable def joinPos : U⊕V→Point
  | .inl u => joinUp A u
  | .inr v => joinDown B v

private theorem up_graph : IndependentDrawing G (joinUp A) :=
  aff_independent A.ok _ _ (by norm_num) (by norm_num)
private theorem down_graph : IndependentDrawing H (joinDown B) :=
  aff_independent B.ok _ _ (by norm_num) (by norm_num)
private theorem up_off : OffEdges G (joinUp A) := aff_off A.off _ _ (by norm_num) (by norm_num)
private theorem down_off : OffEdges H (joinDown B) := aff_off B.off _ _ (by norm_num) (by norm_num)

private theorem port_up : joinUp A p=(0,1) := by simp [joinUp,aff,A.portZero]
private theorem port_down : joinDown B q=(0,-1) := by simp [joinDown,aff,B.portZero]

private theorem up (a : U) : 1≤(joinUp A a).2 := by
  have h := A.above a
  change 1≤1+1*(A.pos a).2
  linarith
private theorem down (a : V) : (joinDown B a).2≤ -1 := by
  have h := B.above a
  change -1+(-1)*(B.pos a).2≤ -1
  linarith

private theorem up_inner {a b : U} {x : Point} (h : Segment (joinUp A a) (joinUp A b) x) :
    1≤x.2 := y_ge h (up A a) (up A b)
private theorem down_inner {a b : V} {x : Point} (h : Segment (joinDown B a) (joinDown B b) x) :
    x.2≤ -1 := y_le h (down B a) (down B b)
private theorem link_bounds {x : Point} (h : Segment (joinUp A p) (joinDown B q) x) :
    -1≤x.2 ∧ x.2≤1 := by
  rw [port_up,port_down] at h
  exact segment_y_bounds h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem up_vs_link {a b : U} (ab : G.Adj a b) (pa : p≠a) (pb : p≠b)
    {x : Point} (h : Segment (joinUp A a) (joinUp A b) x)
    (e : Segment (joinUp A p) (joinDown B q) x) : False := by
  have y : x.2=1 := le_antisymm (link_bounds A B e).2 (up_inner A h)
  have z : x=joinUp A p := y_at_a e (by rw [port_up,port_down]; norm_num)
    (by simpa [port_up] using y)
  exact up_off A a b p ab pa pb (z ▸ h)

private theorem down_vs_link {a b : V} (ab : H.Adj a b) (qa : q≠a) (qb : q≠b)
    {x : Point} (h : Segment (joinDown B a) (joinDown B b) x)
    (e : Segment (joinUp A p) (joinDown B q) x) : False := by
  have y : x.2= -1 := le_antisymm (down_inner B h) (link_bounds A B e).1
  have z : x=joinDown B q := y_at_b e (by rw [port_up,port_down]; norm_num)
    (by simpa [port_down] using y)
  exact down_off B a b q ab qa qb (z ▸ h)

inductive JoinEdge (G : SimpleGraph U) (H : SimpleGraph V) (p : U) (q : V) : U⊕V→U⊕V→Prop
  | u (a b : U) (ab : G.Adj a b) : JoinEdge G H p q (.inl a) (.inl b)
  | d (a b : V) (ab : H.Adj a b) : JoinEdge G H p q (.inr a) (.inr b)
  | link : JoinEdge G H p q (.inl p) (.inr q)

private theorem shape {a b : U⊕V} (h : (join G H p q).Adj a b) :
    JoinEdge G H p q a b ∨ JoinEdge G H p q b a := by
  rcases a with a|a <;> rcases b with b|b
  · exact Or.inl (.u _ _ h)
  · obtain ⟨rfl,rfl⟩ := h; exact Or.inl .link
  · obtain ⟨rfl,rfl⟩ := h; exact Or.inr .link
  · exact Or.inl (.d _ _ h)

private theorem oriented {a b c d : U⊕V} (e : JoinEdge G H p q a b) (f : JoinEdge G H p q c d)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) {x : Point}
    (E : Segment (joinPos A B a) (joinPos A B b) x)
    (F : Segment (joinPos A B c) (joinPos A B d) x) : False := by
  cases e with
  | u a b ab =>
    cases f with
    | u c d cd =>
      exact up_graph A a b c d ab cd
        (fun t=>ac (congrArg Sum.inl t)) (fun t=>ad (congrArg Sum.inl t))
        (fun t=>bc (congrArg Sum.inl t)) (fun t=>bd (congrArg Sum.inl t)) ⟨x,E,F⟩
    | d c d cd => linarith [up_inner A E,down_inner B F]
    | link =>
      exact up_vs_link A B ab
        (fun t=>ac (congrArg Sum.inl t.symm)) (fun t=>bc (congrArg Sum.inl t.symm)) E F
  | d a b ab =>
    cases f with
    | u c d cd => linarith [down_inner B E,up_inner A F]
    | d c d cd =>
      exact down_graph B a b c d ab cd
        (fun t=>ac (congrArg Sum.inr t)) (fun t=>ad (congrArg Sum.inr t))
        (fun t=>bc (congrArg Sum.inr t)) (fun t=>bd (congrArg Sum.inr t)) ⟨x,E,F⟩
    | link =>
      exact down_vs_link A B ab
        (fun t=>ad (congrArg Sum.inr t.symm)) (fun t=>bd (congrArg Sum.inr t.symm)) E F
  | link =>
    cases f with
    | u c d cd =>
      exact up_vs_link A B cd
        (fun t=>ac (congrArg Sum.inl t)) (fun t=>ad (congrArg Sum.inl t)) F E
    | d c d cd =>
      exact down_vs_link A B cd
        (fun t=>bc (congrArg Sum.inr t)) (fun t=>bd (congrArg Sum.inr t)) F E
    | link => exact ac rfl

include A B in
theorem join_planar : PlanarTheorem.HasIndependentEdgeDrawing (join G H p q) := by
  refine ⟨joinPos A B,?_⟩
  intro a b c d ab cd ac ad bc bd
  rintro ⟨x,E,F⟩
  rcases shape ab with e|e <;> rcases shape cd with f|f
  · exact oriented A B e f ac ad bc bd E F
  · exact oriented A B e f ad ac bd bc E ((segment_swap _ _ _).mp F)
  · exact oriented A B e f bc bd ac ad ((segment_swap _ _ _).mp E) F
  · exact oriented A B e f bd bc ad ac
      ((segment_swap _ _ _).mp E) ((segment_swap _ _ _).mp F)

#print axioms join_planar
end CubicAttachment.BranchAssembly
