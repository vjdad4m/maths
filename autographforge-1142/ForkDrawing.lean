import RootedBranchDrawing

/-! Grafting two upper drawings to an exterior articulation preserves planarity. -/
namespace CubicAttachment.BranchAssembly
open PlaneDiagram PlanarCertificates SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

variable {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V} {p : U} {q : V}
variable (A : RootDraw G p) (B : RootDraw H q)

inductive ForkEdge (G : SimpleGraph U) (H : SimpleGraph V) (p : U) (q : V) :
    ForkV U V→ForkV U V→Prop
  | iL (a b : U) (ab : G.Adj a b) : ForkEdge G H p q (leftV a) (leftV b)
  | iR (a b : V) (ab : H.Adj a b) : ForkEdge G H p q (rightV a) (rightV b)
  | l : ForkEdge G H p q none (leftV p)
  | r : ForkEdge G H p q none (rightV q)

theorem fork_edge {a b : ForkV U V} (ab : (fork G H p q).Adj a b) :
    ForkEdge G H p q a b ∨ ForkEdge G H p q b a := by
  rcases a with _|(a|a) <;> rcases b with _|(b|b)
  all_goals simp [fork,forkAdj] at ab
  · subst b; exact Or.inl .l
  · subst b; exact Or.inl .r
  · subst a; exact Or.inr .l
  · exact Or.inl (.iL _ _ ab)
  · subst a; exact Or.inr .r
  · exact Or.inl (.iR _ _ ab)

private theorem li : IndependentDrawing G (pxLeft A) :=
  aff_independent A.ok _ _ (by norm_num) (by norm_num)
private theorem ri : IndependentDrawing H (pxRight B) :=
  aff_independent B.ok _ _ (by norm_num) (by norm_num)
private theorem lo : OffEdges G (pxLeft A) :=
  aff_off A.off _ _ (by norm_num) (by norm_num)
private theorem ro : OffEdges H (pxRight B) :=
  aff_off B.off _ _ (by norm_num) (by norm_num)

private theorem left_vs_own_link {a b : U} (ab : G.Adj a b) (pa : p≠a) (pb : p≠b)
    {x : Point} (inner : Segment (pxLeft A a) (pxLeft A b) x)
    (link : Segment (0,0) (pxLeft A p) x) : False := by
  have y : x.2=1 := le_antisymm (left_link A link).2 (left_seg_bounds A inner).2
  have X := left_end A link y
  exact lo A a b p ab pa pb (X ▸ inner)
private theorem right_vs_own_link {a b : V} (ab : H.Adj a b) (qa : q≠a) (qb : q≠b)
    {x : Point} (inner : Segment (pxRight B a) (pxRight B b) x)
    (link : Segment (0,0) (pxRight B q) x) : False := by
  have y : x.2=1 := le_antisymm (right_link B link).2 (right_seg_bounds B inner).2
  have X := right_end B link y
  exact ro B a b q ab qa qb (X ▸ inner)

private theorem oriented_independent {a b c d : ForkV U V}
    (e : ForkEdge G H p q a b) (f : ForkEdge G H p q c d)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    {x : Point} (eX : Segment (forkPos A B a) (forkPos A B b) x)
    (fX : Segment (forkPos A B c) (forkPos A B d) x) : False := by
  cases e with
  | iL a b ab =>
    cases f with
    | iL c d cd =>
      exact li A a b c d ab cd
        (fun h=>ac (congrArg leftV h)) (fun h=>ad (congrArg leftV h))
        (fun h=>bc (congrArg leftV h)) (fun h=>bd (congrArg leftV h)) ⟨x,eX,fX⟩
    | iR c d cd =>
      linarith [(left_seg_bounds A eX).1,(right_seg_bounds B fX).1]
    | l =>
      exact left_vs_own_link A ab
        (fun h=>ad (congrArg leftV h.symm)) (fun h=>bd (congrArg leftV h.symm)) eX fX
    | r => linarith [(left_seg_bounds A eX).1,(right_link B fX).1]
  | iR a b ab =>
    cases f with
    | iL c d cd =>
      linarith [(right_seg_bounds B eX).1,(left_seg_bounds A fX).1]
    | iR c d cd =>
      exact ri B a b c d ab cd
        (fun h=>ac (congrArg rightV h)) (fun h=>ad (congrArg rightV h))
        (fun h=>bc (congrArg rightV h)) (fun h=>bd (congrArg rightV h)) ⟨x,eX,fX⟩
    | l => linarith [(right_seg_bounds B eX).1,(left_link A fX).1]
    | r =>
      exact right_vs_own_link B ab
        (fun h=>ad (congrArg rightV h.symm)) (fun h=>bd (congrArg rightV h.symm)) eX fX
  | l =>
    cases f with
    | iL c d cd =>
      exact left_vs_own_link A cd
        (fun h=>bc (congrArg leftV h)) (fun h=>bd (congrArg leftV h)) fX eX
    | iR c d cd => linarith [(left_link A eX).1,(right_seg_bounds B fX).1]
    | l => exact ac rfl
    | r => exact ac rfl
  | r =>
    cases f with
    | iL c d cd => linarith [(right_link B eX).1,(left_seg_bounds A fX).1]
    | iR c d cd =>
      exact right_vs_own_link B cd
        (fun h=>bc (congrArg rightV h)) (fun h=>bd (congrArg rightV h)) fX eX
    | l => exact ac rfl
    | r => exact ac rfl

theorem fork_independent : IndependentDrawing (fork G H p q) (forkPos A B) := by
  intro a b c d ab cd ac ad bc bd
  rintro ⟨x,H,K⟩
  rcases fork_edge ab with e|e <;> rcases fork_edge cd with f|f
  · exact oriented_independent A B e f ac ad bc bd H K
  · exact oriented_independent A B e f ad ac bd bc H ((segment_swap _ _ _).mp K)
  · exact oriented_independent A B e f bc bd ac ad ((segment_swap _ _ _).mp H) K
  · exact oriented_independent A B e f bd bc ad ac
      ((segment_swap _ _ _).mp H) ((segment_swap _ _ _).mp K)

private theorem oriented_off {a b v : ForkV U V}
    (e : ForkEdge G H p q a b) (va : v≠a) (vb : v≠b) :
    ¬Segment (forkPos A B a) (forkPos A B b) (forkPos A B v) := by
  intro h
  cases e with
  | iL a b ab =>
    rcases v with _|(v|v)
    · have z := (left_seg_bounds A h).2
      change (1:ℝ)≤0 at z
      norm_num at z
    · exact lo A a b v ab (fun t=>va (congrArg leftV t)) (fun t=>vb (congrArg leftV t)) h
    · have z := (left_seg_bounds A h).1
      change (pxRight B v).1≤ -(1:ℝ)/3 at z
      linarith [(right_box B v).1]
  | iR a b ab =>
    rcases v with _|(v|v)
    · have z := (right_seg_bounds B h).2
      change (1:ℝ)≤0 at z
      norm_num at z
    · have z := (right_seg_bounds B h).1
      change (1:ℝ)/3≤(pxLeft A v).1 at z
      linarith [(left_box A v).2.1]
    · exact ro B a b v ab (fun t=>va (congrArg rightV t)) (fun t=>vb (congrArg rightV t)) h
  | l =>
    rcases v with _|(v|v)
    · exact va rfl
    · have y := le_antisymm (left_link A h).2 (left_box A v).2.2
      exact vb (congrArg leftV (left_port_unique A v (left_end A h y)))
    · have z := (left_link A h).1
      change (pxRight B v).1≤0 at z
      linarith [(right_box B v).1]
  | r =>
    rcases v with _|(v|v)
    · exact va rfl
    · have z := (right_link B h).1
      change 0≤(pxLeft A v).1 at z
      linarith [(left_box A v).2.1]
    · have y := le_antisymm (right_link B h).2 (right_box B v).2.2
      exact vb (congrArg rightV (right_port_unique B v (right_end B h y)))

theorem fork_off : OffEdges (fork G H p q) (forkPos A B) := by
  intro a b v ab va vb h
  rcases fork_edge ab with e|e
  · exact oriented_off A B e va vb h
  · exact oriented_off A B e vb va ((segment_swap _ _ _).mp h)

noncomputable def forkDraw : RootDraw (fork G H p q) none where
  pos := forkPos A B
  ok := fork_independent A B
  off := fork_off A B
  portZero := rfl
  portUnique := by
    rintro (_|(u|v)) h
    · rfl
    · have k := (left_box A u).2.2
      change pxLeft A u=(0,0) at h
      rw [h] at k
      norm_num at k
    · have k := (right_box B v).2.2
      change pxRight B v=(0,0) at h
      rw [h] at k
      norm_num at k
  horiz := by
    rintro (_|(u|v))
    · norm_num [forkPos]
    · exact ⟨(left_box A u).1,by have k:=(left_box A u).2.1; change (pxLeft A u).1≤1; linarith⟩
    · exact ⟨by have k:=(right_box B v).1; change -1≤(pxRight B v).1; linarith,(right_box B v).2.1⟩
  above := by
    rintro (_|(u|v))
    · norm_num [forkPos]
    · have k:=(left_box A u).2.2; change 0≤(pxLeft A u).2; linarith
    · have k:=(right_box B v).2.2; change 0≤(pxRight B v).2; linarith

#print axioms fork_independent
#print axioms forkDraw
end CubicAttachment.BranchAssembly
