import QuotientBridges

namespace CubicExtremalCut
open Finset SimpleGraph CubicCutQuotient CubicOddDeficiency CubicLocalCut
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

theorem quotient_bridge_from_fibers {V W : Type*} (G : SimpleGraph V) (f : V→W)
    {a b : V} (fibers : ∀ x y,f x=f y→(G.deleteEdges {s(a,b)}).Reachable x y)
    (bridge : G.IsBridge s(a,b)) : (Collapse G f).IsBridge s(f a,f b) := by
  intro r
  obtain ⟨p⟩ := r
  have move {q r : W} (w : ((Collapse G f).deleteEdges {s(f a,f b)}).Walk q r) :
      ∀ x y,f x=q→f y=r→(G.deleteEdges {s(a,b)}).Reachable x y := by
    induction w with
    | nil =>
      intro x y hx hy
      exact fibers x y (hx.trans hy.symm)
    | @cons u v w e _ ih =>
      intro x y hx hy
      obtain ⟨⟨_,i,j,adj,fi,fj⟩,no⟩ := deleteEdges_adj.mp e
      have step : (G.deleteEdges {s(a,b)}).Adj i j := by
        refine deleteEdges_adj.mpr ⟨adj,?_⟩
        intro z
        have h := congrArg (Sym2.map f) (Set.mem_singleton_iff.mp z)
        apply no
        apply Set.mem_singleton_iff.mpr
        simpa [Sym2.map_mk,fi,fj] using h
      exact (fibers x i (hx.trans fi.symm)).trans (step.reachable.trans (ih j y fj hy))
  exact bridge (move p a b rfl rfl)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cut_fiber_avoids (S : Set V) {a b : V} (as : a∈S) :
    ∀ x y,cutMap G S x=cutMap G S y→(G.deleteEdges {s(a,b)}).Reachable x y := by
  classical
  intro x y eq
  by_cases xs : x∈S
  · by_cases ys : y∈S
    · have h : (⟨x,xs⟩:S)=⟨y,ys⟩ := by simpa [cutMap,xs,ys] using eq
      obtain rfl : x=y := congrArg Subtype.val h
      exact .rfl
    · simp [cutMap,xs,ys] at eq
  by_cases ys : y∈S
  · simp [cutMap,xs,ys] at eq
  let X : (Deleted G S).verts := ⟨x,⟨by simp,xs⟩⟩
  let Y : (Deleted G S).verts := ⟨y,⟨by simp,ys⟩⟩
  have h : (Deleted G S).coe.connectedComponentMk X=(Deleted G S).coe.connectedComponentMk Y := by
    simpa [X,Y,cutMap,xs,ys] using eq
  have r := ConnectedComponent.eq.mp h
  let j : (Deleted G S).coe →g G.deleteEdges {s(a,b)} :=
    ⟨Subtype.val,fun {u v} uv=>by
      have g : (Deleted G S).Adj u.val v.val := uv
      refine deleteEdges_adj.mpr ⟨(Deleted G S).adj_sub g,?_⟩
      intro q
      rcases (Sym2.mk_eq_mk_iff (p:=(u.val,v.val)) (q:=(a,b))).mp (Set.mem_singleton_iff.mp q) with l|t
      · have e : u.val=a := congrArg Prod.fst l
        exact u.prop.2 (Eq.mp (congrArg (fun w : V=>w∈S) e.symm) as)
      · have e : v.val=a := congrArg Prod.snd t
        exact v.prop.2 (Eq.mp (congrArg (fun w : V=>w∈S) e.symm) as)⟩
  exact r.map j

theorem cut_bridge_iff (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b)
    (pieces : ∀ c : CC G S, (region G S c).card=1∨crossing G (region G S c)=1)
    {a b : V} (as : a∈S) (ab : G.Adj a b) :
    G.IsBridge s(a,b) ↔ (Collapse G (cutMap G S)).IsBridge s(cutMap G S a,cutMap G S b) := by
  exact ⟨quotient_bridge_from_fibers G (cutMap G S) (cut_fiber_avoids G S as),
    cut_bridge_of_quotient_bridge G S indep pieces as ab⟩

@[instance_reducible] noncomputable def quotientFintype (S : Set V) : Fintype (Quot G S) := by
  let _ : Fintype S := Fintype.ofFinite _
  let _ : Fintype (CC G S) := Fintype.ofFinite _
  exact inferInstanceAs (Fintype (S⊕CC G S))

theorem bridge_count_quotient (S : Set V)
    (indep : ∀ a∈S,∀ b∈S,¬G.Adj a b)
    (pieces : ∀ c : CC G S, (region G S c).card=1∨crossing G (region G S c)=1)
    (inner : ∀ a b,a∉S→b∉S→G.Adj a b→¬G.IsBridge s(a,b)) :
    let _ := quotientFintype G S
    let Q := Collapse G (cutMap G S)
    let _ : DecidableRel Q.Adj := Classical.decRel _
    bridgeCount G=bridgeCount Q := by
  classical
  let : Fintype (Quot G S) := quotientFintype G S
  let f := cutMap G S
  let Q := Collapse G f
  let A := G.edgeFinset.filter G.IsBridge
  let B := Q.edgeFinset.filter Q.IsBridge
  have orient {e : Sym2 V} (ea : e∈A) :
      ∃ a∈S,∃ b∉S,G.Adj a b ∧ G.IsBridge s(a,b) ∧ e=s(a,b) := by
    obtain ⟨ed,br⟩ := mem_filter.mp ea
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ab := G.mem_edgeFinset.mp ed
      by_cases as : a∈S
      · exact ⟨a,as,b,fun bs=>indep a as b bs ab,ab,br,rfl⟩
      by_cases bs : b∈S
      · exact ⟨b,bs,a,as,ab.symm,(Sym2.eq_swap ..) ▸ br,Sym2.eq_swap ..⟩
      exact (inner a b as bs ab br).elim
  have same : A.image (Sym2.map f)=B := by
    ext e
    constructor
    · intro he
      obtain ⟨u,hu,rfl⟩ := mem_image.mp he
      obtain ⟨a,as,b,bs,ab,br,rfl⟩ := orient hu
      have ne : f a≠f b := by simp [f,cutMap,as,bs]
      have ad : Q.Adj (f a) (f b) := ⟨ne,a,b,ab,rfl,rfl⟩
      have qb := (cut_bridge_iff G S indep pieces as ab).mp br
      rw [Sym2.map_mk]
      exact mem_filter.mpr ⟨Q.mem_edgeFinset.mpr ad,qb⟩
    · intro he
      obtain ⟨qed,qbr⟩ := mem_filter.mp he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨ne,a,b,ab,fa,fb⟩ := Q.mem_edgeFinset.mp qed
        have n : f a≠f b := by simpa only [fa,fb] using ne
        have qb : Q.IsBridge s(f a,f b) := by simpa only [fa,fb] using qbr
        rcases cutMap_touch (G:=G) S ab n with as|bs
        · have br := (cut_bridge_iff G S indep pieces as ab).mpr qb
          exact mem_image.mpr ⟨s(a,b),mem_filter.mpr ⟨G.mem_edgeFinset.mpr ab,br⟩,by simp [fa,fb]⟩
        · have rev : Q.IsBridge s(f b,f a) := (Sym2.eq_swap ..) ▸ qb
          have br := (cut_bridge_iff G S indep pieces bs ab.symm).mpr rev
          exact mem_image.mpr ⟨s(b,a),mem_filter.mpr ⟨G.mem_edgeFinset.mpr ab.symm,br⟩,by simp [fa,fb,Sym2.eq_swap]⟩
  have inject : Set.InjOn (Sym2.map f) A := by
    intro x hx y hy same
    obtain ⟨a,as,b,bs,ab,_,rfl⟩ := orient hx
    obtain ⟨c,cs,d,ds,cd,_,rfl⟩ := orient hy
    exact projection_unique G S pieces as bs cs ds ab cd same
  have z := card_image_of_injOn (s:=A) inject
  rw [same] at z
  exact z.symm

#print axioms cut_bridge_iff
#print axioms bridge_count_quotient
end CubicExtremalCut
