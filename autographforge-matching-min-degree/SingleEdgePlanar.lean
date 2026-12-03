import SingleEdgeMaximalStructure
import Mathlib.Data.Fintype.EquivFin

namespace MaximumMatchingAugment.SingleEdgePlanar
open SimpleGraph Finset MatchingTotal BookTail
open scoped unitInterval
open private segment_injective from BookTail
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def hgt (v : V) : ℝ := ((Fintype.equivFin V v).val:ℝ)+1
private theorem hgt_pos (v : V) : 0<hgt v := by
  unfold hgt
  positivity
private theorem hgt_inj : Function.Injective (hgt : V→ℝ) := by
  intro u v e
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  unfold hgt at e
  have t : ((Fintype.equivFin V u).val:ℝ)=(Fintype.equivFin V v).val := by linarith
  exact_mod_cast t

private noncomputable def position (a b v : V) : Plane :=
  if v=a then (-1,0) else if v=b then (1,0) else (0,hgt v)

private theorem pos_l (a b : V) : position a b a=(-1,0) := by simp [position]
private theorem pos_r {a b : V} (ne : a≠b) : position a b b=(1,0) := by simp [position,ne.symm]
private theorem pos_o {a b v : V} (va : v≠a) (vb : v≠b) :
    position a b v=(0,hgt v) := by simp [position,va,vb]

private theorem pos_inj {a b : V} (ne : a≠b) : Function.Injective (position a b) := by
  intro u v e
  have typ (w : V) : w=a ∨ w=b ∨ (w≠a ∧ w≠b) := by
    by_cases h : w=a <;> by_cases k : w=b <;> simp [h,k]
  rcases typ u with rfl|rfl|⟨ua,ub⟩ <;> rcases typ v with rfl|rfl|⟨va,vb⟩
  all_goals
    try rw [pos_o ua ub] at e
    try rw [pos_o va vb] at e
    try simp only [pos_l,pos_r ne] at e
  all_goals
    first | rfl | (apply hgt_inj; exact congrArg Prod.snd e) |
      (exfalso; have h := congrArg Prod.fst e; norm_num at h)

private def Pair (x y a b : V) : Prop :=
  (x=a ∧ y=b) ∨ (x=b ∧ y=a)

private theorem pair_comp {x y u v a b : V} (p : Pair x y a b) (q : Pair u v a b) :
    Pair x y u v := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

private theorem edge_types (G : SimpleGraph V) {a b : V}
    (cover : ∀ x y,G.Adj x y → x=a ∨ x=b ∨ y=a ∨ y=b)
    {x y : V} (e : G.Adj x y) :
    Pair x y a b ∨
      (∃ z,z≠a ∧ z≠b ∧ Pair x y a z) ∨
      ∃ z,z≠a ∧ z≠b ∧ Pair x y b z := by
  by_cases xa : x=a
  · subst x
    by_cases yb : y=b
    · subst y
      exact Or.inl (Or.inl ⟨rfl,rfl⟩)
    exact Or.inr (Or.inl ⟨y,e.ne.symm,yb,Or.inl ⟨rfl,rfl⟩⟩)
  by_cases xb : x=b
  · subst x
    by_cases ya : y=a
    · subst y
      exact Or.inl (Or.inr ⟨rfl,rfl⟩)
    exact Or.inr (Or.inr ⟨y,ya,e.ne.symm,Or.inl ⟨rfl,rfl⟩⟩)
  rcases (cover x y e).resolve_left xa |>.resolve_left xb with rfl|rfl
  · exact Or.inr (Or.inl ⟨x,xa,xb,Or.inr ⟨rfl,rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨x,xa,xb,Or.inr ⟨rfl,rfl⟩⟩)

private theorem classify_point (G : SimpleGraph V) {a b : V}
    (ne : a≠b) (cover : ∀ x y,G.Adj x y → x=a ∨ x=b ∨ y=a ∨ y=b)
    {x y : V} (e : G.Adj x y) {s : ℝ} (s0 : 0<s) (s1 : s<1) :
    let q := mix (position a b x) (position a b y) s
    (Pair x y a b ∧ -1<q.1 ∧ q.1<1 ∧ q.2=0) ∨
    (∃ z,z≠a ∧ z≠b ∧ Pair x y a z ∧ -1<q.1 ∧ q.1<0 ∧ 0<q.2 ∧
      q.2=(1+q.1)*hgt z) ∨
    (∃ z,z≠a ∧ z≠b ∧ Pair x y b z ∧ 0<q.1 ∧ q.1<1 ∧ 0<q.2 ∧
      q.2=(1-q.1)*hgt z) := by
  have cmp := edge_types G cover e
  dsimp only
  rcases cmp with base|⟨z,za,zb,side⟩|⟨z,za,zb,side⟩
  · refine Or.inl ⟨base,?_⟩
    rcases base with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [pos_l,pos_r ne,mix,Prod.fst,Prod.snd] <;> constructor <;>
      first | linarith | constructor <;> linarith
  · refine Or.inr (Or.inl ⟨z,za,zb,side,?_⟩)
    have h := hgt_pos z
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [pos_l,pos_o za zb,mix,Prod.fst,Prod.snd] <;>
      refine ⟨by linarith,by linarith,?_,by ring⟩
    · have hp := mul_pos s0 h
      linarith
    · have hp := mul_pos (sub_pos.mpr s1) h
      linarith
  · refine Or.inr (Or.inr ⟨z,za,zb,side,?_⟩)
    have h := hgt_pos z
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [pos_r ne,pos_o za zb,mix,Prod.fst,Prod.snd] <;>
      refine ⟨by linarith,by linarith,?_,by ring⟩
    · have hp := mul_pos s0 h
      linarith
    · have hp := mul_pos (sub_pos.mpr s1) h
      linarith

noncomputable def draw {G : SimpleGraph V} {a b : V}
    (ne : a≠b) (cover : ∀ x y,G.Adj x y → x=a ∨ x=b ∨ y=a ∨ y=b) :
    PlaneDrawing G where
  pos := position a b
  pos_injective := pos_inj ne
  arc x y _ := segmentPath (position a b x) (position a b y)
  embedded x y e := ((segmentPath _ _).continuous.isClosedEmbedding
    (segment_injective (fun h=>e.ne (pos_inj ne h)))).isEmbedding
  reverse_arc := by
    intro x y e
    apply Path.ext
    funext t
    change mix (position a b y) (position a b x) t =
      mix (position a b x) (position a b y) (1-(t:ℝ))
    apply Prod.ext <;> dsimp [mix] <;> ring
  avoids_vertex := by
    intro x y e v s hs hs' meet
    have H := classify_point G ne cover e hs hs'
    dsimp only at H
    change mix (position a b x) (position a b y) s=position a b v at meet
    rw [meet] at H
    rcases H with ⟨_,x₁,x₂,y₁⟩|⟨z,_,_,_,x₁,x₂,y₁,_⟩|⟨z,_,_,_,x₁,x₂,y₁,_⟩
    all_goals
      by_cases va : v=a
      · subst v; simp_all only [pos_l,Prod.fst,Prod.snd]; linarith
      · by_cases vb : v=b
        · subst v; simp_all only [pos_r ne,Prod.fst,Prod.snd]; linarith
        · have z := hgt_pos v
          simp_all only [pos_o va vb,Prod.fst,Prod.snd]; linarith
  interiors := by
    intro x y u v e f s t hs hs' ht ht' meet
    have A := classify_point G ne cover e hs hs'
    have B := classify_point G ne cover f ht ht'
    dsimp only at A B
    change mix (position a b x) (position a b y) s=
      mix (position a b u) (position a b v) t at meet
    rw [←meet] at B
    rcases A with ⟨ga,xa,xb,ya⟩|⟨z,_,_,ga,xa,xb,ya,ye⟩|⟨z,_,_,ga,xa,xb,ya,ye⟩ <;>
      rcases B with ⟨gb,xc,xd,yb⟩|⟨w,_,_,gb,xc,xd,yb,yf⟩|⟨w,_,_,gb,xc,xd,yb,yf⟩
    · exact pair_comp ga gb
    · linarith
    · linarith
    · linarith
    · have nz : 1+(mix (position a b x) (position a b y) s).1≠0 := by linarith
      have E : z=w := hgt_inj (mul_left_cancel₀ nz (ye.symm.trans yf))
      subst w
      exact pair_comp ga gb
    · linarith
    · linarith
    · linarith
    · have nz : 1-(mix (position a b x) (position a b y) s).1≠0 := by linarith
      have E : z=w := hgt_inj (mul_left_cancel₀ nz (ye.symm.trans yf))
      subst w
      exact pair_comp ga gb

theorem row5223 (G : SimpleGraph V) [DecidableRel G.Adj] {M : Family V}
    (m : MaxMatching (edges G) M) (small : M.card≤1) : BookTail.Planar G := by
  classical
  rcases SingleEdgeMaximalStructure.central_edge G m small with bot|⟨a,b,ab,cover⟩
  · subst G
    exact ⟨{
      pos := fun x=>(0,hgt x)
      pos_injective := fun _ _ h=>hgt_inj (congrArg Prod.snd h)
      arc := fun _ _ e=>e.elim
      embedded := fun _ _ e=>e.elim
      reverse_arc := fun _ _ e=>e.elim
      avoids_vertex := fun _ _ e=>e.elim
      interiors := fun _ _ _ _ e=>e.elim }⟩
  · refine ⟨draw ab.ne (fun x y e=>?_ )⟩
    rcases cover x y e with p|p
    · rcases (show x=a ∨ x=b by simpa using p) with p|p
      · exact Or.inl p
      · exact Or.inr (Or.inl p)
    · exact Or.inr (Or.inr (by simpa using p))

#print axioms row5223
end MaximumMatchingAugment.SingleEdgePlanar
