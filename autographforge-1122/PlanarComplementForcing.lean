import K33SubdivisionParity
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat

/-! A planar graph with disconnected complement has a connected
zero-forcing set no larger than its maximum degree. -/
namespace PlanarComplementForcing
open Finset SimpleGraph CubicAttachment ParitySegments
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Blue (S : Finset V) : ℕ→V→Prop
  | 0,v => v∈S
  | n+1,v => Blue S n v ∨ ∃ u,Blue S n u ∧ G.Adj u v ∧
       ∀ w,G.Adj u w→¬Blue S n w→w=v

def ConnectedForces (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected ∧ ∀ v,∃ t,Blue G S t v

noncomputable def number : ℕ :=
  sInf {n | ∃ S : Finset V,ConnectedForces G S ∧ S.card=n}

omit [Fintype V] [DecidableRel G.Adj] in
theorem center_connected {S : Finset V} {a : V} (ha : a∈S)
    (adj : ∀ b∈S,b≠a→G.Adj a b) : (G.induce (S : Set V)).Connected := by
  let c : (S : Set V) := ⟨a,ha⟩
  let _ : Nonempty (S : Set V) := ⟨c⟩
  have reaches (v : (S : Set V)) : (G.induce (S : Set V)).Reachable c v := by
    by_cases q : v.val=a
    · have eq : v=c := Subtype.ext q
      rw [eq]
    · have p : (G.induce (S : Set V)).Adj c v := adj v.val v.prop q
      exact p.reachable
  exact ⟨fun u v=>(reaches u).symm.trans (reaches v)⟩

def Universal (a : V) : Prop := ∀ b,b≠a → G.Adj a b
def AllBut (a b : V) : Prop := a≠b ∧ ¬G.Adj a b ∧ ∀ v,v≠a→v≠b→G.Adj a v

theorem universal_set [Nontrivial V] {a : V} (h : Universal G a) :
    ∃ S : Finset V,ConnectedForces G S ∧ S.card≤G.maxDegree := by
  obtain ⟨b,ba⟩ := exists_ne a
  let S := (univ : Finset V).erase b
  have aS : a∈S := mem_erase.mpr ⟨ba.symm,mem_univ _⟩
  have conn := center_connected G aS (fun v _ n=>h v n)
  have f : Blue G S 1 b := Or.inr ⟨a,aS,h b ba,fun w _ nw=>by
    by_contra d
    exact nw (show w∈S from mem_erase.mpr ⟨d,mem_univ _⟩)⟩
  have nb : G.neighborFinset a=(univ : Finset V).erase a := by
    ext x; simp [mem_erase]
    exact ⟨fun e=>e.ne.symm,h x⟩
  have card : S.card=G.degree a := by
    rw [←card_neighborFinset_eq_degree,nb]
    simp [S]
  exact ⟨S,⟨conn,fun t=>by
    by_cases nb : t=b
    · exact ⟨1,nb.symm ▸ f⟩
    · exact ⟨0,mem_erase.mpr ⟨nb,mem_univ _⟩⟩⟩,card ▸ G.degree_le_maxDegree a⟩

theorem almost_set {a b c : V} (h : AllBut G a b)
    (ca : c≠a) (bc : G.Adj b c) :
    ∃ S : Finset V,ConnectedForces G S ∧ S.card≤G.maxDegree := by
  classical
  let S := (univ : Finset V)\{b,c}
  have mem (x : V) : x∈S ↔ x≠b ∧ x≠c := by simp [S]
  have aS : a∈S := (mem a).mpr ⟨h.1,ca.symm⟩
  have con := center_connected G aS (fun v hv va=>h.2.2 v va ((mem v).mp hv).1)
  have f : Blue G S 1 c := Or.inr ⟨a,aS,h.2.2 c ca bc.ne.symm,fun w aw n=>by
    by_contra q
    have d : w≠b := fun r=>h.2.1 (r ▸ aw)
    exact n ((mem w).mpr ⟨d,q⟩)⟩
  have g : Blue G S 2 b := Or.inr ⟨c,f,bc.symm,fun w _ nw=>by
    by_contra d
    by_cases wb : w=c
    · exact nw (wb.symm ▸ f)
    · exact nw (Or.inl ((mem w).mpr ⟨d,wb⟩))⟩
  have nb : G.neighborFinset a=(univ : Finset V)\{a,b} := by
    ext x
    simp [mem_sdiff]
    exact ⟨fun e=>⟨e.ne.symm,fun r=>h.2.1 (r ▸ e)⟩,fun e=>h.2.2 x e.1 e.2⟩
  have card : S.card=G.degree a := by
    rw [←card_neighborFinset_eq_degree,nb]
    have A := card_sdiff_add_card_eq_card (subset_univ ({a,b}:Finset V))
    have B := card_sdiff_add_card_eq_card (subset_univ ({b,c}:Finset V))
    rw [card_pair h.1] at A
    rw [card_pair bc.ne] at B
    change S.card+2=_ at B
    omega
  refine ⟨S,⟨con,?_⟩,?_⟩
  · intro w
    by_cases d : w=b
    · exact ⟨2,d.symm ▸ g⟩
    · by_cases e : w=c
      · exact ⟨1,e.symm ▸ f⟩
      · exact ⟨0,(mem w).mpr ⟨d,e⟩⟩
  · rw [card]
    exact G.degree_le_maxDegree a

omit [Fintype V] [DecidableRel G.Adj] in
theorem cross_adj {x y : V} (e : ¬Gᶜ.Reachable x y) : G.Adj x y := by
  classical
  have ne : x≠y := fun h=>e (h ▸ Reachable.refl _)
  by_contra h
  exact e ((show Gᶜ.Adj x y from ⟨ne,h⟩).reachable)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem complement_options (x : V)
    (noU : ¬Universal G x) :
    (∃ y,AllBut G x y ∧ Gᶜ.Reachable x y) ∨
    ∃ a : Fin 3→V,Function.Injective a ∧ ∀ i,Gᶜ.Reachable x (a i) := by
  classical
  unfold Universal at noU
  push Not at noU
  obtain ⟨y,yx,n⟩ := noU
  have xy : Gᶜ.Adj x y := ⟨yx.symm,n⟩
  by_cases z : ∃ z,z≠x ∧ z≠y ∧ Gᶜ.Reachable x z
  · obtain ⟨z,zx,zy,xz⟩ := z
    let a : Fin 3→V := ![x,y,z]
    have inj : Function.Injective a := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp_all [a,yx.symm,zx.symm,zy.symm]
    exact Or.inr ⟨a,inj,fun i=>by fin_cases i; exacts [.refl _,xy.reachable,xz]⟩
  · push Not at z
    refine Or.inl ⟨y,⟨yx.symm,n,?_⟩,xy.reachable⟩
    intro w wx wy
    by_contra ng
    exact z w wx wy ((show Gᶜ.Adj x w from ⟨wx.symm,ng⟩).reachable)

omit [Fintype V] [DecidableRel G.Adj] in
def complete_crossing_subdivision (A B : Fin 3→V)
    (ia : Function.Injective A) (ib : Function.Injective B)
    (all : ∀ u v,G.Adj (A u) (B v)) : K33Subdivision G where
  left := A
  right := B
  right_inj := ib
  link u v := [A u,B v]
  head_link := by simp
  tail_link := by simp
  adj_link := by
    intro i j e he
    simp [segments] at he
    subst e
    exact all i j
  independent_links := by
    intro i j k l ik jl e he f hf
    simp [segments] at he hf
    subst e f
    exact ⟨fun h=>ik (ia h),(all i l).ne,(all k j).ne.symm,fun h=>jl (ib h)⟩

theorem planar_disconnected_complement [Nontrivial V]
    (drawing : PlanarTheorem.HasIndependentEdgeDrawing G)
    (discon : ∃ a b,¬Gᶜ.Reachable a b) :
    ∃ S : Finset V,ConnectedForces G S ∧ S.card≤G.maxDegree := by
  classical
  by_cases U : ∃ x,Universal G x
  · obtain ⟨x,h⟩ := U
    exact universal_set G h
  push Not at U
  obtain ⟨a,b,cross⟩ := discon
  rcases complement_options G a (U a) with ⟨t,A,at'⟩|⟨A,iA,aR⟩
  · have tR : ¬Gᶜ.Reachable t b := fun u=>cross (at'.trans u)
    exact almost_set G A (fun e=>cross (e ▸ Reachable.refl _)) (cross_adj G tR)
  rcases complement_options G b (U b) with ⟨t,B,bt'⟩|⟨B,iB,bR⟩
  · have tR : ¬Gᶜ.Reachable t a := fun u=>cross ((bt'.trans u).symm)
    exact almost_set G B (fun e=>cross (e ▸ Reachable.refl _)) (cross_adj G tR)
  · have adj (x y : Fin 3) : G.Adj (A x) (B y) :=
      cross_adj G (fun p=>cross ((aR x).trans (p.trans (bR y).symm)))
    exact (complete_crossing_subdivision G A B iA iB adj).no_drawing drawing |>.elim

theorem number_le_max_degree [Nontrivial V]
    (drawing : PlanarTheorem.HasIndependentEdgeDrawing G)
    (discon : ∃ a b,¬Gᶜ.Reachable a b) : number G≤G.maxDegree := by
  obtain ⟨S,F,B⟩ := planar_disconnected_complement G drawing discon
  exact (Nat.sInf_le (s:={n | ∃ S : Finset V,ConnectedForces G S ∧ S.card=n})
    ⟨S,F,rfl⟩).trans B

#print axioms planar_disconnected_complement
#print axioms number_le_max_degree
end PlanarComplementForcing
