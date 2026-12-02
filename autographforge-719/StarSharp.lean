import BipartiteExactK
import CompleteBipartiteZ
import JoinForcing

/-! Exact star values exhibit sharpness in both cograph join bounds. -/
namespace PlanarComplementForcing.TwoSides
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem star_values [Nontrivial V] {label : V→Bool} (co : BipartiteComplete G label)
    (one : (side label false).card=1) (many : 3≤(side label true).card) :
    number G=(side label true).card ∧
    TriangleForcing.forcingNumber G 1=(side label true).card-1 ∧
    TriangleForcing.forcingNumber G 2=(side label true).card-2 := by
  classical
  obtain ⟨a,aa⟩ := card_eq_one.mp one
  let q := (side label true).card
  have n : Fintype.card V=q+1 := by
    have H := side_partition label (∅ : Finset V)
    simp only [sdiff_empty,one,card_univ] at H
    exact H.symm.trans (Nat.add_comm _ _)
  have a0 : label a=false := (mem_side label _ _).mp (aa.symm ▸ mem_singleton_self _)
  have sid : ∀ b : Bool,∃ v,label v=b := by
    intro b
    cases b
    · exact ⟨a,a0⟩
    · obtain ⟨b,hb⟩ := card_pos.mp (show 0<(side label true).card by omega)
      exact ⟨b,(mem_side label _ _).mp hb⟩
  have f1 : TriangleForcing.forcingNumber G 1=q-1 := by
    rw [exact_k G co sid,one,n,min_eq_left (show 1≤(side label true).card by omega)]
    change max 1 (q+1-(1+1))=q-1
    omega
  have f2 : TriangleForcing.forcingNumber G 2=q-2 := by
    rw [exact_k G co sid,one,n,min_eq_left (show 2≤(side label true).card by omega)]
    change max 1 (q+1-(1+2))=q-2
    omega
  have outside {u : V} (ne : u≠a) : label u=true := by
    cases h : label u
    · have h' := (mem_side label false u).mpr h
      rw [aa,mem_singleton] at h'
      exact (ne h').elim
    · rfl
  have universal : Universal G a := fun v ve=>(co a v).mpr (by rw [a0,outside ve]; decide)
  have lower {S : Finset V} (force : ConnectedForces G S) : q≤S.card := by
    have F := blue_to_forces G force.2
    have upF : TriangleForcing.forcingNumber G 1≤S.card :=
      Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ TriangleForcing.Forces G 1 D}) ⟨S,rfl,F⟩
    rw [f1] at upF
    have inside : a∈S := by
      by_contra n
      have tag (v : (S : Set V)) : label v.val=true :=
        outside (fun e=>n (e ▸ v.prop))
      have no (u v : (S : Set V)) : ¬(G.induce (S : Set V)).Adj u v := by
        intro e
        have f := (co u.val v.val).mp e
        exact f ((tag u).trans (tag v).symm)
      have small : S.card≤1 := card_le_one.mpr (fun x hx y hy=>by
        let u : (S : Set V) := ⟨x,hx⟩
        let v : (S : Set V) := ⟨y,hy⟩
        have same {i j : (S : Set V)} (p : (G.induce (S : Set V)).Walk i j) : i=j := by
          cases p with
          | nil => rfl
          | cons first _ => exact (no _ _ first).elim
        exact congrArg Subtype.val (same (force.1 u v).some))
      change 3≤q at many
      omega
    have noCenter : ((side label false)\S).card=0 := by
      rw [aa]
      simp [inside]
    have other := white_side_bound G co 1 F true
    have sum := side_partition label S
    have num := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ,n] at num
    omega
  obtain ⟨S,hs,hS⟩ := universal_set G universal
  have ub := hS.trans (maxdegree_bound G)
  rw [n] at ub
  have c : S.card=q := le_antisymm (by omega) (lower hs)
  let A : Set ℕ := {n | ∃ T : Finset V,ConnectedForces G T ∧ T.card=n}
  have Yes : q∈A := ⟨S,hs,c⟩
  obtain ⟨T,F,Tc⟩ := Nat.sInf_mem (s:=A) ⟨_,Yes⟩
  have e : T.card=number G := Tc
  exact ⟨le_antisymm (Nat.sInf_le Yes) (e ▸ lower F),f1,f2⟩

theorem three_leaf_star :
    number (Bipartite.G 1 3)=3 ∧
    TriangleForcing.forcingNumber (Bipartite.G 1 3) 1=2 ∧
    TriangleForcing.forcingNumber (Bipartite.G 1 3) 2=1 := by
  let : Nontrivial (Bipartite.V 1 3) := ⟨⟨Sum.inl 0,Sum.inr 0,by simp⟩⟩
  have co : BipartiteComplete (Bipartite.G 1 3) Bipartite.side := fun _ _=>Iff.rfl
  have Q : (side (Bipartite.side (p:=1) (q:=3)) true).card=3 := by decide
  have h := star_values (Bipartite.G 1 3) co (by decide) (by rw [Q])
  rw [Q] at h
  exact h

#print axioms star_values
#print axioms three_leaf_star
end PlanarComplementForcing.TwoSides
