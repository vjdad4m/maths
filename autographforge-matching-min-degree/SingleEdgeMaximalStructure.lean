import MaximalEdgeBudget
import BookTail

namespace MaximumMatchingAugment.SingleEdgeMaximalStructure
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem central_edge {M : Family V} (m : MaxMatching (edges G) M) (small : M.card≤1) :
    G=⊥ ∨ ∃ a b,G.Adj a b ∧ ∀ x y,G.Adj x y →
      x∈({a,b}:Finset V) ∨ y∈({a,b}:Finset V) := by
  by_cases zero : M.card=0
  · left
    have none := card_eq_zero.mp zero
    ext x y
    constructor
    · intro adj
      have e : ({x,y}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨x,y,adj,rfl⟩
      obtain ⟨p,hp,_⟩ := m.2.2 _ e
      rw [none] at hp
      exact False.elim (notMem_empty _ hp)
    · exact False.elim
  · right
    obtain ⟨p,one⟩ := card_eq_one.mp (show M.card=1 by omega)
    have pm : p∈M := by rw [one]; exact mem_singleton_self _
    obtain ⟨a,b,ab,rfl⟩ := (edge_iff' G _).mp (m.1 pm)
    refine ⟨a,b,ab,fun x y h=>?_⟩
    have e : ({x,y}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨x,y,h,rfl⟩
    obtain ⟨p,hp,n⟩ := m.2.2 _ e
    rw [one] at hp
    obtain rfl := mem_singleton.mp hp
    obtain ⟨z,z₁,z₂⟩ := not_disjoint_iff.mp n
    rcases (show z=x ∨ z=y by simpa using z₁) with rfl|rfl
    · exact .inl z₂
    · exact .inr z₂

theorem row5219 {M : Family V} (m : MaxMatching (edges G) M) (small : M.card≤1) :
    G.CliqueFree 4 := by
  classical
  intro S cl
  have cap_clique {C : Finset V} (cap : C.card≤2)
      (hits : ∀ x y,G.Adj x y → x∈C ∨ y∈C) : False := by
    by_cases sub : S⊆C
    · have h := card_le_card sub
      rw [cl.card_eq] at h
      omega
    · obtain ⟨p,pm,pn⟩ := not_subset.mp sub
      have incl : S⊆insert p C := by
        intro q qm
        by_cases eq : q=p
        · rw [eq]; exact mem_insert_self _ _
        · exact mem_insert_of_mem ((hits p q (cl.isClique pm qm (Ne.symm eq))).resolve_left pn)
      have all := card_le_card incl
      have add := card_insert_le p C
      rw [cl.card_eq] at all
      omega
  rcases central_edge G m small with bot|⟨a,b,ab,p⟩
  · apply cap_clique (C:=∅) (by simp)
    intro x y h
    rw [bot] at h
    exact h.elim
  · exact cap_clique (C:={a,b}) (by simp [ab.ne]) p

theorem row5220 {M : Family V} (m : MaxMatching (edges G) M) (small : M.card≤1) :
    BookTail.Chordal G := by
  classical
  rcases central_edge G m small with bot|⟨a,b,ab,p⟩
  · apply BookTail.chordal_of_elimination G (fun _=>0)
    intro x y z xy _ _ _ _
    rw [bot] at xy
    exact xy.elim
  · let C : Finset V := {a,b}
    let r (x : V) : ℕ := if x∈C then 0 else 1
    apply BookTail.chordal_of_elimination G r
    intro x y z xy xz yz ry rz
    have c : y∈C ∧ z∈C := by
      by_cases xC : x∈C
      · constructor
        · by_contra yn
          simp [r,xC,yn] at ry
        · by_contra zn
          simp [r,xC,zn] at rz
      · exact ⟨(p x y xy).resolve_left xC,(p x z xz).resolve_left xC⟩
    rcases (show y=a ∨ y=b by simpa [C] using c.1) with hy|hy <;>
      rcases (show z=a ∨ z=b by simpa [C] using c.2) with hz|hz <;> subst y z
    · exact (yz rfl).elim
    · exact ab
    · exact ab.symm
    · exact (yz rfl).elim

theorem row5225 [Nonempty V] {M : Family V} (m : MaxMatching (edges G) M) (small : M.card≤1) :
    ¬G.IsRegularOfDegree 3 := by
  intro c
  obtain ⟨a⟩ := ‹Nonempty V›
  have size := G.degree_lt_card_verts a
  rw [c a] at size
  have budget := MaximalEdgeBudget.cubic_budget G m c
  omega

#print axioms row5219
#print axioms row5220
#print axioms row5225
end MaximumMatchingAugment.SingleEdgeMaximalStructure
