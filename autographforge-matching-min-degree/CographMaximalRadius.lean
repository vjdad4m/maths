import TriangleFreeMaximalDegree
import MatchingMetricBase
import Normalized1816

namespace MaximumMatchingAugment.CographMaximalRadius
open SimpleGraph Finset MatchingTotal
open private pathOfFour from CographStructure1816
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem nbr (conn : G.Connected) (x : V) : ∃ y,G.Adj x y := by
  obtain ⟨z,ne⟩ := exists_ne x
  exact (conn x z).nonempty_neighborSet_left ne.symm

private theorem covers_of_singleton {a b : V}
    (m : MaxMatching (edges G) ({({a,b}:Finset V)}:Family V)) :
    ∀ x y,G.Adj x y → x∈({a,b}:Finset V) ∨ y∈({a,b}:Finset V) := by
  intro x y e
  have E : ({x,y}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨x,y,e,rfl⟩
  obtain ⟨p,hp,hn⟩ := m.2.2 _ E
  obtain rfl := mem_singleton.mp hp
  obtain ⟨z,z1,z2⟩ := not_disjoint_iff.mp hn
  rcases (show z=x ∨ z=y by simpa using z1) with rfl|rfl
  · exact .inl z2
  · exact .inr z2

private theorem universal_of_singleton {a b : V} (ab : G.Adj a b)
    (m : MaxMatching (edges G) ({({a,b}:Finset V)}:Family V))
    (conn : G.Connected) (cog : CographResidue1816.Cograph G) :
    ∃ x,MatchingMetricBase.Universal G x := by
  by_contra! h
  have ex (t : V) : ∃ x,x≠t ∧ ¬G.Adj t x := by
    have := h t
    unfold MatchingMetricBase.Universal at this
    push Not at this
    obtain ⟨x,tx,notAdj⟩ := this
    exact ⟨x,tx.symm,notAdj⟩
  obtain ⟨x,xb,bx⟩ := ex b
  obtain ⟨y,ya,ay⟩ := ex a
  have xa : x≠a := fun e=>bx (e.symm ▸ ab.symm)
  have yb : y≠b := fun e=>ay (e.symm ▸ ab)
  have xout : x∉({a,b}:Finset V) := by simp [xa,xb]
  have yout : y∉({a,b}:Finset V) := by simp [ya,yb]
  obtain ⟨v,xv⟩ := nbr G conn x
  obtain ⟨w,yw⟩ := nbr G conn y
  have va : v=a := by
    have hh := (covers_of_singleton G m x v xv).resolve_left xout
    rcases (show v=a ∨ v=b by simpa using hh) with rfl|rfl
    · rfl
    · exact (bx xv.symm).elim
  have wb : w=b := by
    have hh := (covers_of_singleton G m y w yw).resolve_left yout
    rcases (show w=a ∨ w=b by simpa using hh) with rfl|rfl
    · exact (ay yw.symm).elim
    · rfl
  have xy : ¬G.Adj x y := fun e=>yout ((covers_of_singleton G m x y e).resolve_left xout)
  exact cog (pathOfFour G (va ▸ xv) ab (wb ▸ yw.symm) (fun e=>bx e.symm) xy ay)

theorem maximal_ge_radius {M : Family V} (m : MaxMatching (edges G) M)
    (conn : G.Connected) (cog : CographResidue1816.Cograph G) :
    MatchingMetricBase.radius G≤M.card := by
  have n2 : 2≤Fintype.card V := Fintype.one_lt_card
  have R : MatchingMetricBase.radius G≤2 := by
    obtain ⟨x⟩ := conn.nonempty
    refine (Nat.sInf_le (Set.mem_range_self x)).trans ?_
    exact Finset.sup_le (fun y _=>CographResidue1816.dist_le_two G n2 conn cog x y)
  by_cases large : 2≤M.card
  · omega
  · obtain ⟨x⟩ := conn.nonempty
    obtain ⟨y,xy⟩ := nbr G conn x
    have pos := TriangleFreeMaximalDegree.maximal_pos G m xy
    have one : M.card=1 := by omega
    obtain ⟨p,rfl⟩ := card_eq_one.mp one
    have pe : p∈edges G := m.1 (mem_singleton_self _)
    obtain ⟨a,b,ab,rfl⟩ := (edge_iff' G _).mp pe
    obtain ⟨v,u⟩ := universal_of_singleton G ab m conn cog
    rw [card_singleton]
    exact MatchingMetricBase.radius_le_one_of_universal G u

theorem row5196 {M : Family V} (m : MaxMatching (edges G) M) (conn : G.Connected)
    (h : M.card<MatchingMetricBase.radius G) : ¬ CographResidue1816.Cograph G :=
  fun cog=>not_lt_of_ge (maximal_ge_radius G m conn cog) h

theorem row5209 {M : Family V} (m : MaxMatching (edges G) M) (conn : G.Connected)
    (h : 10*M.card+8≤7*CographResidue1816.diameter G) : ¬ CographResidue1816.Cograph G := by
  intro cog
  have n2 : 2≤Fintype.card V := Fintype.one_lt_card
  have dia : CographResidue1816.diameter G≤2 :=
    Finset.sup_le (fun x _=>Finset.sup_le (fun y _=>CographResidue1816.dist_le_two G n2 conn cog x y))
  obtain ⟨x⟩ := conn.nonempty
  obtain ⟨y,xy⟩ := nbr G conn x
  have pos := TriangleFreeMaximalDegree.maximal_pos G m xy
  omega

#print axioms maximal_ge_radius
#print axioms row5196
#print axioms row5209
end MaximumMatchingAugment.CographMaximalRadius
