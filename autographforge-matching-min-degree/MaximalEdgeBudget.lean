import MaximalMatchingPSD
import MatchingCubicParity
import CubicResidue
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

namespace MaximumMatchingAugment.MaximalEdgeBudget
open Finset SimpleGraph MatchingTotal
open scoped Sym2
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def cover (p : Finset V) : Finset (Sym2 V) :=
  p.biUnion (G.incidenceFinset ·)

private theorem pair_cover_bound {a b : V} (ab : G.Adj a b) {d : ℕ}
    (cap : ∀ v,G.degree v≤d) : (cover G {a,b}).card≤2*d-1 := by
  let A := G.incidenceFinset a
  let B := G.incidenceFinset b
  have E : cover G {a,b}=A∪B := by
    ext e
    simp [cover,A,B]
  rw [E]
  have v : s(a,b)∈A∩B := by
    simp only [A,B,mem_inter,incidenceFinset_eq_filter,mem_filter]
    exact ⟨⟨G.mem_edgeFinset.mpr ab,by simp⟩,⟨G.mem_edgeFinset.mpr ab,by simp⟩⟩
  have pos := card_pos.mpr ⟨_,v⟩
  have size := card_union_add_card_inter A B
  have aD := cap a
  have bD := cap b
  rw [G.card_incidenceFinset_eq_degree,G.card_incidenceFinset_eq_degree] at size
  omega

theorem edge_budget {M : Family V} (m : MaxMatching (edges G) M) {d : ℕ}
    (cap : ∀ v,G.degree v≤d) : G.edgeFinset.card≤(2*d-1)*M.card := by
  classical
  have covers : G.edgeFinset⊆M.biUnion (cover G) := by
    intro e he
    have em : e.toFinset∈edges G := mem_image.mpr ⟨e,he,rfl⟩
    obtain ⟨p,hp,hit⟩ := m.2.2 _ em
    obtain ⟨v,v1,v2⟩ := not_disjoint_iff.mp hit
    have iv : e∈G.incidenceFinset v := by
      rw [incidenceFinset_eq_filter,mem_filter]
      exact ⟨he,by simpa using v1⟩
    exact mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨v,v2,iv⟩⟩
  calc
    G.edgeFinset.card ≤ (M.biUnion (cover G)).card := card_le_card covers
    _ ≤ ∑ p∈M,(cover G p).card := card_biUnion_le
    _ ≤ ∑ _p∈M,(2*d-1) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨a,b,e,rfl⟩ := (edge_iff' G _).mp (m.1 hp)
      exact pair_cover_bound G e cap
    _ = _ := by simp [Nat.mul_comm]

theorem row5180_5181 {M : Family V} (m : MaxMatching (edges G) M)
    (bad : 5*M.card<G.edgeFinset.card) : ¬∀ v,G.degree v≤3 :=
  fun cap=>not_lt_of_ge (by simpa using edge_budget G m cap) bad

theorem cubic_budget {M : Family V} (m : MaxMatching (edges G) M)
    (c : G.IsRegularOfDegree 3) : 3*Fintype.card V≤10*M.card := by
  have B : G.edgeFinset.card≤5*M.card := edge_budget G m (d:=3) (fun v=>(c v).le)
  have f := G.sum_degrees_eq_twice_card_edges
  have cc (v : V) : G.degree v=3 := c v
  simp only [cc,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at f
  exact (by omega : 3*Fintype.card V≤10*M.card)

theorem regular_ratio {M N : Family V} {d : ℕ} (m : MaxMatching (edges G) M)
    (n : N⊆edges G) (mat : Matching N) (reg : G.IsRegularOfDegree d) :
    d*N.card≤(2*d-1)*M.card := by
  have c := MaximalMatchingPSD.maximum_used_card G n mat
  have usedCap := card_le_univ (used N)
  rw [c] at usedCap
  have mult := Nat.mul_le_mul_right d usedCap
  have total := G.sum_degrees_eq_twice_card_edges
  have cc (v : V) : G.degree v=d := reg v
  simp only [cc,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at total
  have B := edge_budget G m (fun v=>(reg v).le)
  have c2 : 2*(d*N.card)≤2*G.edgeFinset.card := by
    simpa [Nat.mul_assoc,Nat.mul_comm d N.card,total] using mult
  omega

theorem row5186 {M : Family V} (m : MaxMatching (edges G) M)
    {A : Finset V} (feasible : (∑ v∈A,G.degree v)≤G.edgeFinset.card)
    (bad : 5*M.card<3*A.card) : ¬G.IsRegularOfDegree 3 := by
  intro c
  have cc (v : V) : G.degree v=3 := c v
  simp only [cc,sum_const,nsmul_eq_mul,Nat.cast_id] at feasible
  have b : G.edgeFinset.card≤5*M.card := edge_budget G m (d:=3) (fun v=>(c v).le)
  omega

theorem row5171 {M : Family V} (m : MaxMatching (edges G) M)
    {r : ℕ} (replay : CubicResidue.Replay ((univ : Finset V).val.map (fun v=>G.degree v)) r)
    (bad : 5*M.card+3<6*r) : ¬G.IsRegularOfDegree 3 := by
  intro c
  have b := cubic_budget G m c
  have rE := CubicResidue.exact_cubic_order G c replay
  have ev := cubic_order_even G c
  omega

#print axioms regular_ratio
#print axioms row5186
#print axioms row5171

namespace Witness
abbrev W := Fin 14
def O (a b : W) : Prop :=
  (a.val<4 ∧ b.val=a.val+4) ∨ (a.val<4 ∧ 11≤b.val) ∨
  (4≤a.val ∧ a.val<8 ∧ 8≤b.val ∧ b.val<11)
instance (a b : W) : Decidable (O a b) := by unfold O; infer_instance

def graph : SimpleGraph W where
  Adj a b := O a b ∨ O b a
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun a h=>by rcases h with h|h <;> change O a a at h <;> unfold O at h <;> omega⟩

instance : DecidableRel graph.Adj := fun a b=>show Decidable (O a b ∨ O b a) by infer_instance

def sparse : Family W := {{0,4},{1,5},{2,6},{3,7}}
def full : Family W := {{0,11},{1,12},{2,13},{4,8},{5,9},{6,10},{3,7}}

theorem regular : graph.IsRegularOfDegree 4 := by unfold IsRegularOfDegree; decide

private theorem sparse_at (a : W) (h : a.val<8) : ∃ p∈sparse,a∈p := by
  fin_cases a
  · exact ⟨{0,4},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{2,6},by decide,by decide⟩
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{0,4},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{2,6},by decide,by decide⟩
  · exact ⟨{3,7},by decide,by decide⟩
  · exact False.elim ((by decide : ¬((8:W).val<8)) h)
  · exact False.elim ((by decide : ¬((9:W).val<8)) h)
  · exact False.elim ((by decide : ¬((10:W).val<8)) h)
  · exact False.elim ((by decide : ¬((11:W).val<8)) h)
  · exact False.elim ((by decide : ¬((12:W).val<8)) h)
  · exact False.elim ((by decide : ¬((13:W).val<8)) h)

private theorem oriented_low {a b : W} (e : O a b) : a.val<8 := by
  rcases e with ⟨h,_⟩|⟨h,_⟩|⟨_,h,_,_⟩ <;> omega

private theorem covers_edges (a b : W) (e : graph.Adj a b) :
    ∃ p∈sparse,¬Disjoint ({a,b}:Finset W) p := by
  change O a b ∨ O b a at e
  rcases e with h|h
  · obtain ⟨p,hp,ap⟩ := sparse_at a (oriented_low h)
    exact ⟨p,hp,not_disjoint_iff.mpr ⟨a,mem_insert_self _ _,ap⟩⟩
  · obtain ⟨p,hp,bp⟩ := sparse_at b (oriented_low h)
    exact ⟨p,hp,not_disjoint_iff.mpr ⟨b,by simp,bp⟩⟩

theorem sparse_maximal : MaxMatching (edges graph) sparse := by
  refine ⟨by decide,?_ ,?_⟩
  · intro p hp q hq ne
    simp only [sparse,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl
    all_goals first | decide | exact (ne rfl).elim
  · intro p hp
    obtain ⟨a,b,h,rfl⟩ := (edge_iff' graph _).mp hp
    exact covers_edges a b h

theorem full_matching : full⊆edges graph ∧ Matching full := by
  refine ⟨by decide,?_⟩
  intro p hp q hq ne
  simp only [full,mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | decide | exact (ne rfl).elim

theorem exact_matching_witness :
    ∃ M N : Family W,MaxMatching (edges graph) M ∧ IsMaximum graph N ∧
      M.card=4 ∧ N.card=7 ∧ ∀ T,MaxMatching (edges graph) T → 4≤T.card := by
  have full_sz : full.card=7 := by decide
  have sparse_sz : sparse.card=4 := by decide
  have full_max : IsMaximum graph full := by
    refine ⟨full_matching.1,full_matching.2,?_⟩
    intro T ht hm
    have h : (used T).card=2*T.card := by
      unfold used
      change (T.biUnion (fun p=>p)).card=2*T.card
      rw [card_biUnion hm]
      calc
        _ = ∑ _p∈T,2 := sum_congr rfl fun p hp=>by
          obtain ⟨a,b,e,rfl⟩ := (edge_iff' graph _).mp (ht hp)
          exact card_pair e.ne
        _ = _ := by simp [Nat.mul_comm]
    have cap := card_le_univ (used T)
    rw [Fintype.card_fin] at cap
    omega
  refine ⟨sparse,full,sparse_maximal,full_max,sparse_sz,full_sz,?_⟩
  intro T h
  have B := edge_budget graph h (fun a=>(regular a).le)
  have ec : graph.edgeFinset.card=28 := by decide
  rw [ec] at B
  omega

theorem row5187_counterexample :
    graph.IsRegularOfDegree 4 ∧
      ∃ M N,MaxMatching (edges graph) M ∧ IsMaximum graph N ∧ 5*M.card<3*N.card := by
  obtain ⟨M,N,hM,hN,h₁,h₂,_⟩ := exact_matching_witness
  exact ⟨regular,M,N,hM,hN,by omega⟩

#print axioms row5187_counterexample
end Witness

#print axioms edge_budget
#print axioms row5180_5181
#print axioms cubic_budget
end MaximumMatchingAugment.MaximalEdgeBudget
