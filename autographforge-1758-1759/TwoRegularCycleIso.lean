import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Every finite connected 2-regular simple graph is a cycle. -/
namespace CompleteCycle
open Finset SimpleGraph
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem regular_two_iso (conn : G.Connected) (deg : ∀ v,G.degree v=2) :
    ∃ k : ℕ,Nonempty (cycleGraph (k+3) ≃g G) := by
  classical
  have C : ∃ v : V,∃ p : G.Walk v v,p.IsCycle := by
    by_contra no
    have ac : G.IsAcyclic := fun v p hp=>no ⟨v,p,hp⟩
    have tree : G.IsTree := ⟨conn,ac⟩
    have M := tree.card_edgeFinset
    have E := G.sum_degrees_eq_twice_card_edges
    simp only [deg,sum_const,card_univ,smul_eq_mul] at E
    omega
  obtain ⟨v,p,h⟩ := C
  have b := h.three_le_length
  let k := p.length-3
  have count : p.length=k+3 := by dsimp [k]; omega
  let n := k+3
  have contains : cycleGraph n ⊑ G :=
    (cycleGraph_isContained_iff (by dsimp [n]; omega)).mpr ⟨v,p,h,count⟩
  obtain ⟨F⟩ := contains
  have full_neighbors (x : Fin n) :
      ((cycleGraph n).neighborFinset x).map F.toEmbedding=G.neighborFinset (F x) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,mem,rfl⟩ := mem_map.mp hz
      exact (G.mem_neighborFinset _ _).mpr (F.toHom.map_rel ((cycleGraph n).mem_neighborFinset _ _ |>.mp mem))
    · rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,deg]
      exact cycleGraph_degree_three_le.ge
  have closed {a b : V} (ha : a∈Set.range F) (e : G.Adj a b) : b∈Set.range F := by
    obtain ⟨i,rfl⟩ := ha
    have hb := (G.mem_neighborFinset (F i) b).mpr e
    rw [←full_neighbors i] at hb
    obtain ⟨j,_,jval⟩ := mem_map.mp hb
    exact ⟨j,jval⟩
  have stay {a b : V} (w : G.Walk a b) (ha : a∈Set.range F) : b∈Set.range F := by
    induction w with
    | nil => exact ha
    | cons e _ ih => exact ih (closed ha e)
  let i : Fin n := ⟨0,by dsimp [n]; omega⟩
  have surj : Function.Surjective F := fun x=>stay (conn (F i) x).some ⟨i,rfl⟩
  let iso : cycleGraph n ≃g G := ⟨Equiv.ofBijective F ⟨F.injective,surj⟩,by
      intro x y
      change G.Adj (F x) (F y) ↔ (cycleGraph n).Adj x y
      constructor
      · intro e
        have m := (G.mem_neighborFinset _ _).mpr e
        rw [←full_neighbors x] at m
        obtain ⟨z,h,e⟩ := mem_map.mp m
        have q : z=y := F.injective e
        exact ((cycleGraph n).mem_neighborFinset _ _).mp (q ▸ h)
      · exact F.toHom.map_rel⟩
  exact ⟨k,⟨iso⟩⟩

theorem nontrivial_eulerian_subcubic_iso (conn : G.Connected)
    (nt : 2≤Fintype.card V) (even : ∀ v,Even (G.degree v))
    (cap : ∀ v,G.degree v≤3) : ∃ k : ℕ,Nonempty (cycleGraph (k+3) ≃g G) := by
  apply regular_two_iso G conn
  intro v
  have H : ∃ w : V,w≠v := by
    have J : 1<(univ : Finset V).card := by rw [card_univ]; omega
    obtain ⟨a,_,b,_,dif⟩ := one_lt_card.mp J
    by_cases vv : a=v
    · exact ⟨b,fun e=>dif (vv.trans e.symm)⟩
    · exact ⟨a,vv⟩
  obtain ⟨w,wv⟩ := H
  have dv : 0<G.degree v := by
    obtain ⟨q⟩ := conn v w
    cases q with
    | nil => exact (wv rfl).elim
    | cons ed _ =>
      rw [←card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨_,(G.mem_neighborFinset _ _).mpr ed⟩
  obtain ⟨l,e⟩ := even v
  have u := cap v
  omega

#print axioms regular_two_iso
#print axioms nontrivial_eulerian_subcubic_iso
end CompleteCycle
