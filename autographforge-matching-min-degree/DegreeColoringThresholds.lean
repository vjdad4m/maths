import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import ClawFreeTreePath

namespace MaximumMatchingAugment.DegreeColoringThresholds
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem no_three_neighbors (h : G.maxDegree<3) (a x y z : V)
    (ax : G.Adj a x) (ay : G.Adj a y) (az : G.Adj a z)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) : False := by
  classical
  have sub : ({x,y,z}:Finset V)⊆G.neighborFinset a := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact (G.mem_neighborFinset _ _).mpr ax
    · exact (G.mem_neighborFinset _ _).mpr ay
    · exact (G.mem_neighborFinset _ _).mpr az
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp [xy,xz]),card_pair yz,card_neighborFinset_eq_degree] at c
  have d := G.degree_le_maxDegree a
  omega

omit [DecidableEq V] in
theorem row5120 (h : G.maxDegree<3) : G.CliqueFree 4 := by
  classical
  intro S s
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<S.card by rw [s.card_eq]; decide)
  have incl : S.erase v ⊆ G.neighborFinset v := by
    intro w hw
    obtain ⟨n,m⟩ := mem_erase.mp hw
    exact (G.mem_neighborFinset _ _).mpr (s.isClique hv m n.symm)
  have card := card_le_card incl
  rw [card_erase_of_mem hv,s.card_eq,card_neighborFinset_eq_degree] at card
  have d := G.degree_le_maxDegree v
  omega

omit [DecidableEq V] in
theorem row5122 (h : G.maxDegree<3) : ClawFreeTree.ClawFree G := by
  intro a x y z ax ay az xy xz yz
  exact False.elim (no_three_neighbors G h a x y z ax ay az xy xz yz)

theorem greedy_coloring : G.Colorable (G.maxDegree+1) := by
  classical
  let k := G.maxDegree+1
  have extend (S : Finset V) : ∃ f : V → Fin k,
      ∀ a∈S,∀ b∈S,G.Adj a b → f a≠f b := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _=>⟨0,by dsimp [k]; omega⟩,by simp⟩
    | @insert a S na IH =>
      obtain ⟨f,good⟩ := IH
      let F := (G.neighborFinset a).image f
      have c : F.card≤G.maxDegree := by
        exact (card_image_le (s:=G.neighborFinset a) (f:=f)).trans
          (by rw [card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree a)
      have ex : ∃ d : Fin k,d∉F := by
        by_contra! h
        have eq : F=univ := eq_univ_of_forall h
        rw [eq,card_univ,Fintype.card_fin] at c
        dsimp [k] at c
        omega
      obtain ⟨d,nd⟩ := ex
      let g (v : V) := if v=a then d else f v
      refine ⟨g,?_⟩
      intro x hx y hy e
      rcases mem_insert.mp hx with rfl|hx
      · have ey : y≠x := e.ne.symm
        have forbidden : f y∈F := mem_image_of_mem f ((G.mem_neighborFinset _ _).mpr e)
        simp only [g,if_pos rfl,if_neg ey]
        exact fun q=>nd (q.symm ▸ forbidden)
      · rcases mem_insert.mp hy with rfl|hy
        · have ex : x≠y := e.ne
          have forbidden : f x∈F := mem_image_of_mem f ((G.mem_neighborFinset _ _).mpr e.symm)
          simp only [g,if_pos rfl,if_neg ex]
          exact fun q=>nd (q ▸ forbidden)
        · have xa : x≠a := fun eq=>na (eq ▸ hx)
          have ya : y≠a := fun eq=>na (eq ▸ hy)
          simpa only [g,if_neg xa,if_neg ya]
            using good x hx y hy e
  obtain ⟨f,h⟩ := extend univ
  exact ⟨Coloring.mk f (fun {a b} e=>h a (mem_univ _) b (mem_univ _) e)⟩

theorem two_thirds_implies_degree_two {c : ℕ} (h : G.chromaticNumber=(c:ℕ∞))
    (ineq : 3*G.maxDegree≤2*c) : G.maxDegree ≤ 2 := by
  have t := (chromaticNumber_le_iff_colorable).mpr (greedy_coloring G)
  rw [h] at t
  have q : c≤G.maxDegree+1 := by exact_mod_cast t
  omega

theorem row5156 {c : ℕ} (h : G.chromaticNumber=(c:ℕ∞))
    (ineq : 4*G.maxDegree≤3*c) : G.maxDegree ≤ 3 := by
  have t := (chromaticNumber_le_iff_colorable).mpr (greedy_coloring G)
  rw [h] at t
  have q : c≤G.maxDegree+1 := by exact_mod_cast t
  omega

omit [DecidableEq V] in
theorem row5121 (h : G.maxDegree<3) : G.CliqueFree 4 ∧ ClawFreeTree.ClawFree G :=
  ⟨row5120 G h,row5122 G h⟩

omit [DecidableEq V] in
theorem not_cubic_of_low_degree [Nonempty V] (h : G.maxDegree<3) :
    ¬∀ a : V,G.degree a=3 := by
  intro c
  obtain ⟨a⟩ := ‹Nonempty V›
  have p := G.degree_le_maxDegree a
  rw [c] at p
  omega

theorem two_thirds_properties {c : ℕ} (h : G.chromaticNumber=(c:ℕ∞))
    (ineq : 3*G.maxDegree≤2*c) :
    G.CliqueFree 4 ∧ ClawFreeTree.ClawFree G ∧ (∀ a,G.degree a≤3) := by
  have t := two_thirds_implies_degree_two G h ineq
  exact ⟨row5120 G (by omega),row5122 G (by omega),fun a=>(G.degree_le_maxDegree a).trans (by omega)⟩

theorem row5155 [Nonempty V] {c : ℕ} (h : G.chromaticNumber=(c:ℕ∞))
    (ineq : 3*G.maxDegree≤2*c) : ¬∀ a : V,G.degree a=3 := by
  have t := two_thirds_implies_degree_two G h ineq
  exact not_cubic_of_low_degree G (by omega)

#print axioms row5121
#print axioms not_cubic_of_low_degree
#print axioms two_thirds_properties
#print axioms row5155
#print axioms row5120
#print axioms row5122
#print axioms two_thirds_implies_degree_two
#print axioms row5156
end MaximumMatchingAugment.DegreeColoringThresholds
