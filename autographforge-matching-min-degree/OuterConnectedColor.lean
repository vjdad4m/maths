import OuterTreeSize
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Sum

namespace OuterConnectedColor
set_option linter.unusedSectionVars false
open SimpleGraph MatchingTotal Finset
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open private chooseMin from OuterTreeSize

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [Fintype V] in
theorem colors_from_domination {D : Finset V} (dom : Dominates G D) (tri : G.CliqueFree 3) :
    G.Colorable (2*D.card) := by
  classical
  have assign (v : V) (out : v∉D) : ∃ a : D,G.Adj v a.val := by
    obtain ⟨a,ma,e⟩ := (dom v).resolve_left out
    exact ⟨⟨a,ma⟩,e⟩
  let c (v : V) : D ⊕ D := if h : v∈D then .inl ⟨v,h⟩ else .inr (assign v h).choose
  have proper (v w : V) (e : G.Adj v w) : c v≠c w := by
    intro he
    by_cases vD : v∈D <;> by_cases wD : w∈D
    · simp [c,vD,wD,e.ne] at he
    · simp [c,vD,wD] at he
    · simp [c,vD,wD] at he
    · have eq : (assign v vD).choose=(assign w wD).choose := by
        simpa [c,vD,wD] using he
      let a := (assign v vD).choose
      have va : G.Adj v a.val := (assign v vD).choose_spec
      have wa : G.Adj w a.val := by dsimp [a]; rw [eq]; exact (assign w wD).choose_spec
      let K : Finset V := {v,w,a.val}
      have cl : G.IsClique (K:Set V) := by
        intro x hx y hy ne
        change x∈K at hx
        change y∈K at hy
        have u : x=v ∨ x=w ∨ x=a.val := by simpa [K] using hx
        have t : y=v ∨ y=w ∨ y=a.val := by simpa [K] using hy
        rcases u with rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl <;>
          first | exact (ne rfl).elim | exact e | exact e.symm | exact va | exact va.symm | exact wa | exact wa.symm
      have ks : K.card=3 := by simp [K,e.ne,va.ne,wa.ne]
      exact tri K ⟨cl,ks⟩
  let f := Fintype.equivFin (D ⊕ D)
  have size : Fintype.card (D ⊕ D)=2*D.card := by
    rw [Fintype.card_sum,Fintype.card_coe,two_mul]
  rw [←size]
  exact ⟨Coloring.mk (f ∘ c) (fun h ne=>proper _ _ h (f.injective ne))⟩

omit [Fintype V] [DecidableEq V] in
private theorem pos {D : Finset V} (ok : OuterConnected G D) : 0<D.card := by
  have ⟨a⟩ := ok.2.nonempty
  have ⟨b,bd,_⟩ := (ok.1 a.val).resolve_left a.prop
  exact card_pos.mpr ⟨b,bd⟩

theorem row5392 (valid : ∃ D,OuterConnected G D)
    (h : (↑(3*outerNumber G) : ℕ∞)≤G.chromaticNumber) : ¬G.CliqueFree 3 := by
  intro tri
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  have c := chromaticNumber_le_iff_colorable.mpr (colors_from_domination G ok.1 tri)
  have l : 3*outerNumber G≤2*D.card := by exact_mod_cast h.trans c
  have p := pos G ok
  omega

private theorem clique_small {k : ℕ} (free : G.CliqueFree k) : G.cliqueNum<k := by
  classical
  obtain ⟨S,cl⟩ := G.exists_isNClique_cliqueNum
  by_contra! h
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show k≤S.card from cl.card_eq.symm ▸ h)
  exact free T ⟨cl.isClique.subset ts,tc⟩

theorem row5349 (valid : ∃ D,OuterConnected G D)
    (h : 3*outerNumber G<G.cliqueNum) : ¬G.CliqueFree 4 := by
  intro f
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  have c := clique_small G f
  have p := pos G ok
  omega

theorem row5394 (valid : ∃ D,OuterConnected G D)
    (h : 3*outerNumber G≤G.cliqueNum) : ¬G.CliqueFree 3 := by
  intro f
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  have c := clique_small G f
  have p := pos G ok
  omega

theorem row5391 (valid : ∃ D,OuterConnected G D)
    (h : (↑(3*outerNumber G) : ℕ∞)≤G.chromaticNumber) : ¬G.IsBipartite := by
  intro bp
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  have c := chromaticNumber_le_two_iff_isBipartite.mpr bp
  have l : 3*outerNumber G≤2 := by exact_mod_cast h.trans c
  have p := pos G ok
  omega

theorem row5354 (valid : ∃ D,OuterConnected G D)
    (h : (↑(outerNumber G+3) : ℕ∞)<2*G.chromaticNumber) : ¬G.IsBipartite := by
  intro bp
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  have b := chromaticNumber_le_two_iff_isBipartite.mpr bp
  have c : 2*G.chromaticNumber≤(4:ℕ∞) :=
    by rw [two_mul]; exact (add_le_add b b).trans (by decide)
  have l : outerNumber G+3<4 := by exact_mod_cast h.trans_le c
  have p := pos G ok
  omega

theorem row5393 (valid : ∃ D,OuterConnected G D)
    (h : 3*outerNumber G≤G.cliqueNum) : ¬G.IsBipartite := by
  intro bp
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  have b := chromaticNumber_le_two_iff_isBipartite.mpr bp
  have l : G.cliqueNum≤2 := by exact_mod_cast G.cliqueNum_le_chromaticNumber.trans b
  have p := pos G ok
  omega

#print axioms row5354
#print axioms row5393
#print axioms row5349
#print axioms row5391
#print axioms row5392
#print axioms row5394
end OuterConnectedColor
