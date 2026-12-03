import PathBurningExact
import PathRestrainedExact
import PathSubtotalAndCover
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

open SimpleGraph Finset ClawFreeTree PathBurningExact
open ClawFreeDegreeCoverBound ChordalRestrained PathSubtotalAndCover PathRestrainedExact
open scoped BigOperators

namespace PathCliqueBurningRows
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable def cliqueCover {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | Gᶜ.Colorable k}

theorem exact_clique_cover {V : Type*} {G : SimpleGraph V} {n : ℕ} (F : pathGraph n ≃g G) :
    cliqueCover G=(n+1)/2 := by
  let c (v : V) : Fin ((n+1)/2) := ⟨(F.symm v).val/2,by have z := (F.symm v).isLt; omega⟩
  have u : Gᶜ.Colorable ((n+1)/2) := by
    refine ⟨Coloring.mk c (fun {a b} adj eq=>?_ )⟩
    have e : (F.symm a).val/2=(F.symm b).val/2 := congrArg Fin.val eq
    obtain ⟨ne,no⟩ := (G.compl_adj a b).mp adj
    have nne : (F.symm a).val≠(F.symm b).val := fun pq=>ne (F.symm.injective (Fin.ext pq))
    have adj' : (pathGraph n).Adj (F.symm a) (F.symm b) := pathGraph_adj.mpr (by omega)
    exact no (F.symm.map_rel_iff.mp adj')
  have minc : Gᶜ.Colorable (cliqueCover G) := Nat.sInf_mem (s:={k | Gᶜ.Colorable k}) ⟨_,u⟩
  obtain ⟨C⟩ := minc
  let p (i : Fin ((n+1)/2)) : Fin n := ⟨2*i.val,by have q := i.isLt; omega⟩
  have inj : Function.Injective (fun i=>C (F (p i))) := by
    intro i j eq
    by_contra ne
    have ni : i.val≠j.val := fun e=>ne (Fin.ext e)
    have notadj : ¬(pathGraph n).Adj (p i) (p j) := by
      rw [pathGraph_adj]
      change ¬(2*i.val+1=2*j.val ∨ 2*j.val+1=2*i.val)
      omega
    have dif : F (p i)≠F (p j) := by
      intro h
      have h' := congrArg Fin.val (F.injective h)
      change 2*i.val=2*j.val at h'
      omega
    exact C.valid ((G.compl_adj _ _).mpr ⟨dif,fun h=>notadj (F.map_rel_iff.mp h)⟩) eq
  apply le_antisymm (Nat.sInf_le (s:={k | Gᶜ.Colorable k}) u)
  change (n+1)/2≤cliqueCover G
  simpa using Fintype.card_le_of_injective _ inj

theorem row1993 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) : burning G≤subtotal G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [subtotal_exact G (by omega) tree.connected F]
  let k := max 2 ((n+1+1)/2)
  have k2 : 2≤k := le_max_left _ _
  have q : (n+1+1)/2≤k := le_max_right _ _
  have nn : n+1≤2*k := by omega
  have ns : n+1≤k^2 := nn.trans (by nlinarith [Nat.mul_le_mul_left k k2])
  exact Nat.sInf_le (s:={k | Burns G k}) ((burns_iff_square (by omega) tree.connected F).mpr ns)

theorem row2063 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2≤Fintype.card V) (tree : G.IsTree)
    (cl : ClawFreeTree.ClawFree G) : burning G≤restrainedNum G := by
  classical
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [←restrained_iso F,restrained_path]
  let k := n+1-2*(n/3)
  have nn : n+1+2≤3*k := by dsimp [k]; omega
  have k2 : 2≤k := by dsimp [k]; omega
  have z : n+1≤k^2 := by
    obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le k2
    rw [eq] at nn ⊢
    nlinarith
  exact Nat.sInf_le (s:={k | Burns G k}) ((burns_iff_square (by omega) tree.connected F).mpr z)

private theorem range_arith (n : ℕ) (hn : 2≤n) :
    (((n+1)/2 : ℕ) : ℤ)≤3*(((n-1).sqrt+1 : ℕ) : ℤ)-4 ↔
      n≤22 ∨ (26≤n ∧ n≤28) := by
  let k := (n-1).sqrt+1
  change (((n+1)/2 : ℕ) : ℤ)≤3*(k:ℤ)-4 ↔ _
  have lo : (k-1)^2<n := by
    have h := Nat.sqrt_le' (n-1)
    dsimp [k]
    omega
  have hi : n≤k^2 := by
    have h := Nat.lt_succ_sqrt' (n-1)
    change n-1<k^2 at h
    omega
  have k2 : 2≤k := by
    by_contra h
    have e : k=0 ∨ k=1 := by omega
    rcases e with e|e <;> rw [e] at hi <;> omega
  by_cases h : 7≤k
  · obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le h
    have z : 6*k-8≤(k-1)^2 := by
      have v : (k-1 : ℕ)=6+t := by omega
      rw [v,e]
      have nat : 6*(7+t)≥8 := by omega
      have q : 6*(7+t)-8+8=6*(7+t) := Nat.sub_add_cancel nat
      nlinarith
    have m : 36≤(k-1)^2 := by
      have v : (k-1 : ℕ)=6+t := by omega
      rw [v]
      nlinarith
    omega
  · have z : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases z with e|e|e|e|e <;> rw [e] at lo hi ⊢ <;> norm_num at lo hi ⊢ <;> omega

/-- The conjecture in physical line 2166 holds exactly in these path orders. -/
theorem row2166_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2≤Fintype.card V) (tree : G.IsTree)
    (cl : ClawFreeTree.ClawFree G) :
    (cliqueCover G : ℤ)≤3*(burning G:ℤ)-4 ↔
      Fintype.card V≤22 ∨ (26≤Fintype.card V ∧ Fintype.card V≤28) := by
  classical
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [exact_clique_cover F,burning_exact (by omega) tree.connected F,←len]
  exact range_arith (n+1) (by omega)

abbrev P23 := pathGraph 23

instance : DecidableRel P23.Adj := fun a b=>
  decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

theorem p23_tree : P23.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨pathGraph_connected 22,?_⟩
  have d : ∑ v,P23.degree v=44 := by decide
  have h := P23.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←P23.edgeFinset_card,Fintype.card_fin]
  omega

theorem p23_clawfree : ClawFreeTree.ClawFree P23 := by
  intro v a b c va vb vc ab ac bc
  rw [pathGraph_adj] at va vb vc
  have x : a.val≠b.val := fun e=>ab (Fin.ext e)
  have y : a.val≠c.val := fun e=>ac (Fin.ext e)
  have z : b.val≠c.val := fun e=>bc (Fin.ext e)
  omega

theorem row2166_false :
    P23.IsTree ∧ ClawFreeTree.ClawFree P23 ∧ (cliqueCover P23:ℤ)>3*(burning P23:ℤ)-4 := by
  refine ⟨p23_tree,p23_clawfree,?_⟩
  apply lt_of_not_ge
  intro h
  have e := (row2166_exact P23 (by decide) p23_tree p23_clawfree).mp h
  simp at e

#print axioms row1993
#print axioms row2063
#print axioms row2166_exact
#print axioms row2166_false
end PathCliqueBurningRows
