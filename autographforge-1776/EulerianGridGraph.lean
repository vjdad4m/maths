import EulerianGridData
import Mathlib.Tactic.FinCases

namespace EulerianGrid
open SimpleGraph Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option linter.style.haveILetI false

private theorem bit_symm : ∀ a b : V,bit a b=bit b a := by
  intro a
  fin_cases a <;> decide +kernel
private theorem bit_irref : ∀ a : V,bit a a=false := by decide +kernel

def G : SimpleGraph V where
  Adj a b := bit a b=true
  symm := ⟨fun a b h=>(bit_symm a b).symm.trans h⟩
  loopless := ⟨fun a h=>Bool.false_ne_true ((bit_irref a).symm.trans h)⟩
instance : DecidableRel G.Adj := fun a b=>inferInstanceAs (Decidable (bit a b=true))

theorem even_degree : ∀ x : V,Even (G.degree x) := by
  intro x
  fin_cases x <;> decide +kernel

private theorem colors : ∀ x y : V,G.Adj x y → color x≠color y := by
  intro x
  fin_cases x <;> decide +kernel

theorem clique_cap : G.cliqueNum≤2 := by
  obtain ⟨S,hS⟩ := G.exists_isNClique_cliqueNum
  rw [←hS.card_eq]
  by_contra! high
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp high
  have a' := colors a b (hS.isClique ha hb ab)
  have b' := colors a c (hS.isClique ha hc ac)
  have c' := colors b c (hS.isClique hb hc bc)
  cases q : color a <;> cases r : color b <;> cases s : color c <;> simp_all

theorem connected : G.Connected := by
  have step : ∀ v : V,v≠0 → ∃ u : V,u<v ∧ G.Adj u v := by decide +kernel
  have h (k : ℕ) : ∀ v : V,v.val=k → G.Reachable (0:V) v := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v e
      by_cases hh : v=0
      · subst v
        exact .rfl
      · obtain ⟨u,hu,edge⟩ := step v hh
        exact (ih u.val (e ▸ hu) u rfl).trans edge.reachable
  exact ⟨fun u v=>(h u.val u rfl).symm.trans (h v.val v rfl)⟩

def grid (r c : Fin 6) : V := ⟨6*r.val+c.val,by have a := r.isLt; have b := c.isLt; omega⟩

theorem grid_injective : Function.Injective (fun rc : Fin 6×Fin 6=>grid rc.1 rc.2) := by
  rintro ⟨r,c⟩ ⟨s,d⟩ e
  have eq : 6*r.val+c.val=6*s.val+d.val := congrArg Fin.val e
  have cr := c.isLt
  have dr := d.isLt
  have rr : r.val=s.val := by omega
  have cc : c.val=d.val := by omega
  exact Prod.ext (Fin.ext rr) (Fin.ext cc)

local instance : DecidableRel (pathGraph 6).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

theorem row_edge : ∀ r a b : Fin 6,(pathGraph 6).Adj a b → G.Adj (grid r a) (grid r b) := by
  decide +kernel
theorem col_edge : ∀ c a b : Fin 6,(pathGraph 6).Adj a b → G.Adj (grid a c) (grid b c) := by
  decide +kernel

#print axioms even_degree
#print axioms clique_cap
end EulerianGrid
