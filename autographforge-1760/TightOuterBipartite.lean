import TightOuterOrder
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Equality witnesses are already bipartite and subcubic. -/
namespace OuterDiameter.Tight
open Finset SimpleGraph
set_option maxHeartbeats 7000000

private theorem raw_lo (t e : ℕ) (e1 : e≤1) (h : 3*e≤t) : e≤raw t := by
  unfold raw
  omega

private theorem parent_raw {k : ℕ} (p : Fin (count k)) :
    (parent p).val+off k=raw (translated p) := by
  have off1 := (offset k).1
  have h := raw_lo (translated p) (off k) off1 (by unfold translated; omega)
  change raw (translated p)-off k+off k=raw (translated p)
  exact Nat.sub_add_cancel h

theorem parent_parity {k : ℕ} (p : Fin (count k)) :
    ((parent p).val+off k)%2=outerHeight p%2 := by
  rw [parent_raw]
  unfold raw translated outerHeight
  omega

private def color {k : ℕ} : T k→Fin 2
  | .inl p => ⟨outerHeight p%2,Nat.mod_lt _ (by decide)⟩
  | .inr i => ⟨(i.val+off k+1)%2,Nat.mod_lt _ (by decide)⟩

theorem bipartite (k : ℕ) : (graph k).Colorable 2 := by
  refine ⟨⟨color,?_⟩⟩
  rintro (a|a) (b|b) adj
  · change _ ≠ _
    intro e
    have z := congrArg Fin.val e
    change outerHeight a%2=outerHeight b%2 at z
    have h : (pathGraph (count k)).Adj a b := adj
    have s := pathGraph_adj.mp h
    unfold outerHeight at z
    omega
  · have aOwner : parent a=b := adj
    subst b
    change _ ≠ _
    intro e
    have z := congrArg Fin.val e
    change outerHeight a%2=((parent a).val+off k+1)%2 at z
    have val := parent_parity a
    omega
  · have bOwner : parent b=a := adj
    subst a
    change _ ≠ _
    intro e
    have z := congrArg Fin.val e
    change ((parent b).val+off k+1)%2=outerHeight b%2 at z
    have val := parent_parity b
    omega
  · exact adj.elim

private def code {k : ℕ} : T k→ℕ
  | .inl a => a.val
  | .inr a => count k+a.val

private theorem code_injective (k : ℕ) : Function.Injective (@code k) := by
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (Fin.ext eq)
  · change x.val=count k+y.val at eq
    have h := x.isLt
    omega
  · change count k+x.val=y.val at eq
    have h := y.isLt
    omega
  · change count k+x.val=count k+y.val at eq
    exact congrArg Sum.inr (Fin.ext (by omega))

private theorem raw_preimages {t m : ℕ} (h : raw t=m) :
    t=4*(m/2)+m%2 ∨ t=4*(m/2)+m%2+2 := by
  unfold raw at h
  omega

theorem subcubic (k : ℕ) : ∀ v,(graph k).degree v≤3 := by
  rintro (p|i)
  · let C := (graph k).neighborFinset (.inl p)
    let w := code (.inr (parent p) : T k)
    have subset : C.image code⊆({p.val-1,p.val+1,w} : Finset ℕ) := by
      intro x hx
      obtain ⟨(q|q),hq,rfl⟩ := mem_image.mp hx
      · have a : (pathGraph (count k)).Adj p q := ((graph k).mem_neighborFinset _ _).mp hq
        rcases pathGraph_adj.mp a with left|right
        · have eq : q.val=p.val+1 := left.symm
          exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl eq)))
        · have eq : q.val=p.val-1 := by omega
          simp only [code,eq,mem_insert_self]
      · have eq : parent p=q := ((graph k).mem_neighborFinset _ _).mp hq
        subst q
        exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    rw [←card_neighborFinset_eq_degree]
    change C.card≤3
    rw [←card_image_of_injective C (code_injective k)]
    exact (card_le_card subset).trans (card_insert_le _ _ |>.trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))
  · let C := (graph k).neighborFinset (.inr i)
    let m := i.val+off k
    let a := 4*(m/2)+m%2
    have subset : C.image code⊆({a-3*off k,a+2-3*off k} : Finset ℕ) := by
      intro x hx
      obtain ⟨(p|t),ht,rfl⟩ := mem_image.mp hx
      · have e : parent p=i := ((graph k).mem_neighborFinset _ _).mp ht
        have r := parent_raw p
        rw [e] at r
        have h : raw (translated p)=m := r.symm
        rcases raw_preimages h with one|two
        · have pe : p.val=a-3*off k := by unfold translated a at *; omega
          exact mem_insert.mpr (Or.inl pe)
        · have pe : p.val=a+2-3*off k := by unfold translated a at *; omega
          exact mem_insert.mpr (Or.inr (mem_singleton.mpr pe))
      · have F : False := ((graph k).mem_neighborFinset _ _).mp ht
        exact F.elim
    rw [←card_neighborFinset_eq_degree]
    change C.card≤3
    rw [←card_image_of_injective C (code_injective k)]
    have le := card_le_card subset
    have h := card_insert_le (a-3*off k) ({a+2-3*off k} : Finset ℕ)
    rw [card_singleton] at h
    omega

#print axioms bipartite
#print axioms subcubic
end OuterDiameter.Tight
