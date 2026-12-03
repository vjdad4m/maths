import DagArcCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace DagMixedFour
open Finset DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagBalanced DagMixedBalance DagArcCount
open private energy_deck from DagBalanced
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

theorem balance_from_order_four {G H : Graph (n+1)} (hn : 3≤n)
    (deck : SameDeck G H) (bg : Balanced G) : Balanced H := by
  have e := energy_deck deck
  rw [general_energy_formula, general_energy_formula] at e
  have a := arc_reconstruct (by omega) deck
  have b := arc_reconstruct (by omega) (transpose_deck deck)
  have d := arc_reconstruct (by omega) (recip_deck deck)
  change (∑ v : Fin (n+1),(indeg G univ v : ℤ))=∑ v,(indeg H univ v : ℤ) at a
  change (∑ v : Fin (n+1),(outdeg G v : ℤ))=∑ v,(outdeg H v : ℤ) at b
  change (∑ v : Fin (n+1),(indeg (recip G) univ v : ℤ))=
    ∑ v,(indeg (recip H) univ v : ℤ) at d
  have z : energy G univ=0 := by
    change (∑ v : Fin (n+1),((outdeg G v : ℤ)-(indeg G univ v : ℤ))^2)=0
    apply sum_eq_zero
    intro v _
    rw [bg v,sub_self]
    norm_num
  rw [a,b,d,z] at e
  have q : ((n:ℤ)-2)*energy H univ=0 := by linarith
  have zz := (mul_eq_zero.mp q).resolve_left (by omega)
  have each := (sum_eq_zero_iff_of_nonneg (fun v (_ : v∈(univ : Finset (Fin (n+1))))=>
    sq_nonneg ((outdeg H v : ℤ)-(indeg H univ v : ℤ)))).mp zz
  intro v
  have s := sq_eq_zero_iff.mp (each v (mem_univ v))
  omega

def index {n : ℕ} (a b : Fin n) : ℕ :=
  (n-1)*a.val+(if a<b then b.val-1 else b.val)

abbrev Mask3 := Fin (2^6)
abbrev Mask4 := Fin (2^12)

def graph3 (m : Mask3) : Graph 3 := fun a b=>
  if a=b then false else (BitVec.ofFin m).getLsbD (index a b)
def graph4 (m : Mask4) : Graph 4 := fun a b=>
  if a=b then false else (BitVec.ofFin m).getLsbD (index a b)

theorem loopless3 (m : Mask3) : Loopless (graph3 m) := by intro v; simp [graph3]
theorem loopless4 (m : Mask4) : Loopless (graph4 m) := by intro v; simp [graph4]

def pack3 (G : Graph 3) : Mask3 :=
  (BitVec.ofBoolListLE [G 0 1,G 0 2,G 1 0,G 1 2,G 2 0,G 2 1] : BitVec 6).toFin
def pack4 (G : Graph 4) : Mask4 :=
  (BitVec.ofBoolListLE [G 0 1,G 0 2,G 0 3,G 1 0,G 1 2,G 1 3,
    G 2 0,G 2 1,G 2 3,G 3 0,G 3 1,G 3 2] : BitVec 12).toFin

theorem unpack3 (G : Graph 3) (gl : Loopless G) : graph3 (pack3 G)=G := by
  funext a b
  by_cases e : a=b
  · subst b; simp [graph3,gl a]
  · unfold graph3
    rw [if_neg e]
    simp only [pack3,BitVec.ofFin_toFin,BitVec.getLsbD_ofBoolListLE]
    fin_cases a <;> fin_cases b
    all_goals first | (exfalso; exact e rfl) | rfl

theorem unpack4 (G : Graph 4) (gl : Loopless G) : graph4 (pack4 G)=G := by
  funext a b
  by_cases e : a=b
  · subst b; simp [graph4,gl a]
  · unfold graph4
    rw [if_neg e]
    simp only [pack4,BitVec.ofFin_toFin,BitVec.getLsbD_ofBoolListLE]
    fin_cases a <;> fin_cases b
    all_goals first | (exfalso; exact e rfl) | rfl

def degWord (G : Graph 3) (v : Fin 3) : ℕ :=
  (∑ w,wt (G w v))+3*(∑ w,wt (G v w))

private theorem degWord_iso {G H : Graph 3} (ρ : Equiv.Perm (Fin 3))
    (e : ∀ i j,G i j=H (ρ i) (ρ j)) (v : Fin 3) : degWord G v=degWord H (ρ v) := by
  unfold degWord
  simp only [e]
  rw [Equiv.sum_comp ρ (fun w=>wt (H w (ρ v))),Equiv.sum_comp ρ (fun w=>wt (H (ρ v) w))]

def word (G : Graph 3) : ℕ :=
  (∑ v,(64:ℕ)^degWord G v)+
    ∑ v,∑ w,if G v w then (64:ℕ)^(9+9*degWord G v+degWord G w) else 0

private theorem word_iso {G H : Graph 3} (h : Iso G H) : word G=word H := by
  obtain ⟨ρ,e⟩ := h
  have d := degWord_iso ρ e
  unfold word
  simp only [e,d]
  congr 1
  · exact Equiv.sum_comp ρ (fun v=>(64:ℕ)^degWord H v)
  · calc
      _ = ∑ v,∑ w,if H (ρ v) w then (64:ℕ)^(9+9*degWord H (ρ v)+degWord H w) else 0 := by
        apply sum_congr rfl
        intro v _
        exact Equiv.sum_comp ρ (fun w=>if H (ρ v) w then (64:ℕ)^(9+9*degWord H (ρ v)+degWord H w) else 0)
      _ = _ := Equiv.sum_comp ρ
        (fun v=>∑ w,if H v w then (64:ℕ)^(9+9*degWord H v+degWord H w) else 0)

def key (G : Graph 4) : ℕ := (∑ p,word (card G p)%65521)%65521

theorem key_eq {G H : Graph 4} (d : SameDeck G H) : key G=key H := by
  obtain ⟨π,mate⟩ := d
  unfold key
  apply congrArg (fun x : ℕ=>x%65521)
  calc
    _ = ∑ p,word (card H (π p))%65521 :=
      sum_congr rfl (fun p _=>congrArg (fun n : ℕ=>n%65521) (word_iso (mate p)))
    _ = _ := Equiv.sum_comp π (fun p=>word (card H p)%65521)

#print axioms balance_from_order_four
#print axioms key_eq
end DagMixedFour
