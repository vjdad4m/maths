import DagMixedBalance

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagBalanced DagMixedBalance
open private checked_out_loss from DagBalanced
open private offdiag from DagJointDegree
open private flag sum_flag from DagMixedBalance

namespace DagArcCount
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def arcCount {V : Type} [DecidableEq V] (G : V→V→Bool) (S : Finset V) : ℤ :=
  ∑ v∈S,(indeg G S v : ℤ)

theorem arc_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : V→V→Bool} {H : W→W→Bool} {S : Finset V} {T : Finset W} (E : FIso G S H T) :
    arcCount G S=arcCount H T := by
  unfold arcCount
  rw [←sum_attach S,←sum_attach T,attach_eq_univ,attach_eq_univ]
  calc
    _ = ∑ v : S,(indeg H T (E.val v) : ℤ) := by
      apply sum_congr rfl
      intro v _
      rw [indeg_iso E v]
    _ = _ := Equiv.sum_comp E.val (fun v : T=>(indeg H T v : ℤ))

private theorem erase_in_add (G : Graph n) {p v : Fin n} (ne : v≠p) :
    (indeg G (univ.erase p) v : ℤ)+flag (G p v)=(indeg G univ v : ℤ) := by
  have z := checked_out_loss (transpose G) ne
  change indeg G (univ.erase p) v+(if G p v then 1 else 0)=indeg G univ v at z
  cases b : G p v <;> simp [b,flag] at z ⊢ <;> exact_mod_cast z

theorem delete_arc_count (G : Graph (n+1)) (p : Fin (n+1)) :
    arcCount G (univ.erase p)+(indeg G univ p : ℤ)+(outdeg G p : ℤ)=arcCount G univ := by
  have p₁ : (∑ v∈univ.erase p,((indeg G (univ.erase p) v : ℤ)+flag (G p v))) =
      ∑ v∈univ.erase p,(indeg G univ v : ℤ) :=
    sum_congr rfl (fun _ h=>erase_in_add G (mem_erase.mp h).1)
  have p₂ := sum_erase_add univ (fun v : Fin (n+1)=>(indeg G univ v : ℤ)) (mem_univ p)
  rw [sum_add_distrib] at p₁
  change arcCount G (univ.erase p)+(∑ v∈univ.erase p,flag (transpose G v p))=_ at p₁
  rw [sum_flag (transpose G) p] at p₁
  change arcCount G (univ.erase p)+(outdeg G p : ℤ)=_ at p₁
  change (∑ v∈univ.erase p,(indeg G univ v : ℤ))+(indeg G univ p : ℤ)=arcCount G univ at p₂
  linarith

theorem arc_formula (G : Graph (n+1)) :
    (∑ p : Fin (n+1),arcCount G (univ.erase p))=((n:ℤ)-1)*arcCount G univ := by
  change (∑ p : Fin (n+1),∑ v∈univ.erase p,(indeg G (univ.erase p) v : ℤ))=_
  rw [offdiag]
  have each (v : Fin (n+1)) : (∑ p∈univ.erase v,(indeg G (univ.erase p) v : ℤ))=
      ((n:ℤ)-1)*(indeg G univ v : ℤ) := by
    have e : (∑ p∈univ.erase v,((indeg G (univ.erase p) v : ℤ)+flag (G p v)))=
        ∑ _p∈univ.erase v,(indeg G univ v : ℤ) :=
      sum_congr rfl (fun _ h=>erase_in_add G (mem_erase.mp h).1.symm)
    rw [sum_add_distrib,sum_flag,sum_const,card_erase_of_mem (mem_univ v),
      card_univ,Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul] at e
    linarith
  simp_rw [each]
  rw [←mul_sum]
  rfl

theorem arc_reconstruct {G H : Graph (n+1)} (hn : 2≤n)
    (deck : SameDeck G H) : arcCount G univ=arcCount H univ := by
  obtain ⟨π,mate⟩ := deck
  have e : (∑ p : Fin (n+1),arcCount G (univ.erase p)) =
      ∑ p : Fin (n+1),arcCount H (univ.erase p) := by
    calc
      _ = ∑ p : Fin (n+1),arcCount H (univ.erase (π p)) := by
        apply sum_congr rfl
        intro p _
        obtain ⟨σ,s⟩ := mate p
        exact arc_iso (cardIso σ s)
      _ = _ := Equiv.sum_comp π (fun p=>arcCount H (univ.erase p))
  rw [arc_formula,arc_formula] at e
  have d : ((n:ℤ)-1)*(arcCount G univ-arcCount H univ)=0 := by linarith
  have z := (mul_eq_zero.mp d).resolve_left (by omega)
  linarith

theorem incident_count_matched {G H : Graph (n+1)} (hn : 2≤n)
    (deck : SameDeck G H) {p q : Fin (n+1)} (mate : Iso (DagPathSquare.card G p) (DagPathSquare.card H q)) :
    indeg G univ p+outdeg G p=indeg H univ q+outdeg H q := by
  obtain ⟨σ,e⟩ := mate
  have s := arc_iso (cardIso σ e)
  have f := arc_reconstruct hn deck
  have a := delete_arc_count G p
  have b := delete_arc_count H q
  omega

#print axioms arc_reconstruct
#print axioms incident_count_matched
end DagArcCount
