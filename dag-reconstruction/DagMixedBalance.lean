import DagBalanced

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagDegreeSignatures
open DagBalanced
open private checked_out_loss energy_deck total_out_equal from DagBalanced
open private offdiag from DagJointDegree

namespace DagMixedBalance
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def recip (G : Graph n) : Graph n := fun a b=>G a b && G b a

theorem recip_symm (G : Graph n) (a b : Fin n) : recip G a b=recip G b a := by
  simp [recip,Bool.and_comm]

theorem recip_deck {G H : Graph (n+1)} (deck : SameDeck G H) :
    SameDeck (recip G) (recip H) := by
  obtain ⟨π,hπ⟩ := deck
  refine ⟨π,fun p=>?_⟩
  obtain ⟨ρ,e⟩ := hπ p
  refine ⟨ρ,fun i j=>?_⟩
  unfold DagPathSquare.card recip
  have h (v w : Fin n) : G (p.succAbove v) (p.succAbove w)=
      H ((π p).succAbove (ρ v)) ((π p).succAbove (ρ w)) := e v w
  rw [h i j,h j i]

private def flag (x : Bool) : ℤ := if x then 1 else 0

private theorem sum_flag (G : Graph n) (v : Fin n) :
    (∑ p∈univ.erase v,flag (G p v))=(indeg G univ v : ℤ) := by
  have e : (univ.erase v).filter (fun p=>G p v=true)=
      univ.filter (fun p=>p≠v ∧ G p v=true) := by
    ext p
    simp [and_comm]
  unfold flag indeg
  rw [←sum_filter,e,sum_const,nsmul_eq_mul,mul_one]

private def fullDelta (G : Graph n) (v : Fin n) : ℤ :=
  (outdeg G v : ℤ)-(indeg G univ v : ℤ)

private def erasedDelta (G : Graph n) (p v : Fin n) : ℤ :=
  (indeg (transpose G) (univ.erase p) v : ℤ)-(indeg G (univ.erase p) v : ℤ)

private theorem erased_delta (G : Graph n) {v p : Fin n} (ne : v≠p) :
    erasedDelta G p v=fullDelta G v+flag (G p v)-flag (G v p) := by
  have e := checked_out_loss G ne
  have f := checked_out_loss (transpose G) ne
  change indeg G (univ.erase p) v+(if G p v then 1 else 0)=indeg G univ v at f
  have i : ((indeg G (univ.erase p) v : ℤ)+flag (G p v))=(indeg G univ v : ℤ) := by
    cases h : G p v <;> simp [flag,h] at f ⊢ <;> exact_mod_cast f
  have o : ((indeg (transpose G) (univ.erase p) v : ℤ)+flag (G v p))=(outdeg G v : ℤ) := by
    cases h : G v p <;> simp [flag,h] at e ⊢ <;> exact_mod_cast e
  unfold fullDelta erasedDelta
  omega

private theorem point_formula (d : ℤ) (a b : Bool) :
    (d+flag a-flag b)^2 =
      d^2 + (2*d)*(flag a-flag b) + (flag a+flag b-2*flag (a && b)) := by
  cases a <;> cases b <;> simp [flag] <;> ring

private theorem local_formula {G : Graph (n+1)} (v : Fin (n+1)) :
    (∑ p∈univ.erase v,(erasedDelta G p v)^2) =
      ((n:ℤ)-2)*(fullDelta G v)^2 +
        ((indeg G univ v : ℤ)+(outdeg G v : ℤ)-2*(indeg (recip G) univ v : ℤ)) := by
  have aa (p : Fin (n+1)) (hp : p∈univ.erase v) :
      (erasedDelta G p v)^2 =
       (fullDelta G v)^2 + (2*fullDelta G v)*(flag (G p v)-flag (G v p)) +
         (flag (G p v)+flag (G v p)-2*flag (recip G p v)) := by
    rw [erased_delta G (mem_erase.mp hp).1.symm]
    exact point_formula _ _ _
  calc
    _ = ∑ p∈univ.erase v,
       ((fullDelta G v)^2 + (2*fullDelta G v)*(flag (G p v)-flag (G v p)) +
        (flag (G p v)+flag (G v p)-2*flag (recip G p v))) := sum_congr rfl aa
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,card_erase_of_mem (mem_univ v),
        card_univ,Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul,←mul_sum,
        sum_sub_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum]
      rw [sum_flag G v,show (∑ p∈univ.erase v,flag (G v p))=
        ∑ p∈univ.erase v,flag (transpose G p v) from rfl,
        sum_flag (transpose G) v,sum_flag (recip G) v]
      change (n:ℤ)*(fullDelta G v)^2 +
        2*fullDelta G v*((indeg G univ v : ℤ)-(outdeg G v : ℤ)) +
        ((indeg G univ v : ℤ)+(outdeg G v : ℤ)-2*(indeg (recip G) univ v : ℤ))=_
      unfold fullDelta
      ring

theorem general_energy_formula (G : Graph (n+1)) :
    (∑ p : Fin (n+1),energy G (univ.erase p)) =
      ((n:ℤ)-2)*energy G univ +
      ((∑ v : Fin (n+1),(indeg G univ v : ℤ))+(∑ v : Fin (n+1),(outdeg G v : ℤ))-
        2*(∑ v : Fin (n+1),(indeg (recip G) univ v : ℤ))) := by
  change (∑ p : Fin (n+1),∑ v∈univ.erase p,(erasedDelta G p v)^2)=_
  rw [offdiag]
  simp_rw [local_formula]
  rw [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_add_distrib,←mul_sum]
  rfl

theorem general_balance_deck {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (bal : Balanced G) : Balanced H := by
  have q := energy_deck deck
  rw [general_energy_formula G,general_energy_formula H] at q
  have o := total_out_equal hn deck
  have i := total_out_equal hn (transpose_deck deck)
  have r := total_out_equal hn (transpose_deck (recip_deck deck))
  change (∑ v : Fin (n+1),(indeg G univ v : ℤ))=∑ v : Fin (n+1),(indeg H univ v : ℤ) at i
  change (∑ v : Fin (n+1),(indeg (recip G) univ v : ℤ))=
     ∑ v : Fin (n+1),(indeg (recip H) univ v : ℤ) at r
  have z : energy G univ=0 := by
    change (∑ v : Fin (n+1),((outdeg G v : ℤ)-(indeg G univ v : ℤ))^2)=0
    apply sum_eq_zero
    intro v _
    rw [bal v,sub_self]
    norm_num
  rw [o,i,r,z] at q
  have eq : ((n:ℤ)-2)*energy H univ=0 := by linarith
  have ez := (mul_eq_zero.mp eq).resolve_left (by omega)
  have each := (sum_eq_zero_iff_of_nonneg (fun v (_ : v∈(univ : Finset (Fin (n+1))))=>
    sq_nonneg ((outdeg H v : ℤ)-(indeg H univ v : ℤ)))).mp ez
  intro v
  have e := sq_eq_zero_iff.mp (each v (mem_univ v))
  omega

#print axioms general_energy_formula
#print axioms general_balance_deck
end DagMixedBalance
