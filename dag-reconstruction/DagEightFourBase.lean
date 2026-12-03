import DagEightDenseBase

open Finset DagPathSquare DagArcCount
open DagEightDense

namespace DagEightFour
set_option linter.unusedSimpArgs false

def ofMissing (a b c d : Fin 28) : Graph 8 := fun i j=>
  decide (i<j ∧ index i j≠a.val ∧ index i j≠b.val ∧ index i j≠c.val ∧ index i j≠d.val)

private theorem ordered_four (S : Finset (Fin 28)) (h : S.card=4) :
    ∃ a b c d : Fin 28,a<b ∧ b<c ∧ c<d ∧ S={a,b,c,d} := by
  let a := S.min' (card_pos.mp (show 0<S.card by omega))
  have aM : a∈S := min'_mem _ _
  let T := S.erase a
  have t : T.card=3 := by rw [show T=S.erase a from rfl,card_erase_of_mem aM,h]
  let b := T.min' (card_pos.mp (show 0<T.card by omega))
  have bM : b∈T := min'_mem _ _
  let U := T.erase b
  have u : U.card=2 := by rw [show U=T.erase b from rfl,card_erase_of_mem bM,t]
  let c := U.min' (card_pos.mp (show 0<U.card by omega))
  have cM : c∈U := min'_mem _ _
  let R := U.erase c
  have r : R.card=1 := by rw [show R=U.erase c from rfl,card_erase_of_mem cM,u]
  obtain ⟨d,hd⟩ := card_eq_one.mp r
  have dM : d∈R := by rw [hd]; exact mem_singleton_self _
  have ab : a<b := lt_of_le_of_ne (S.min'_le _ (mem_of_mem_erase bM)) (ne_of_mem_erase bM).symm
  have bc : b<c := lt_of_le_of_ne (T.min'_le _ (mem_of_mem_erase cM)) (ne_of_mem_erase cM).symm
  have cd : c<d := lt_of_le_of_ne (U.min'_le _ (mem_of_mem_erase dM)) (ne_of_mem_erase dM).symm
  have ua : insert c R=U := insert_erase cM
  have ta : insert b U=T := insert_erase bM
  have sa : insert a T=S := insert_erase aM
  refine ⟨a,b,c,d,ab,bc,cd,?_⟩
  rw [←sa,←ta,←ua,hd]

theorem represent {G : Graph 8} (fg : Forward G) (h : arcCount G univ=24) :
    ∃ a b c d : Fin 28, a<b ∧ b<c ∧ c<d ∧ G=ofMissing a b c d := by
  have cnt := arcCount_complement G fg
  have eq : (missing G).card=4 := by omega
  obtain ⟨a,b,c,d,ab,bc,cd,desc⟩ := ordered_four _ eq
  refine ⟨a,b,c,d,ab,bc,cd,?_⟩
  funext i j
  by_cases e : i<j
  · obtain ⟨p,hp⟩ := pair_ex i j e
    have ix := pair_index p
    rw [hp] at ix
    have k : G i j=false ↔
        index i j=a.val ∨ index i j=b.val ∨ index i j=c.val ∨ index i j=d.val := by
      have char : p∈missing G ↔ p∈({a,b,c,d}:Finset (Fin 28)) := by rw [desc]
      simpa only [missing,mem_filter,mem_univ,true_and,hp,mem_insert,mem_singleton,Fin.ext_iff,ix] using char
    cases v : G i j
    · rcases k.mp v with x|x|x|x <;> simp [ofMissing,e,x]
    · have hnot : ¬(index i j=a.val ∨ index i j=b.val ∨ index i j=c.val ∨ index i j=d.val) :=
        fun q=>Bool.false_ne_true ((k.mpr q).symm.trans v)
      obtain ⟨a',b'⟩ := not_or.mp hnot
      obtain ⟨b',c'⟩ := not_or.mp b'
      obtain ⟨c',d'⟩ := not_or.mp c'
      simp [ofMissing,e,a',b',c',d']
  · have no : G i j=false := Bool.eq_false_iff.mpr (fun x=>e (fg i j x))
    simp [ofMissing,e,no]

#print axioms represent
end DagEightFour
