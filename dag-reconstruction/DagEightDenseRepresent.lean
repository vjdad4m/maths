import DagArcCount
import DagRecognize
import DagEightLabels
import Mathlib.Tactic.FinCases

open Finset DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagArcCount

namespace DagEightDense
set_option maxHeartbeats 10000000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

def ofMissing (a b c : Fin 29) : Graph 8 := fun i j=>
  decide (i<j ∧ index i j≠a.val ∧ index i j≠b.val ∧ index i j≠c.val)

theorem forward_missing (a b c) : Forward (ofMissing a b c) :=
  fun _ _ e=>(of_decide_eq_true e).1

def missing (G : Graph 8) : Finset (Fin 28) :=
  univ.filter fun p=>G (pair p).1 (pair p).2=false

private def present (G : Graph 8) : Finset (Fin 28) :=
  univ.filter fun p=>G (pair p).1 (pair p).2=true

private theorem indeg_fiber (G : Graph 8) (fg : Forward G) (v : Fin 8) :
    ((present G).filter (fun p=>(pair p).2=v)).card=indeg G univ v := by
  unfold indeg
  apply card_bij (fun p _=>(pair p).1)
  · intro p hp
    obtain ⟨ep,vp⟩ := mem_filter.mp hp
    have e := (mem_filter.mp ep).2
    have inn : (pair p).1≠v := fun h=>(pair_lt p).ne (h.trans vp.symm)
    exact mem_filter.mpr ⟨mem_univ _,inn,vp ▸ e⟩
  · intro a ha b hb eq
    have q := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact pair_inj (Prod.ext eq q)
  · intro a ha
    obtain ⟨_,_,e⟩ := mem_filter.mp ha
    obtain ⟨p,hp⟩ := pair_ex a v (fg a v e)
    refine ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,?_⟩
    · simpa only [hp] using e
    · exact congrArg Prod.snd hp
    · exact congrArg Prod.fst hp

theorem arcCount_complement (G : Graph 8) (fg : Forward G) :
    arcCount G univ+(missing G).card=28 := by
  have E := sum_card_fiberwise_eq_card_filter (present G) (univ : Finset (Fin 8))
    (fun p=>(pair p).2)
  simp only [mem_univ,filter_true,indeg_fiber G fg] at E
  have AE : arcCount G univ=(present G).card := by
    unfold arcCount
    exact_mod_cast E
  have S : missing G=(univ:Finset (Fin 28))\present G := by
    ext x
    cases hx : G (pair x).1 (pair x).2 <;> simp [missing,present,hx]
  have C := card_sdiff_add_card_eq_card (subset_univ (present G))
  rw [←S,card_univ,Fintype.card_fin] at C
  rw [AE]
  omega

private def edgeLabel (p : Fin 28) : Fin 29 := p.castSucc
private def none : Fin 29 := Fin.last 28

private theorem missing_triple (S : Finset (Fin 28)) (h : S.card≤3) :
    ∃ a b c : Fin 29, ∀ p : Fin 28, p∈S ↔
      p.castSucc=a ∨ p.castSucc=b ∨ p.castSucc=c := by
  have cases : S.card=0 ∨ S.card=1 ∨ S.card=2 ∨ S.card=3 := by omega
  rcases cases with cz|co|ct|cth
  · obtain rfl := card_eq_zero.mp cz
    refine ⟨none,none,none,fun p=>?_⟩
    have not_last : p.castSucc≠none := Fin.castSucc_ne_last p
    simp [not_last]
  · obtain ⟨x,rfl⟩ := card_eq_one.mp co
    refine ⟨x.castSucc,none,none,fun p=>?_⟩
    have not_last : p.castSucc≠none := Fin.castSucc_ne_last p
    simp [not_last]
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp ct
    refine ⟨x.castSucc,y.castSucc,none,fun p=>?_⟩
    have not_last : p.castSucc≠none := Fin.castSucc_ne_last p
    simp [not_last]
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
    have t : (S.erase x).card=2 := by rw [card_erase_of_mem hx,cth]
    obtain ⟨y,z,_,hyz⟩ := card_eq_two.mp t
    have E : S={x,y,z} := by rw [←hyz,insert_erase hx]
    refine ⟨x.castSucc,y.castSucc,z.castSucc,fun p=>?_⟩
    simp [E]

theorem represent {G : Graph 8} (fg : Forward G) (h : 25≤arcCount G univ) :
    ∃ a b c, G=ofMissing a b c := by
  have cnt := arcCount_complement G fg
  have le : (missing G).card≤3 := by omega
  obtain ⟨a,b,c,hh⟩ := missing_triple _ le
  refine ⟨a,b,c,?_⟩
  funext i j
  by_cases e : i<j
  · obtain ⟨p,hp⟩ := pair_ex i j e
    have ix := pair_index p
    rw [hp] at ix
    have k : G i j=false ↔ index i j=a.val ∨ index i j=b.val ∨ index i j=c.val := by
      simpa only [missing,mem_filter,mem_univ,true_and,hp,Fin.ext_iff,Fin.val_castSucc,ix] using hh p
    cases v : G i j
    · rcases k.mp v with x|x|x <;> simp [ofMissing,e,x]
    · have hnot : ¬(index i j=a.val ∨ index i j=b.val ∨ index i j=c.val) :=
        fun d=>Bool.false_ne_true ((k.mpr d).symm.trans v)
      obtain ⟨a',b'⟩ := not_or.mp hnot
      obtain ⟨b',c'⟩ := not_or.mp b'
      simp [ofMissing,e,a',b',c']
  · have no : G i j=false := Bool.eq_false_iff.mpr (fun x=>e (fg i j x))
    simp [ofMissing,e,no]

#print axioms represent
end DagEightDense
