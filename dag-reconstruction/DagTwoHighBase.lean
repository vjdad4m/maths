import DagRepeatedPairRestore

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagDegreeSignatures DagLeafTails DagRepeatedPair DagTwoBitHistogram
open private head_sum univE dup_transfer from DagRepeatedPair
open scoped BigOperators

namespace DagTwoHigh
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

structure PairTwo (G : Graph n) extends Duplicate G 2 where
  bound : ∀ v,outdeg G v≤2

def flip {G : Graph n} (T : PairTwo G) : PairTwo G :=
  ⟨⟨T.b,T.a,T.ab.symm,T.hi,T.db,T.da,fun v e=>(T.only v e).symm,T.others⟩,T.bound⟩

def leafCount (G : Graph (n+1)) (r : Fin (n+1)) : ℕ := headCode G r 0

def highCount {G : Graph n} (T : PairTwo G) (r : Fin n) : ℕ :=
  bit (G T.a r)+bit (G T.b r)

theorem code_high {G : Graph (n+1)} (hn : 1≤n) (T : PairTwo G) (r : Fin (n+1)) :
    headCode G r 1=highCount T r := by
  exact head_sum T.toDuplicate r 1
    (by change 1%(n+1)+1=2; rw [Nat.mod_eq_of_lt (by omega)])

theorem higher_empty {G : Graph n} (T : PairTwo G) (r : Fin n) (j : Fin n)
    (h : 2≤j.val) : headCode G r j=0 := by
  unfold headCode
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v vm
  have e := (mem_filter.mp vm).2.2
  have u := T.bound v
  omega

theorem code_from_two {G H : Graph (n+1)} (hn : 1≤n) (T : PairTwo G) (U : PairTwo H)
    {x y : Fin (n+1)} (lo : leafCount G x=leafCount H y)
    (hi : highCount T x=highCount U y) : headCode G x=headCode H y := by
  funext j
  by_cases z : j.val=0
  · have e : j=0 := Fin.ext z
    subst j
    exact lo
  · by_cases o : j.val=1
    · have e : j=1 := Fin.ext (by
        change j.val=1%(n+1)
        rw [Nat.mod_eq_of_lt (by omega)]
        exact o)
      subst j
      rw [code_high hn T,code_high hn U,hi]
    · rw [higher_empty T _ _ (by omega),higher_empty U _ _ (by omega)]

theorem paired_transfer {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (T : PairTwo G) {q : Fin (n+1)} (dq : outdeg H q=2) :
    ∃ U : PairTwo H,U.b=q := by
  obtain ⟨ρ,hρ⟩ := full_outdegree_equiv hn deck
  obtain ⟨S,hS⟩ := dup_transfer T.toDuplicate ρ hρ dq
  refine ⟨⟨S,?_⟩,hS⟩
  intro v
  have z := hρ (ρ.symm v)
  rw [ρ.apply_symm_apply] at z
  exact z ▸ T.bound (ρ.symm v)

theorem first_bit_suffices {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (T : PairTwo G) (U : PairTwo H)
    (first : ∀ k,
      (univ.filter (fun r : Recv G=>leafCount G r.val=k ∧ G T.a r.val=true)).card =
      (univ.filter (fun r : Recv H=>leafCount H r.val=k ∧ H U.a r.val=true)).card) :
    Iso G H := by
  classical
  have hl := loopless_deck (by omega : 0<n) deck gl
  have ht := noTwoStep_deck (by omega : 3≤n) deck gt
  obtain ⟨e,ce⟩ := receiver_equiv hn deck gl gt
  have sums (k s : ℕ) :
      (univ.filter (fun r : Recv G=>leafCount G r.val=k ∧ highCount T r.val=s)).card =
      (univ.filter (fun r : Recv H=>leafCount H r.val=k ∧ highCount U r.val=s)).card := by
    apply card_filter_iso
      (s:=(univ : Finset (Recv G))) (t:=(univ : Finset (Recv H)))
      ((univE (Recv G)).trans (e.trans (univE (Recv H)).symm))
    intro v
    let x : Recv G := v.val
    change (leafCount G x.val=k ∧ highCount T x.val=s) ↔
      (leafCount H (e x).val=k ∧ highCount U (e x).val=s)
    have l : leafCount H (e x).val=leafCount G x.val := congrFun (ce x) 0
    have h : highCount U (e x).val=highCount T x.val := by
      rw [←code_high (by omega) T,←code_high (by omega) U,ce]
    rw [l,h]
  obtain ⟨ρ,hρ⟩ := refine_equiv (fun r : Recv G=>leafCount G r.val)
    (fun r : Recv H=>leafCount H r.val)
    (fun r=>G T.a r.val) (fun r=>G T.b r.val)
    (fun r=>H U.a r.val) (fun r=>H U.b r.val) sums first
  apply DagRepeatedPairRestore.from_refined hn deck gl gt hl ht T.toDuplicate U.toDuplicate ρ
  intro v
  obtain ⟨lo,a,b⟩ := hρ v
  refine ⟨code_from_two (by omega) U T lo ?_,a,b⟩
  unfold highCount
  rw [a,b]

#print axioms first_bit_suffices
end DagTwoHigh
