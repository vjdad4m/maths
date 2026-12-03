import DagTwoHighCards

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagDegreeSignatures DagLeafTails DagRepeatedPair DagTwoHigh DagTwoBitHistogram
open private outs outs_card from DagLeafTails

namespace DagTwoHigh
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def firstOnly {G : Graph n} (T : PairTwo G) (r : Fin n) : Prop :=
  G T.a r=true ∧ G T.b r=false

def common {G : Graph n} (T : PairTwo G) (r : Fin n) : Prop :=
  G T.a r=true ∧ G T.b r=true

theorem high_flip {G : Graph n} (T : PairTwo G) (r : Fin n) :
    highCount (flip T) r=highCount T r := by unfold highCount flip; exact Nat.add_comm _ _

theorem high_one {G : Graph n} (T : PairTwo G) (r : Fin n) :
    highCount T r=1 ↔ firstOnly T r ∨ firstOnly (flip T) r := by
  change bit (G T.a r)+bit (G T.b r)=1 ↔
    (G T.a r=true ∧ G T.b r=false) ∨ (G T.b r=true ∧ G T.a r=false)
  cases G T.a r <;> cases G T.b r <;> decide

theorem high_two {G : Graph n} (T : PairTwo G) (r : Fin n) :
    highCount T r=2 ↔ common T r := by
  unfold highCount common
  cases G T.a r <;> cases G T.b r <;> decide

theorem first_of_only_equal {G H : Graph n} {T : PairTwo G} {U : PairTwo H}
    {r s : Fin n} (h : highCount T r=highCount U s)
    (o : firstOnly T r ↔ firstOnly U s) :
    G T.a r=H U.a s ∧ G T.b r=H U.b s := by
  unfold highCount at h
  unfold firstOnly at o
  cases ga : G T.a r <;> cases gb : G T.b r <;>
    cases ha : H U.a s <;> cases hb : H U.b s <;> simp_all [bit]

theorem firstOnly_unique {G : Graph n} {T : PairTwo G} (gl : Loopless G)
    {c r s : Fin n} (hc : common T c) (hr : firstOnly T r) (hs : firstOnly T s) : r=s := by
  by_contra ne
  have rc : r≠c := fun e=>Bool.false_ne_true (((e ▸ hr.2)).symm.trans hc.2)
  have sc : s≠c := fun e=>Bool.false_ne_true (((e ▸ hs.2)).symm.trans hc.2)
  have sub : ({r,s,c} : Finset (Fin n)) ⊆ outs G T.a := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with e|e|e <;> subst p <;> simp [outs,hr.1,hs.1,hc.1]
  have lb := card_le_card sub
  rw [outs_card gl,T.da] at lb
  have size : ({r,s,c} : Finset (Fin n)).card=3 := by simp [ne,rc,sc]
  omega

theorem high_equiv {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (T : PairTwo G) (U : PairTwo H) :
    ∃e : Recv G≃Recv H,∀ r,headCode H (e r).val=headCode G r.val ∧
      highCount U (e r).val=highCount T r.val := by
  obtain ⟨e,he⟩ := receiver_equiv hn d gl gt
  refine ⟨e,fun r=>⟨he r,?_⟩⟩
  rw [←code_high (by omega) U,←code_high (by omega) T,he]

theorem shared_oriented {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (T : PairTwo G) (U : PairTwo H) (c : Recv G) (hc : common T c.val)
    (r : Recv G) (hr : firstOnly T r.val) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) d gl
  have ht := noTwoStep_deck (by omega : 3≤n) d gt
  obtain ⟨e,he⟩ := high_equiv hn d gl gt T U
  have q1 : highCount U (e r).val=1 := (he r).2.trans ((high_one T r.val).mpr (Or.inl hr))
  have w : ∃ V : PairTwo H, firstOnly V (e r).val ∧
      ∀ p, highCount V (e p).val=highCount T p.val := by
    obtain h|h := (high_one U (e r).val).mp q1
    · exact ⟨U,h,fun p=>(he p).2⟩
    · exact ⟨flip U,h,fun p=>(high_flip U _).trans (he p).2⟩
  obtain ⟨V,vr,vh⟩ := w
  have vc : common V (e c).val := (high_two _ _).mp ((vh c).trans ((high_two _ _).mpr hc))
  apply DagRepeatedPairRestore.from_refined hn d gl gt hl ht T.toDuplicate V.toDuplicate e
  intro p
  have both : firstOnly T p.val ↔ firstOnly V (e p).val := by
    constructor
    · intro hp
      have z : p=r := Subtype.ext (firstOnly_unique gl hc hp hr)
      exact z.symm ▸ vr
    · intro hp
      have z : e p=e r := Subtype.ext (firstOnly_unique hl vc hp vr)
      exact (e.injective z).symm ▸ hr
  have bb := first_of_only_equal (vh p).symm both
  exact ⟨(he p).1,bb.1.symm,bb.2.symm⟩

theorem shared_reconstruct {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (T : PairTwo G) (U : PairTwo H) {c : Fin (n+1)} (hc : common T c) : Iso G H := by
  classical
  let C : Recv G := ⟨c,edge_recv gt hc.1⟩
  by_cases x : ∃ r : Recv G,firstOnly T r.val
  · obtain ⟨r,hr⟩ := x
    exact shared_oriented hn d gl gt T U C hc r hr
  by_cases y : ∃ r : Recv G,firstOnly (flip T) r.val
  · obtain ⟨r,hr⟩ := y
    exact shared_oriented hn d gl gt (flip T) U C ⟨hc.2,hc.1⟩ r hr
  have hl := loopless_deck (by omega : 0<n) d gl
  have ht := noTwoStep_deck (by omega : 3≤n) d gt
  obtain ⟨e,he⟩ := high_equiv hn d gl gt T U
  apply DagRepeatedPairRestore.from_refined hn d gl gt hl ht T.toDuplicate U.toDuplicate e
  intro r
  have hn1 : highCount T r.val≠1 := by
    intro h
    obtain h|h := (high_one T r.val).mp h
    · exact x ⟨r,h⟩
    · exact y ⟨r,h⟩
  have oo : firstOnly T r.val ↔ firstOnly U (e r).val := by
    constructor
    · intro h
      exact False.elim (x ⟨r,h⟩)
    · intro h
      exact False.elim (hn1 ((he r).2.symm.trans ((high_one _ _).mpr (Or.inl h))))
  have bb := first_of_only_equal (he r).2.symm oo
  exact ⟨(he r).1,bb.1.symm,bb.2.symm⟩

#print axioms shared_reconstruct
end DagTwoHigh
