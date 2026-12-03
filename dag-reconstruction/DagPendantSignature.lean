import DagSeparatedSink
import DagArcCount

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagDegreeSignatures DagArcCount
open private full_degreeSet_eq erase_outdeg_eq from DagDegreeSignatures

namespace DagPendantSignature
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- Deletion removes the deleted vertex's own contribution to the outdegree
threshold, and one contribution for each incoming neighbor at the threshold. -/
theorem signature_sum {G : Graph n} (gl : Loopless G) (p j : Fin n) :
    degreeSignature G p j = tailCode (outdeg G p) j + headCode G p j := by
  let D := degreeSet G univ (j.val+1)
  let U := degreeSet G (univ.erase p) (j.val+1)
  let A := ({p}:Finset (Fin n)).filter (fun v=>j.val+1≤outdeg G v)
  let B := univ.filter (fun v=>G v p=true ∧ outdeg G v=j.val+1)
  have sub : U⊆D := by
    intro v hv
    have a := (mem_filter.mp hv).2
    change j.val+1≤indeg (transpose G) (univ.erase p) v at a
    rw [erase_outdeg_eq] at a
    exact mem_filter.mpr ⟨mem_univ _,a.trans (Nat.sub_le _ _)⟩
  have partition : D\U=A∪B := by
    ext v
    by_cases q : v=p
    · subst v
      simp only [D,U,A,B,degreeSet,mem_sdiff,mem_filter,mem_erase,mem_union,mem_singleton,
        mem_univ,true_and,and_true,ne_eq,not_true_eq_false,false_and,not_false_eq_true,
        gl p,Bool.false_eq_true,false_or]
      rw [or_false]
      rfl
    · have r : p≠v := Ne.symm q
      simp only [D,U,A,B,degreeSet,mem_sdiff,mem_filter,mem_erase,mem_union,mem_singleton,
        mem_univ,true_and,and_true,q,false_and,false_or,not_and]
      change (j.val+1≤outdeg G v ∧ (v≠p → ¬j.val+1≤indeg (transpose G) (univ.erase p) v)) ↔ _
      rw [erase_outdeg_eq]
      by_cases e : G v p=true <;> simp [e,q,r] <;> omega
  have apart : Disjoint A B := by
    apply disjoint_left.mpr
    intro v ha hb
    have q := mem_singleton.mp (mem_filter.mp ha).1
    subst v
    have ep := (mem_filter.mp hb).2.1
    rw [gl] at ep
    contradiction
  have one : A.card=tailCode (outdeg G p) j := by
    unfold A tailCode
    rw [filter_singleton]
    split <;> simp
  change D.card-U.card=_
  rw [←card_sdiff_of_subset sub,partition,card_union_of_disjoint apart,one]
  rfl

private theorem matching_signature {G H : Graph (n+1)} (hn : 4≤n) (hd : SameDeck G H)
    {p q : Fin (n+1)} (mate : Iso (DagPathSquare.card G p) (DagPathSquare.card H q))
    (j : Fin (n+1)) : degreeSignature G p j=degreeSignature H q j := by
  obtain ⟨σ,s⟩ := mate
  unfold degreeSignature
  rw [full_degreeSet_eq hn hd,degreeSet_iso (cardIso σ s)]

private theorem has_arc_of_head {G : Graph n} {p j : Fin n} (h : 0<headCode G p j) :
    ∃ a,G a p=true ∧ outdeg G a=j.val+1 := by
  obtain ⟨a,ma⟩ := card_pos.mp h
  exact ⟨a,(mem_filter.mp ma).2⟩

private theorem arc_out_pos {G : Graph n} (gl : Loopless G) {a b : Fin n} (e : G a b=true) :
    0<outdeg G a := tail_mem.mp (edge_tail gl e)

private theorem unique_out {G : Graph n} (gl : Loopless G) {a b c : Fin n}
    (one : outdeg G a=1) (eb : G a b=true) (ec : G a c=true) : b=c := by
  let S := univ.filter (fun v=>v≠a ∧ G a v=true)
  have h : S.card=1 := one
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  have add (v : Fin n) (e : G a v=true) : v=x := by
    have neq : v≠a := by
      intro q
      subst v
      exact Bool.false_ne_true ((gl _).symm.trans e)
    have mem : v∈S := mem_filter.mpr ⟨mem_univ _,neq,e⟩
    rwa [hx,mem_singleton] at mem
  exact (add b eb).trans (add c ec).symm

theorem isolated_reconstruction {G H : Graph (n+1)} (hn : 2≤n)
    (deck : SameDeck G H) (gl : Loopless G) {p : Fin (n+1)}
    (gi : ∀ a,G a p=false ∧ G p a=false) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) deck gl
  obtain ⟨π,mate⟩ := deck
  let q := π p
  have out : outdeg G p=0 := by
    apply indeg_zero_iff.mpr
    intro a _ _
    exact (gi a).2
  have inc : indeg G univ p=0 := indeg_zero_iff.mpr (fun a _ _=>(gi a).1)
  have r := incident_count_matched hn ⟨π,mate⟩ (mate p)
  change indeg G univ p+outdeg G p=indeg H univ q+outdeg H q at r
  have in0 : indeg H univ q=0 := by omega
  have out0 : outdeg H q=0 := by omega
  have hi (a : Fin (n+1)) : H a q=false ∧ H q a=false := by
    by_cases e : a=q
    · subst a
      exact ⟨hl q,hl q⟩
    · exact ⟨indeg_zero_iff.mp in0 a (mem_univ _) e,
        indeg_zero_iff.mp out0 a (mem_univ _) e⟩
  obtain ⟨σ,s⟩ := mate p
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)
  have h₀ : τ p=q := by simp [τ]
  have hs (i : Fin n) : τ (p.succAbove i)=q.succAbove (σ i) := by simp [τ]
  refine ⟨τ,?_⟩
  intro a b
  by_cases ap : a=p
  · subst a
    rw [h₀,(gi b).2,(hi (τ b)).2]
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ap
    by_cases bp : b=p
    · subst b
      rw [h₀,(gi _).1,(hi _).1]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq bp
      rw [hs,hs]
      exact s i j

/-- A source with a single target of indegree at least two can be restored
when the vertices with the target's card indegree lie in a single
automorphism orbit of the card. -/
theorem source_leaf_orbit_reconstruct {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (gl : Loopless G) {p a : Fin (n+1)}
    (pin : indeg G univ p=0) (pout : outdeg G p=1) (pa : G p a=true)
    (large : 2≤indeg G univ a)
    {ia : Fin n} (ia_eq : p.succAbove ia=a)
    (orbit : ∀ i : Fin n,indeg G (univ.erase p) (p.succAbove i)=indeg G (univ.erase p) a →
      ∃ δ : Equiv.Perm (Fin n), (∀ x y,card G p x y=card G p (δ x) (δ y)) ∧ δ ia=i) :
    Iso G H := by
  have hl := loopless_deck (by omega : 0<n) deck gl
  have an : a≠p := fun h=>Fin.succAbove_ne p ia (ia_eq.trans h)
  let d := indeg G univ a
  let j : Fin (n+1) := ⟨d-1,by
    have cap := indeg_le G a
    dsimp [d]
    omega⟩
  have J : j.val+1=d := by dsimp [j,d]; omega
  have bp : 0<headCode (transpose G) p j := by
    apply card_pos.mpr
    refine ⟨a,mem_filter.mpr ⟨mem_univ _,pa,?_⟩⟩
    change d=j.val+1
    omega
  obtain ⟨π,mate⟩ := deck
  let q := π p
  have count := incident_count_matched (by omega : 2≤n) ⟨π,mate⟩ (mate p)
  change indeg G univ p+outdeg G p=indeg H univ q+outdeg H q at count
  rw [pin,pout,zero_add] at count
  have sig := matching_signature hn (transpose_deck ⟨π,mate⟩)
    (transpose_iso (mate p)) j
  change degreeSignature (transpose G) p j=degreeSignature (transpose H) q j at sig
  rw [signature_sum (G:=transpose G) (fun x=>gl x) p j,
    signature_sum (G:=transpose H) (fun x=>hl x) q j] at sig
  have tz : tailCode (outdeg (transpose H) q) j=0 := by
    have e : outdeg (transpose H) q=indeg H univ q := rfl
    have z : ¬ j.val+1≤outdeg (transpose H) q := by dsimp [d] at J; omega
    simp [tailCode,z]
  rw [tz,zero_add] at sig
  obtain ⟨b,hb,bd⟩ := has_arc_of_head (show 0<headCode (transpose H) q j by omega)
  change H q b=true at hb
  change indeg H univ b=j.val+1 at bd
  have bp' := arc_out_pos hl hb
  have qin : indeg H univ q=0 := by omega
  have qout : outdeg H q=1 := by omega
  have bn : b≠q := by
    intro e
    subst b
    exact Bool.false_ne_true ((hl _).symm.trans hb)
  obtain ⟨σ,s⟩ := mate p
  obtain ⟨ib,bi⟩ := Fin.exists_succAbove_eq bn
  let i := σ.symm ib
  have E2 : q.succAbove (σ i)=b := by simpa [i] using bi
  have E : indeg G (univ.erase p) (p.succAbove i)=
      indeg H (univ.erase q) (q.succAbove (σ i)) := by
    simpa [cardIso,q] using (indeg_iso (cardIso σ s) (eraseEquiv p i))
  rw [E2] at E
  have yd : indeg H (univ.erase q) b=d-1 := by
    have e := erase_outdeg_eq (G:=transpose H) b q
    change indeg H (univ.erase q) b =
      indeg H univ b - (if q≠b ∧ H q b=true then 1 else 0) at e
    rw [e,if_pos ⟨bn.symm,hb⟩,bd,J]
  have xd : indeg G (univ.erase p) a=d-1 := by
    have e := erase_outdeg_eq (G:=transpose G) a p
    change indeg G (univ.erase p) a =
      indeg G univ a - (if p≠a ∧ G p a=true then 1 else 0) at e
    rw [e,if_pos ⟨an.symm,pa⟩]
  rw [yd,←xd] at E
  obtain ⟨δ,auto,di⟩ := orbit i E
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
    ((Equiv.optionCongr (δ.trans σ)).trans (finSuccEquiv' q).symm)
  have h₀ : τ p=q := by simp [τ]
  have hs (w : Fin n) : τ (p.succAbove w)=q.succAbove (σ (δ w)) := by simp [τ]
  have ta : τ a=b := by rw [←ia_eq,hs,di,E2]
  have noG (x : Fin (n+1)) : G x p=false := by
    by_cases h : x=p
    · simpa [h] using gl p
    · exact indeg_zero_iff.mp pin x (mem_univ _) h
  have noH (x : Fin (n+1)) : H x q=false := by
    by_cases h : x=q
    · simpa [h] using hl q
    · exact indeg_zero_iff.mp qin x (mem_univ _) h
  refine ⟨τ,?_⟩
  intro x y
  by_cases xp : x=p
  · subst x
    rw [h₀]
    by_cases k : y=a
    · subst y
      rwa [ta,hb]
    · have hG : G p y=false := Bool.eq_false_iff.mpr (fun ey=>k (unique_out gl pout ey pa))
      have hH : H q (τ y)=false := Bool.eq_false_iff.mpr (fun ey=>
        k (τ.injective ((unique_out hl qout ey hb).trans ta.symm)))
      rw [hG,hH]
  · obtain ⟨w,rfl⟩ := Fin.exists_succAbove_eq xp
    by_cases yp : y=p
    · subst y
      rw [h₀,noG,noH]
    · obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq yp
      rw [hs,hs]
      exact (auto w z).trans (s (δ w) (δ z))

/-- A source with a single target of indegree at least two can be restored
when that target's indegree in the deletion card is unique. -/
theorem source_leaf_reconstruct {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (gl : Loopless G) {p a : Fin (n+1)}
    (pin : indeg G univ p=0) (pout : outdeg G p=1) (pa : G p a=true)
    (large : 2≤indeg G univ a)
    (unique : ∀ x≠p,indeg G (univ.erase p) x=indeg G (univ.erase p) a → x=a) :
    Iso G H := by
  have an : a≠p := by
    intro e
    subst a
    exact Bool.false_ne_true ((gl _).symm.trans pa)
  obtain ⟨ia,ie⟩ := Fin.exists_succAbove_eq an
  refine source_leaf_orbit_reconstruct hn deck gl pin pout pa large (ia_eq:=ie) ?_
  intro i h
  have eq := unique _ (Fin.succAbove_ne _ _) h
  have e : ia=i := Fin.succAbove_right_injective (ie.trans eq.symm)
  exact ⟨Equiv.refl _,fun _ _=>rfl,e⟩

/-- P→A, R→A,B, A,B→T, with A and B interchangeable after removing P. -/
def pendantExample : Graph 5 := fun a b=>decide
    ((a.val=0 ∧ b.val=2) ∨ (a.val=1 ∧ b.val∈[2,3]) ∨ (a.val∈[2,3] ∧ b.val=4))

private theorem example_loopless : Loopless pendantExample := by
  unfold Loopless
  decide
private theorem example_same_indeg : ∀ i : Fin 4,
    indeg pendantExample (univ.erase 0) ((0:Fin 5).succAbove i)=
      indeg pendantExample (univ.erase 0) 2 →
    i=1 ∨ i=2 := by decide
private theorem example_auto : ∀ x y : Fin 4,card pendantExample 0 x y =
    card pendantExample 0 (Equiv.swap (1:Fin 4) 2 x) (Equiv.swap (1:Fin 4) 2 y) := by decide

theorem example_no_separated_end :
    (¬∃ p,DagSeparatedSink.SeparatedSink pendantExample p) ∧
    (¬∃ p,DagSeparatedSink.SeparatedSink (transpose pendantExample) p) := by
  unfold DagSeparatedSink.SeparatedSink
  decide

theorem example_reconstruct {H : Graph 5} (deck : SameDeck pendantExample H) :
    Iso pendantExample H := by
  apply source_leaf_orbit_reconstruct (n:=4) (p:=0) (a:=2) (ia:=1)
    (by decide) deck example_loopless (by decide) (by decide) (by decide) (by decide) (by decide)
  intro i e
  rcases example_same_indeg i e with rfl|rfl
  · exact ⟨Equiv.refl _,fun _ _=>rfl,rfl⟩
  · exact ⟨Equiv.swap (1:Fin 4) 2,example_auto,by decide⟩

#print axioms example_no_separated_end
#print axioms example_reconstruct
#print axioms source_leaf_orbit_reconstruct
#print axioms source_leaf_reconstruct
#print axioms signature_sum
#print axioms isolated_reconstruction
end DagPendantSignature
