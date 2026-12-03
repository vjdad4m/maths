import DagThreeTailModel

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagTailIntersections
open DagDegreeSignatures DagLeafTails DagThreeTailModel

namespace DagThreeTailPair
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false

private def bit (b : Bool) : ℕ := if b then 1 else 0

private theorem head_low {G : Graph n} {d : ℕ} (T : Three G d)
    (gl : Loopless G) (p : Fin n) (j : Fin n) (j0 : j.val=0) :
    headCode G p j=bit (G T.l p) := by
  have e : univ.filter (fun v=>G v p=true ∧ outdeg G v=j.val+1)=
      ({T.l}:Finset (Fin n)).filter (fun v=>G v p=true) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_singleton,j0,zero_add]
    constructor
    · rintro ⟨ed,deg⟩
      have tv := edge_tail gl ed
      rw [T.emitting,mem_insert,mem_insert,mem_singleton] at tv
      have h := T.high
      rcases tv with rfl|rfl|rfl
      · rw [T.da] at deg; omega
      · rw [T.db] at deg; omega
      · exact ⟨rfl,ed⟩
    · rintro ⟨rfl,ed⟩
      exact ⟨ed,T.dl⟩
  unfold headCode
  rw [e]
  cases h : G T.l p <;> simp [bit,filter_singleton,h]

private theorem head_high {G : Graph n} {d : ℕ} (T : Three G d)
    (gl : Loopless G) (p : Fin n) (j : Fin n) (jd : j.val+1=d) :
    headCode G p j=bit (G T.a p)+bit (G T.b p) := by
  have e : univ.filter (fun v=>G v p=true ∧ outdeg G v=j.val+1)=
      ({T.a,T.b}:Finset (Fin n)).filter (fun v=>G v p=true) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,jd]
    constructor
    · rintro ⟨ed,deg⟩
      have tv := edge_tail gl ed
      rw [T.emitting,mem_insert,mem_insert,mem_singleton] at tv
      have h := T.high
      rcases tv with rfl|rfl|rfl
      · exact ⟨Or.inl rfl,ed⟩
      · exact ⟨Or.inr rfl,ed⟩
      · rw [T.dl] at deg; omega
    · rintro ⟨rfl|rfl,ed⟩
      · exact ⟨ed,T.da⟩
      · exact ⟨ed,T.db⟩
  unfold headCode
  rw [e]
  cases ga : G T.a p <;> cases gb : G T.b p <;>
    simp [bit,filter_insert,filter_singleton,ga,gb,T.ab]

private theorem bit_inj : Function.Injective bit := by decide +kernel
private theorem bit_pair : ∀ x y z w : Bool,bit x+bit y=bit z+bit w →
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by decide +kernel
private theorem bit_both : ∀ x y z w : Bool,bit x+bit y=bit z+bit w →
    ((x=true ∧ y=true) ↔ (z=true ∧ w=true)) := by decide +kernel

def swap {G : Graph n} {d : ℕ} (T : Three G d) : Three G d :=
  ⟨T.b,T.a,T.l,T.ab.symm,T.bl,T.al,by simpa only [insert_comm T.b T.a] using T.emitting,T.db,T.da,T.dl,T.high⟩

private theorem matches_low {G H : Graph (n+1)} {d : ℕ} (TG : Three G d) (TH : Three H d)
    (gl : Loopless G) (hl : Loopless H) (e : Recv G ≃ Recv H)
    (h : ∀ p,headCode H (e p).val=headCode G p.val) (p : Recv G) :
    G TG.l p.val=H TH.l (e p).val := by
  let j : Fin (n+1) := ⟨0,by omega⟩
  have f := congrFun (h p) j
  rw [head_low TH hl _ j rfl,head_low TG gl _ j rfl] at f
  exact bit_inj f.symm

private theorem matches_total_high {G H : Graph (n+1)} {d : ℕ} (TG : Three G d) (TH : Three H d)
    (gl : Loopless G) (hl : Loopless H) (e : Recv G ≃ Recv H)
    (h : ∀ p,headCode H (e p).val=headCode G p.val) (p : Recv G) :
    bit (G TG.a p.val)+bit (G TG.b p.val) =
      bit (H TH.a (e p).val)+bit (H TH.b (e p).val) := by
  have bound : d≤n := TG.da ▸ indeg_le (transpose G) TG.a
  have lo := TG.high
  let j : Fin (n+1) := ⟨d-1,by omega⟩
  have jE : j.val+1=d := by dsimp [j]; omega
  have f := congrFun (h p) j
  rw [head_high TH hl _ j jE,head_high TG gl _ j jE] at f
  exact f.symm

private theorem matched_targets {G H : Graph (n+1)} {d : ℕ} (TG : Three G d) (TH : Three H d)
    (gl : Loopless G) (gt : NoTwoStep G) (hl : Loopless H) (ht : NoTwoStep H)
    (e : Recv G ≃ Recv H) (h : ∀ p,headCode H (e p).val=headCode G p.val) :
    e (target gl gt TG.l TG.dl)=target hl ht TH.l TH.dl := by
  let p := target gl gt TG.l TG.dl
  have f : G TG.l p.val=true := (target_property gl gt TG.l TG.dl _).mpr rfl
  have g : H TH.l (e p).val=true := (matches_low TG TH gl hl e h p).symm.trans f
  exact Subtype.ext ((target_property hl ht TH.l TH.dl _).mp g)

private theorem cover_pattern (S : Finset (Fin 3)) :
    S=∅ ∨ S={0} ∨ S={1} ∨ S={2} ∨ S={0,1} ∨ S={0,2} ∨ S={1,2} ∨ S=univ := by
  have e : ∀ p∈(univ : Finset (Fin 3)).powerset,
      p=∅ ∨ p={0} ∨ p={1} ∨ p={2} ∨ p={0,1} ∨ p={0,2} ∨ p={1,2} ∨ p=univ := by decide +kernel
  exact e S (mem_powerset.mpr (subset_univ _))

private theorem anchored {G H : Graph (n+1)} {d : ℕ} (TG : Three G d) (TH : Three H d)
    (gl : Loopless G) (gt : NoTwoStep G) (hl : Loopless H) (ht : NoTwoStep H)
    (e : Recv G ≃ Recv H) (code : ∀ p,headCode H (e p).val=headCode G p.val)
    (a : G TG.a (target gl gt TG.l TG.dl).val=H TH.a (target hl ht TH.l TH.dl).val)
    (b : G TG.b (target gl gt TG.l TG.dl).val=H TH.b (target hl ht TH.l TH.dl).val) :
    Iso G H := by
  classical
  apply reconstruct_from_above TG TH gl gt hl ht e
  intro S
  have hPair (p : Recv G) : (G TG.a p.val=true ∧ G TG.b p.val=true) ↔
      (H TH.a (e p).val=true ∧ H TH.b (e p).val=true) :=
    bit_both _ _ _ _ (matches_total_high TG TH gl hl e code p)
  have hLow (p : Recv G) : G TG.l p.val=true ↔ H TH.l (e p).val=true := by
    rw [matches_low TG TH gl hl e code p]
  rcases cover_pattern S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have q := Fintype.card_congr e
    simpa [aboveCount,Fintype.card_coe] using q
  · rw [singleton_above TG gl gt,singleton_above TH hl ht,port0,port0,TG.da,TH.da]
  · rw [singleton_above TG gl gt,singleton_above TH hl ht,port1,port1,TG.db,TH.db]
  · rw [singleton_above TG gl gt,singleton_above TH hl ht,port2,port2,TG.dl,TH.dl]
  · apply card_filter_iso e
    intro p
    simpa [pred,insert_subset_iff,singleton_subset_iff] using hPair p
  · rw [pair_anchor_above TG gl gt,pair_anchor_above TH hl ht,port0,port0,a]
  · rw [pair_anchor_above TG gl gt,pair_anchor_above TH hl ht,port1,port1,b]
  · apply card_filter_iso e
    intro p
    have finite (Q : Finset (Fin 3)) : univ⊆Q ↔ 0∈Q ∧ 1∈Q ∧ 2∈Q := by
      constructor
      · exact fun s=>⟨s (mem_univ _),s (mem_univ _),s (mem_univ _)⟩
      · rintro ⟨x,y,z⟩ i _
        fin_cases i
        · exact x
        · exact y
        · exact z
    simp only [finite,pred,mem_filter,mem_univ,true_and,port0,port1,port2]
    have pair := hPair p
    have low := hLow p
    tauto

theorem reconstruct_pair {G H : Graph (n+1)} (hn : 4≤n)
    (hd : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G) {d : ℕ}
    (TG : Three G d) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) hd gl
  have ht := noTwoStep_deck (by omega : 3≤n) hd gt
  obtain ⟨ρ,hρ⟩ := full_outdegree_equiv hn hd
  have ts : tails H={ρ TG.a,ρ TG.b,ρ TG.l} := by
    ext v
    have z := hρ (ρ.symm v)
    rw [Equiv.apply_symm_apply] at z
    have h : v∈tails H ↔ ρ.symm v∈tails G := by rw [tail_mem,tail_mem,z]
    rw [h,TG.emitting]
    simp only [mem_insert,mem_singleton]
    exact or_congr (ρ.symm_apply_eq) (or_congr (ρ.symm_apply_eq) (ρ.symm_apply_eq))
  let TH : Three H d :=
    ⟨ρ TG.a,ρ TG.b,ρ TG.l,(fun z=>TG.ab (ρ.injective z)),
      (fun z=>TG.al (ρ.injective z)),(fun z=>TG.bl (ρ.injective z)),ts,
      (hρ _).trans TG.da,(hρ _).trans TG.db,(hρ _).trans TG.dl,TG.high⟩
  obtain ⟨e,he⟩ := receiver_equiv hn hd gl gt
  let p := target gl gt TG.l TG.dl
  have m := matches_total_high TG TH gl hl e he p
  have matchL := matched_targets TG TH gl gt hl ht e he
  change e p=target hl ht TH.l TH.dl at matchL
  rw [matchL] at m
  rcases bit_pair _ _ _ _ m with ⟨a,b⟩|⟨a,b⟩
  · exact anchored TG TH gl gt hl ht e he a b
  · exact anchored TG (swap TH) gl gt hl ht e he a b

#print axioms reconstruct_pair
end DagThreeTailPair
