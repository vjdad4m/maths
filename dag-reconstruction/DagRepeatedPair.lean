import DagTwoBitHistogram
import DagBiDegreeSignatures

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open scoped BigOperators
open DagTailIntersections DagDegreeSignatures DagLeafTails DagTwoBitHistogram DagBiDegreeSignatures
open private signature_matched from DagSeparatedSink

namespace DagRepeatedPair
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

structure Duplicate (G : Graph n) (d : ℕ) where
  a : Fin n
  b : Fin n
  ab : a≠b
  hi : 1<d
  da : outdeg G a=d
  db : outdeg G b=d
  only : ∀ v,outdeg G v=d → v=a ∨ v=b
  others : ∀ v w,1<outdeg G v → outdeg G v≠d → outdeg G v=outdeg G w → v=w

def CanSpot (G : Graph n) (d : ℕ) : Prop :=
  ∀ p∈Recv G,headCode G p≠tailCode d

theorem spot_if_missing {G : Graph (n+1)} {d k : ℕ}
    (low : 0<k) (hi : k≤d) (cap : k≤n) (missing : ∀ v,outdeg G v≠k) :
    CanSpot G d := by
  intro p _ e
  let j : Fin (n+1) := ⟨k-1,by omega⟩
  have je : j.val+1=k := by dsimp [j]; omega
  have f := congrFun e j
  have z : headCode G p j=0 := by
    unfold headCode
    simp [je,missing]
  rw [z,tailCode,je,if_pos hi] at f
  omega

private theorem same_slot {G H : Graph (n+1)} {d : ℕ} (hn : 4≤n)
    (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (hl : Loopless H) (ht : NoTwoStep H) (T : Duplicate G d)
    (spot : CanSpot G d) {q : Fin (n+1)}
    (same : Iso (card G T.b) (card H q)) : outdeg H q=d := by
  have ss := signature_matched hn deck same
  have tailG : T.b∈tails G := tail_mem.mpr (by rw [T.db]; have := T.hi; omega)
  rw [signature_tail gt tailG,T.db] at ss
  have tailH : q∈tails H := by
    by_contra e
    have r : q∈Recv H := mem_sdiff.mpr ⟨mem_univ _,e⟩
    obtain ⟨ρ,hρ⟩ := receiver_equiv hn deck gl gt
    have eq := hρ (ρ.symm ⟨q,r⟩)
    rw [ρ.apply_symm_apply] at eq
    rw [signature_receiver hl e,eq] at ss
    exact spot _ (ρ.symm ⟨q,r⟩).prop ss.symm
  have eq := congrArg (fun f : Fin (n+1) → ℕ=>∑ j,f j) (signature_matched hn deck same)
  rw [signature_sum gl,signature_sum hl] at eq
  have z : indeg G univ T.b=0 := indeg_zero_iff.mpr (fun k _ _=>no_incoming_to_tail gt tailG k)
  have w : indeg H univ q=0 := indeg_zero_iff.mpr (fun k _ _=>no_incoming_to_tail ht tailH k)
  rw [z,w,add_zero,add_zero,T.db] at eq
  exact eq.symm

private theorem dup_transfer {G H : Graph n} {d : ℕ} (T : Duplicate G d)
    (ρ : Equiv.Perm (Fin n)) (hρ : ∀ v,outdeg H (ρ v)=outdeg G v)
    {q : Fin n} (qdeg : outdeg H q=d) :
    ∃ U : Duplicate H d, U.b=q := by
  let swapIf : Duplicate G d := if ρ T.b=q then T
    else ⟨T.b,T.a,T.ab.symm,T.hi,T.db,T.da,fun v e=>(T.only v e).symm,T.others⟩
  have bq : ρ swapIf.b=q := by
    have z := hρ (ρ.symm q)
    rw [ρ.apply_symm_apply,qdeg] at z
    rcases T.only _ z.symm with a|b
    · have a' : ρ T.a=q := by rw [←a,ρ.apply_symm_apply]
      have f : ρ T.b≠q := fun h=>T.ab (ρ.injective (a'.trans h.symm))
      simp [swapIf,f,a']
    · have b' : ρ T.b=q := by rw [←b,ρ.apply_symm_apply]
      simp [swapIf,b']
  let U : Duplicate H d := ⟨ρ swapIf.a,ρ swapIf.b,fun h=>swapIf.ab (ρ.injective h),
    T.hi,(hρ _).trans swapIf.da,(hρ _).trans swapIf.db,
    fun v e=>by
      have z := (hρ (ρ.symm v)).symm
      rw [ρ.apply_symm_apply,e] at z
      rcases swapIf.only _ z with a|b
      · exact Or.inl (ρ.symm_apply_eq.mp a)
      · exact Or.inr (ρ.symm_apply_eq.mp b),
    fun v w lo ne eq=>by
      have a := (hρ (ρ.symm v)).symm
      have b := (hρ (ρ.symm w)).symm
      rw [ρ.apply_symm_apply] at a b
      exact ρ.symm.injective (swapIf.others _ _ (a ▸ lo) (a ▸ ne) (a.trans (eq.trans b.symm)))⟩
  exact ⟨U,bq⟩

private theorem head_sum {G : Graph n} {d : ℕ} (T : Duplicate G d)
    (r : Fin n) (j : Fin n) (je : j.val+1=d) :
    headCode G r j=bit (G T.a r)+bit (G T.b r) := by
  have e : univ.filter (fun v=>G v r=true ∧ outdeg G v=j.val+1)=
      ({T.a,T.b}:Finset (Fin n)).filter (fun v=>G v r=true) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,je]
    constructor
    · rintro ⟨arc,z⟩
      exact ⟨T.only _ z,arc⟩
    · rintro ⟨rfl|rfl,arc⟩
      · exact ⟨arc,T.da⟩
      · exact ⟨arc,T.db⟩
  unfold headCode
  rw [e]
  cases a : G T.a r <;> cases b : G T.b r <;>
    simp [a,b,bit,filter_insert,filter_singleton,T.ab]

def strip {G : Graph n} (d : ℕ) (r : Fin n) (j : Fin n) : ℕ :=
  if j.val+1=d then 0 else headCode G r j


private theorem full_card_deg {G H : Graph n} {p q : Fin n} (gt : NoTwoStep G)
    (ht : NoTwoStep H) (pg : p∈tails G) (qh : q∈tails H)
    (E : FIso G (univ.erase p) H (univ.erase q)) (v : (univ.erase p : Finset _)) :
    outdeg G v.val=outdeg H (E.val v).val := by
  let e : FIso (transpose G) (univ.erase p) (transpose H) (univ.erase q) :=
    ⟨E.val,fun a b=>E.property b a⟩
  have z := indeg_iso e v
  change indeg (transpose G) (univ.erase p) v = indeg (transpose H) (univ.erase q) (E.val v) at z
  rw [erased_outdeg gt pg,erased_outdeg ht qh] at z
  exact z

private def embedRecv {G : Graph n} {p : Fin n} (pg : p∈tails G) (v : Recv G) :
    (univ.erase p : Finset (Fin n)) :=
  ⟨v.val,mem_erase.mpr ⟨fun e=>(mem_sdiff.mp v.prop).2 (e ▸ pg),mem_univ _⟩⟩

private def recvEraseEquiv {G : Graph n} {p : Fin n} (pg : p∈tails G) :
    Recv G ≃ {v : (univ.erase p : Finset (Fin n)) // outdeg G v.val=0} :=
  ⟨fun v=>⟨embedRecv pg v,(recv_iff _).mp v.prop⟩,
    fun v=>⟨v.val.val,(recv_iff _).mpr v.prop⟩,fun _=>rfl,fun _=>rfl⟩

private def recvCardEquiv {G H : Graph n} {p q : Fin n} (gt : NoTwoStep G)
    (ht : NoTwoStep H) (pg : p∈tails G) (qh : q∈tails H)
    (E : FIso G (univ.erase p) H (univ.erase q)) : Recv G ≃ Recv H :=
  (recvEraseEquiv pg).trans ((E.val.subtypeEquiv (p:=fun v=>outdeg G v.val=0)
      (q:=fun v=>outdeg H v.val=0) (fun v=>by rw [full_card_deg gt ht pg qh E v])).trans
    (recvEraseEquiv qh).symm)

private theorem code_filter_erase {G : Graph n} {r p : Fin n} {d : ℕ} {j : Fin n}
    (dp : outdeg G p=d) (jd : j.val+1≠d) :
    univ.filter (fun v=>G v r=true ∧ outdeg G v=j.val+1)=
      (univ.erase p).filter (fun v=>G v r=true ∧ outdeg G v=j.val+1) := by
  ext v
  simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
  exact ⟨fun hv=>⟨fun e=>jd (hv.2.symm.trans (e ▸ dp)),hv⟩,And.right⟩

private theorem strip_from_card {G H : Graph n} {d : ℕ}
    (T : Duplicate G d) (U : Duplicate H d) (gt : NoTwoStep G) (ht : NoTwoStep H)
    (pg : T.b∈tails G) (qh : U.b∈tails H)
    (E : FIso G (univ.erase T.b) H (univ.erase U.b)) (v : Recv G) :
    strip (G:=G) d v.val=strip (G:=H) d (recvCardEquiv gt ht pg qh E v).val := by
  funext j
  by_cases h : j.val+1=d
  · simp [strip,h]
  · simp only [strip,h,if_false,headCode]
    rw [code_filter_erase T.db h,code_filter_erase U.db h]
    apply card_filter_iso E.val
    intro x
    have ed := E.property x (embedRecv pg v)
    change G x.val v.val = H (E.val x).val (recvCardEquiv gt ht pg qh E v).val at ed
    rw [ed,full_card_deg gt ht pg qh E x]

private theorem first_from_card {G H : Graph n} {d : ℕ}
    (T : Duplicate G d) (U : Duplicate H d) (gt : NoTwoStep G) (ht : NoTwoStep H)
    (pg : T.b∈tails G) (qh : U.b∈tails H)
    (E : FIso G (univ.erase T.b) H (univ.erase U.b)) (v : Recv G) :
    G T.a v.val=H U.a (recvCardEquiv gt ht pg qh E v).val := by
  let a : (univ.erase T.b : Finset _) := ⟨T.a,mem_erase.mpr ⟨T.ab,mem_univ _⟩⟩
  have d' := full_card_deg gt ht pg qh E a
  change outdeg G T.a=outdeg H (E.val a).val at d'
  rw [T.da] at d'
  obtain x|x := U.only _ d'.symm
  · have h := E.property a (embedRecv pg v)
    change G T.a v.val=H (E.val a).val (recvCardEquiv gt ht pg qh E v).val at h
    simpa [x] using h
  · exact ((mem_erase.mp (E.val a).prop).1 x).elim


private def univE (V : Type) [Fintype V] : (univ : Finset V) ≃ V :=
  ⟨Subtype.val,fun v=>⟨v,mem_univ v⟩,fun _=>rfl,fun _=>rfl⟩

theorem refined_receivers {G H : Graph (n+1)} {d : ℕ} (hn : 4≤n)
    (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G) (ht : NoTwoStep H)
    (T : Duplicate G d) (U : Duplicate H d)
    (E : FIso G (univ.erase T.b) H (univ.erase U.b)) :
    ∃ e : Recv G≃Recv H,∀ v,
      headCode H (e v).val=headCode G v.val ∧
      H U.a (e v).val=G T.a v.val ∧ H U.b (e v).val=G T.b v.val := by
  classical
  have pg : T.b∈tails G := tail_mem.mpr (by rw [T.db]; have := T.hi; omega)
  have qh : U.b∈tails H := tail_mem.mpr (by rw [U.db]; have := U.hi; omega)
  let e₀ := recvCardEquiv gt ht pg qh E
  obtain ⟨e₁,h₁⟩ := receiver_equiv hn deck gl gt
  let stripG (r : Recv G) := strip (G:=G) d r.val
  let stripH (r : Recv H) := strip (G:=H) d r.val
  let a (r : Recv G) := G T.a r.val
  let b (r : Recv G) := G T.b r.val
  let c (r : Recv H) := H U.a r.val
  let dd (r : Recv H) := H U.b r.val
  have dBound : d≤n := T.da ▸ indeg_le (transpose G) T.a
  let j : Fin (n+1) := ⟨d-1,by omega⟩
  have je : j.val+1=d := by dsimp [j]; have := T.hi; omega
  obtain ⟨e,ee⟩ := refine_equiv stripG stripH a b c dd
    (fun k r=>by
      apply card_filter_iso
        (s:=(univ : Finset (Recv G))) (t:=(univ : Finset (Recv H)))
        ((univE (Recv G)).trans (e₁.trans (univE (Recv H)).symm))
      intro v
      let x : Recv G := v.val
      change (stripG x=k ∧ bit (a x)+bit (b x)=r) ↔
        (stripH (e₁ x)=k ∧ bit (c (e₁ x))+bit (dd (e₁ x))=r)
      have s : stripH (e₁ x)=stripG x := by
        funext k
        simp only [stripG,stripH,strip]
        rw [congrFun (h₁ x) k]
      have ha : headCode G x.val j=bit (a x)+bit (b x) := head_sum T x.val j je
      have hb : headCode H (e₁ x).val j=bit (c (e₁ x))+bit (dd (e₁ x)) :=
        head_sum U (e₁ x).val j je
      rw [s,←ha,←hb,h₁ x])
    (fun k=>by
      apply card_filter_iso
        (s:=(univ : Finset (Recv G))) (t:=(univ : Finset (Recv H)))
        ((univE (Recv G)).trans (e₀.trans (univE (Recv H)).symm))
      intro v
      let x : Recv G := v.val
      change (stripG x=k ∧ a x=true) ↔ (stripH (e₀ x)=k ∧ c (e₀ x)=true)
      have s : stripG x=stripH (e₀ x) := strip_from_card T U gt ht pg qh E x
      have t : a x=c (e₀ x) := first_from_card T U gt ht pg qh E x
      rw [s,t])
  refine ⟨e,fun v=>⟨?_,(ee v).2.1,(ee v).2.2⟩⟩
  have s := congrFun (ee v).1
  funext k
  by_cases kd : k.val+1=d
  · rw [head_sum T v.val k kd,head_sum U (e v).val k kd]
    change bit (c (e v)) + bit (dd (e v))=bit (a v)+bit (b v)
    rw [(ee v).2.1,(ee v).2.2]
  · simpa [stripG,stripH,strip,kd] using s k

end DagRepeatedPair
