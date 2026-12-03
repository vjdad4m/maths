import DagJointDegreeRecover
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagDegreeSignatures
open DagJointDegree
open private inout_disjoint partition_inside from DagJointDegree
open private erase_outdeg_eq from DagDegreeSignatures

namespace DagBalanced
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def Balanced (G : Graph n) : Prop := ∀ v,indeg G univ v=outdeg G v

private theorem oriented_loopless {G : Graph n} (h : Oriented G) : Loopless G := by
  intro v
  cases e : G v v
  · rfl
  · exact (h v v e e).elim

theorem oriented_deck {G H : Graph (n+1)} (hn : 2 ≤ n)
    (d : SameDeck G H) (h : Oriented G) : Oriented H := by
  intro a b eab eba
  let s : Finset (Fin (n+1)) := {a,b}
  have hs : s.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hs' : s.card < (univ : Finset (Fin (n+1))).card := by
    simp only [card_univ, Fintype.card_fin]; omega
  obtain ⟨q, _, hq⟩ := exists_mem_notMem_of_card_lt_card hs'
  have keep (v : Fin (n+1)) (hv : v ∈ s) : v ∈ (univ.erase q : Finset _) :=
    mem_erase.mpr ⟨fun e => hq (e ▸ hv),mem_univ _⟩
  let a' : (univ.erase q : Finset (Fin (n+1))) := ⟨a,keep a (by simp [s])⟩
  let b' : (univ.erase q : Finset (Fin (n+1))) := ⟨b,keep b (by simp [s])⟩
  obtain ⟨π,hπ⟩ := deck_symm_dag d
  obtain ⟨σ,hσ⟩ := hπ q
  let e := cardIso σ hσ
  exact h _ _ ((e.property a' b').symm.trans eab) ((e.property b' a').symm.trans eba)


def energy {V : Type} [DecidableEq V] (G : V→V→Bool) (S : Finset V) : ℤ :=
  ∑ v∈S, ((indeg (fun a b=>G b a) S v : ℤ)-(indeg G S v : ℤ))^2

private theorem energy_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : V→V→Bool} {H : W→W→Bool} {S : Finset V} {T : Finset W}
    (e : FIso G S H T) : energy G S=energy H T := by
  let E : FIso (fun a b=>G b a) S (fun a b=>H b a) T :=
    ⟨e.val,fun a b=>e.property b a⟩
  unfold energy
  rw [←sum_attach S,←sum_attach T,attach_eq_univ,attach_eq_univ]
  calc
    _ = ∑ v : S,((indeg (fun a b=>H b a) T (e.val v) : ℤ)-
                (indeg H T (e.val v) : ℤ))^2 := by
      apply sum_congr rfl
      intro v _
      rw [indeg_iso e v,indeg_iso E v]
    _ = _ := Equiv.sum_comp e.val (fun v : T=>((indeg (fun a b=>H b a) T v : ℤ)-(indeg H T v : ℤ))^2)

private theorem energy_deck {G H : Graph (n+1)} (deck : SameDeck G H) :
    (∑ p : Fin (n+1),energy G (univ.erase p))=∑ p : Fin (n+1),energy H (univ.erase p) := by
  obtain ⟨π,h⟩ := deck
  calc
    _ = ∑ p : Fin (n+1),energy H (univ.erase (π p)) := by
      apply sum_congr rfl
      intro p _
      obtain ⟨σ,hs⟩ := h p
      exact energy_iso (cardIso σ hs)
    _ = _ := Equiv.sum_comp π (fun p=>energy H (univ.erase p))

private theorem degree_cap {G : Graph (n+1)} (o : Oriented G) (v : Fin (n+1)) :
    indeg G univ v+outdeg G v≤n := by
  have h := card_le_card (partition_inside G v)
  rw [card_union_of_disjoint (inout_disjoint o v),card_erase_of_mem (mem_univ v),
    card_univ,Fintype.card_fin] at h
  exact h

private theorem local_energy (n a b : ℕ) (cap : a+b≤n) :
    (n-(a+b)) • ((b : ℤ)-(a : ℤ))^2 +
      a • ((b : ℤ)-(a-1 : ℕ))^2 + b • (((b-1 : ℕ) : ℤ)-(a : ℤ))^2 =
    ((n : ℤ)-2)*((b : ℤ)-(a : ℤ))^2+(a : ℤ)+(b : ℤ) := by
  simp only [nsmul_eq_mul, Nat.cast_sub cap, Nat.cast_add]
  by_cases ha : a=0 <;> by_cases hb : b=0
  · simp [ha,hb]
  · simp [ha,Nat.cast_sub (by omega : 1≤b)]
    ring
  · simp [hb,Nat.cast_sub (by omega : 1≤a)]
    ring
  · simp [Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b)]
    ring

theorem energy_formula {G : Graph (n+1)} (o : Oriented G) :
    (∑ p : Fin (n+1),energy G (univ.erase p)) =
    ((n : ℤ)-2)*energy G univ+(∑ v : Fin (n+1),(indeg G univ v : ℤ))+
      (∑ v : Fin (n+1),(outdeg G v : ℤ)) := by
  change (∑ p : Fin (n+1),∑ v∈univ.erase p,
    ((indeg (transpose G) (univ.erase p) v : ℤ)-(indeg G (univ.erase p) v : ℤ))^2)=_
  rw [deletion_transform o (fun a b=>((b : ℤ)-(a : ℤ))^2)]
  simp_rw [local_energy _ _ _ (degree_cap o _)]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum]
  rfl

private theorem total_out_equal {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H) :
    (∑ v : Fin (n+1),(outdeg G v : ℤ))=∑ v : Fin (n+1),(outdeg H v : ℤ) := by
  obtain ⟨π,h⟩ := full_outdegree_equiv hn deck
  calc
    _ = ∑ v : Fin (n+1),(outdeg H (π v) : ℤ) := by simp_rw [h]
    _ = _ := Equiv.sum_comp π (fun v=>(outdeg H v : ℤ))

theorem balance_deck {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (o : Oriented G) (bal : Balanced G) : Balanced H := by
  have ho := oriented_deck (by omega) deck o
  have eq := energy_deck deck
  have te := total_out_equal hn deck
  have ti := total_out_equal hn (transpose_deck deck)
  change (∑ v : Fin (n+1),(indeg G univ v : ℤ))=
    ∑ v : Fin (n+1),(indeg H univ v : ℤ) at ti
  have zero : energy G univ=0 := by
    unfold energy
    change (∑ v : Fin (n+1),((outdeg G v : ℤ)-(indeg G univ v : ℤ))^2)=0
    apply sum_eq_zero
    intro v _
    rw [bal v,sub_self]
    norm_num
  rw [energy_formula o,energy_formula ho,zero,ti,te] at eq
  have prod : ((n : ℤ)-2)*energy H univ=0 := by linarith
  have haz := (mul_eq_zero.mp prod).resolve_left (by omega)
  have each := (sum_eq_zero_iff_of_nonneg (fun v (_ : v∈ (univ : Finset (Fin (n+1))))=>
    sq_nonneg ((outdeg H v : ℤ)-(indeg H univ v : ℤ)))).mp haz
  intro v
  have h := each v (mem_univ v)
  have z := sq_eq_zero_iff.mp h
  omega

private theorem checked_out_loss (G : Graph n) {u p : Fin n} (ne : u≠p) :
    indeg (transpose G) (univ.erase p) u+(if G u p then 1 else 0)=outdeg G u := by
  have e := erase_outdeg_eq (G:=G) u p
  cases a : G u p
  · simpa [a] using e
  · have pos : 0<outdeg G u := by
      change 0<(Out G u).card
      exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,ne.symm,a⟩⟩
    have q : p ≠ u ∧ G u p=true := ⟨Ne.symm ne,a⟩
    rw [if_pos q] at e
    simp only [a,if_true,decide_true]
    omega

private theorem matched_arcs {G H : Graph n} (go : Oriented G) (ho : Oriented H)
    (gb : Balanced G) (hb : Balanced H) {a p b q : Fin n} (ap : a≠p) (bq : b≠q)
    (di : indeg G (univ.erase p) a=indeg H (univ.erase q) b)
    (dout : indeg (transpose G) (univ.erase p) a=indeg (transpose H) (univ.erase q) b) :
    G a p=H b q ∧ G p a=H q b := by
  have g1 := checked_out_loss G ap
  have h1 := checked_out_loss H bq
  have g2 := checked_out_loss (transpose G) ap
  have h2 := checked_out_loss (transpose H) bq
  change indeg G (univ.erase p) a+(if G p a then 1 else 0)=indeg G univ a at g2
  change indeg H (univ.erase q) b+(if H q b then 1 else 0)=indeg H univ b at h2
  rw [gb a] at g2
  rw [hb b] at h2
  cases x : G a p <;> cases y : G p a <;> cases z : H b q <;> cases w : H q b
  all_goals try exact (go _ _ x y).elim
  all_goals try exact (ho _ _ z w).elim
  all_goals simp [x,y,z,w] at g1 h1 g2 h2 ⊢
  all_goals omega

/-- Balanced oriented digraphs are reconstructible against arbitrary digraphs. -/
theorem reconstruct {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (go : Oriented G) (gb : Balanced G) : Iso G H := by
  have ho := oriented_deck (by omega) deck go
  have hb := balance_deck hn deck go gb
  have gl := oriented_loopless go
  have hl := oriented_loopless ho
  obtain ⟨π,eq⟩ := deck
  let p : Fin (n+1) := 0
  let q := π p
  obtain ⟨σ,hσ⟩ := eq p
  let E : FIso G (univ.erase p) H (univ.erase q) := cardIso σ hσ
  let tE : FIso (transpose G) (univ.erase p) (transpose H) (univ.erase q) :=
    ⟨E.val,fun x y=>E.property y x⟩
  have restore (k : Fin n) :
      G (p.succAbove k) p=H (q.succAbove (σ k)) q ∧
      G p (p.succAbove k)=H q (q.succAbove (σ k)) := by
    have e := indeg_iso E (eraseEquiv p k)
    have f := indeg_iso tE (eraseEquiv p k)
    exact matched_arcs go ho gb hb (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
      (by simpa [E,cardIso] using e) (by simpa [tE,E,cardIso] using f)
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)
  have h₀ : τ p=q := by simp [τ]
  have hs (j : Fin n) : τ (p.succAbove j)=q.succAbove (σ j) := by simp [τ]
  refine ⟨τ,?_⟩
  intro a b
  by_cases a0 : a=p <;> by_cases b0 : b=p
  · subst a; subst b
    rw [h₀,gl,hl]
  · subst a
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq b0
    rw [h₀,hs]
    exact (restore k).2
  · subst b
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq a0
    rw [hs,h₀]
    exact (restore k).1
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq a0
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq b0
    rw [hs,hs]
    exact hσ j k

#print axioms balance_deck
#print axioms reconstruct
end DagBalanced
