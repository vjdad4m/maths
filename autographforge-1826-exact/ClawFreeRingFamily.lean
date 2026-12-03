import ClawFreeDegreeCoverBound
import Mathlib.Algebra.Group.Fin.Basic

namespace ClawFreeRingFamily
open Finset SimpleGraph ClawFreeRemovableEdge ClawFreeDegreeCoverBound
open scoped BigOperators
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

abbrev I (k : ℕ) := Fin (k+2)
abbrev V (k : ℕ) := I k × Fin 3

def next {k : ℕ} (i : I k) : I k := i+1
def prev {k : ℕ} (i : I k) : I k := i-1

private theorem next_prev {k : ℕ} (i : I k) : next (prev i)=i := by simp [next,prev]
private theorem prev_next {k : ℕ} (i : I k) : prev (next i)=i := by simp [next,prev]
private theorem eq_next {k : ℕ} (i j : I k) : i=next j ↔ j=prev i :=
  ⟨fun e=>by rw [e,prev_next],fun e=>by rw [e,next_prev]⟩

private theorem val_next {k : ℕ} (i : I k) : (next i).val=(i.val+1)%(k+2) := by
  simp [next,Fin.val_add]

private theorem next_ne {k : ℕ} (i : I k) : next i≠i := by
  intro e
  have h := congrArg Fin.val e
  rw [val_next] at h
  have z := i.isLt
  by_cases end' : i.val+1<k+2
  · rw [Nat.mod_eq_of_lt end'] at h
    omega
  · have q : i.val+1=k+2 := by omega
    rw [q,Nat.mod_self] at h
    omega

private theorem prev_ne {k : ℕ} (i : I k) : prev i≠i :=
  fun e=>next_ne i ((congrArg next e).symm.trans (next_prev i))

def G (k : ℕ) : SimpleGraph (V k) where
  Adj a b := (a.1=b.1 ∧ a.2≠b.2) ∨
    (a.2=1 ∧ b.2=0 ∧ b.1=next a.1) ∨
    (b.2=1 ∧ a.2=0 ∧ a.1=next b.1)
  symm := ⟨fun _ _ e=>e.elim (fun h=>.inl ⟨h.1.symm,h.2.symm⟩) (fun h=>.inr h.symm)⟩
  loopless := ⟨fun a e=>by
    rcases e with h|h|h
    · exact h.2 rfl
    · exact (by decide : (1 : Fin 3)≠0) (h.1.symm.trans h.2.1)
    · exact (by decide : (1 : Fin 3)≠0) (h.1.symm.trans h.2.1)⟩

instance (k : ℕ) : DecidableRel (G k).Adj := fun a b=>
  inferInstanceAs (Decidable ((a.1=b.1 ∧ a.2≠b.2) ∨
    (a.2=1 ∧ b.2=0 ∧ b.1=next a.1) ∨ (b.2=1 ∧ a.2=0 ∧ a.1=next b.1)))

private theorem neighbors0 {k : ℕ} (i : I k) :
    (G k).neighborFinset (i,0)={(i,1),(i,2),(prev i,1)} := by
  ext p
  obtain ⟨j,x⟩ := p
  fin_cases x <;> rw [mem_neighborFinset] <;> simp [G,eq_next,Prod.mk.injEq,eq_comm]

private theorem neighbors1 {k : ℕ} (i : I k) :
    (G k).neighborFinset (i,1)={(i,0),(i,2),(next i,0)} := by
  ext p
  obtain ⟨j,x⟩ := p
  fin_cases x <;> rw [mem_neighborFinset] <;> simp [G,Prod.mk.injEq,eq_comm]

private theorem neighbors2 {k : ℕ} (i : I k) :
    (G k).neighborFinset (i,2)={(i,0),(i,1)} := by
  ext p
  obtain ⟨j,x⟩ := p
  fin_cases x <;> rw [mem_neighborFinset] <;> simp [G,Prod.mk.injEq,eq_comm]

theorem degree0 {k : ℕ} (i : I k) : (G k).degree (i,0)=3 := by
  have a : ((i,1):V k) ∉ ({(i,2),(prev i,1)} : Finset (V k)) := by
    simp [Prod.mk.injEq,Ne.symm (prev_ne i)]
  have b : ((i,2):V k) ≠ (prev i,1) := by simp [Prod.mk.injEq]
  rw [←card_neighborFinset_eq_degree,neighbors0,card_insert_of_notMem a,card_pair b]

theorem degree1 {k : ℕ} (i : I k) : (G k).degree (i,1)=3 := by
  have a : ((i,0):V k) ∉ ({(i,2),(next i,0)} : Finset (V k)) := by
    simp [Prod.mk.injEq,Ne.symm (next_ne i)]
  have b : ((i,2):V k) ≠ (next i,0) := by simp [Prod.mk.injEq]
  rw [←card_neighborFinset_eq_degree,neighbors1,card_insert_of_notMem a,card_pair b]

theorem degree2 {k : ℕ} (i : I k) : (G k).degree (i,2)=2 := by
  rw [←card_neighborFinset_eq_degree,neighbors2,card_pair]
  simp [Prod.mk.injEq]

theorem subcubic (k : ℕ) (v : V k) : (G k).degree v≤3 := by
  obtain ⟨i,x⟩ := v
  fin_cases x
  · exact le_of_eq (degree0 i)
  · exact le_of_eq (degree1 i)
  · exact (degree2 i).le.trans (by decide)

private theorem intra {k : ℕ} (i : I k) {a b : Fin 3} (h : a≠b) :
    (G k).Adj (i,a) (i,b) := .inl ⟨rfl,h⟩

private theorem adjacent_neighbors {k : ℕ} (v : V k) :
    ∃ a b,(G k).Adj v a ∧ (G k).Adj v b ∧ (G k).Adj a b := by
  obtain ⟨i,x⟩ := v
  fin_cases x
  · exact ⟨(i,1),(i,2),intra i (by decide : (0:Fin 3)≠1),
      intra i (by decide : (0:Fin 3)≠2),intra i (by decide : (1:Fin 3)≠2)⟩
  · exact ⟨(i,0),(i,2),intra i (by decide : (1:Fin 3)≠0),
      intra i (by decide : (1:Fin 3)≠2),intra i (by decide : (0:Fin 3)≠2)⟩
  · exact ⟨(i,0),(i,1),intra i (by decide : (2:Fin 3)≠0),
      intra i (by decide : (2:Fin 3)≠1),intra i (by decide : (0:Fin 3)≠1)⟩

theorem clawfree (k : ℕ) : ClawFree (G k) := by
  intro v a b c va vb vc ab ac bc nab nac nbc
  let S : Finset (V k) := {a,b,c}
  have three : S.card=3 := by
    unfold S
    rw [card_insert_of_notMem (by simp [ab,ac]),card_pair bc]
  have sub : S⊆(G k).neighborFinset v := by
    intro w m
    have h : w=a ∨ w=b ∨ w=c := by simpa [S] using m
    apply ((G k).mem_neighborFinset v w).mpr
    rcases h with rfl|rfl|rfl
    · exact va
    · exact vb
    · exact vc
  have e : S=(G k).neighborFinset v := eq_of_subset_of_card_le sub (by
    rw [card_neighborFinset_eq_degree,three]
    exact subcubic k v)
  obtain ⟨p,q,vp,vq,pq⟩ := adjacent_neighbors v
  have a' : p∈S := e.symm ▸ ((G k).mem_neighborFinset v p).mpr vp
  have b' : q∈S := e.symm ▸ ((G k).mem_neighborFinset v q).mpr vq
  have pp : p=a ∨ p=b ∨ p=c := by simpa [S] using a'
  have qq : q=a ∨ q=b ∨ q=c := by simpa [S] using b'
  rcases pp with rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl
  · exact pq.ne rfl
  · exact nab pq
  · exact nac pq
  · exact nab pq.symm
  · exact pq.ne rfl
  · exact nbc pq
  · exact nac pq.symm
  · exact nbc pq.symm
  · exact pq.ne rfl

theorem connected (k : ℕ) : (G k).Connected := by
  have r (n : ℕ) : ∀ i : I k,i.val=n → (G k).Reachable (0,0) (i,0) := by
    induction n with
    | zero =>
      intro i e
      have h : i=0 := Fin.ext e
      subst i
      exact Reachable.refl _
    | succ n ih =>
      intro i e
      let j : I k := ⟨n,by have := i.isLt; omega⟩
      have jo : (G k).Reachable (0,0) (j,0) := ih j rfl
      have ab : (G k).Adj (j,0) (j,1) := intra j (by decide : (0:Fin 3)≠1)
      have eq : i=next j := by
        apply Fin.ext
        rw [val_next,Nat.mod_eq_of_lt (by have := i.isLt; change n+1<k+2; omega)]
        exact e
      have bc : (G k).Adj (j,1) (i,0) := .inr (.inl ⟨rfl,rfl,eq⟩)
      exact jo.trans (ab.reachable.trans bc.reachable)
  have q (v : V k) : (G k).Reachable (0,0) v := by
    have u := r v.1.val v.1 rfl
    by_cases e : v.2=0
    · have h : v=(v.1,0) := Prod.ext rfl e
      exact h.symm ▸ u
    · exact u.trans (show (G k).Adj (v.1,0) v from .inl ⟨rfl,Ne.symm e⟩).reachable
  exact ⟨fun a b=>(q a).symm.trans (q b)⟩

private theorem order (k : ℕ) : Fintype.card (V k)=3*(k+2) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm]

theorem cover (k : ℕ) : edgeCover (G k)=(3*(k+2)+1)/2 := by
  rw [exact_edge_cover (G k) (by rw [order]; omega) (connected k) (clawfree k),order]

theorem subtotal_exact (k : ℕ) : subtotal (G k)=k+2 := by
  let o : I k↪V k := ⟨fun i=>(i,0),fun _ _ e=>congrArg Prod.fst e⟩
  let S := (univ : Finset (I k)).map o
  have h : k+2∈SubtotalSizes (G k) := by
    refine ⟨S,?_,?_⟩
    · rw [order,show S=univ.map o from rfl,sum_map]
      change 3*(k+2)≤∑ i : I k,(G k).degree (i,0)
      simp_rw [degree0,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_comm]
      rfl
    · simp [S]
  have u : subtotal (G k)≤k+2 := Nat.sInf_le h
  have q := three_subtotal (G k) ⟨k+2,h⟩ (subcubic k)
  rw [order] at q
  omega

theorem sharp_connected_frontier (k : ℕ) :
    (G k).Connected ∧ ClawFree (G k) ∧ (∀ v : V k,(G k).degree v≤3) ∧
    subtotal (G k)=k+2 ∧ edgeCover (G k)=(3*(k+2)+1)/2 :=
  ⟨connected k,clawfree k,subcubic k,subtotal_exact k,cover k⟩

theorem row1801_false : 25*subtotal (G 3)+10<17*edgeCover (G 3) := by
  rw [subtotal_exact,cover]
  decide

#print axioms sharp_connected_frontier
#print axioms row1801_false
end ClawFreeRingFamily
