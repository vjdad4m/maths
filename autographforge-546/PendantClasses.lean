import PendantChain
import ChordalRestrained
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace BurningForts
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000

private def localRank : Fin 6→ℕ := ![3,5,4,2,0,1]
private theorem local_range : ∀ a,localRank a≤5 := by decide
private theorem local_inj : Function.Injective localRank := by decide
private theorem local_simplicial :
    ∀ a b c,localAdj a b→localAdj a c→localRank a<localRank b→
      localRank a<localRank c→b≠c→localAdj b c := by decide

private def rank {m} (a : V m) : ℕ := 6*a.1.val+localRank a.2
private theorem rank_inj (m : ℕ) : Function.Injective (@rank m) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have E : 6*i.val+localRank a=6*j.val+localRank b := e
  have A := local_range a
  have B := local_range b
  have X : i=j := Fin.ext (by omega)
  have Y : a=b := local_inj (by omega)
  exact Prod.ext X Y

private theorem earlier {m} {a b : V m} (H : b.1.val+1=a.1.val) : rank b<rank a := by
  have h := local_range b.2
  have z : 6*b.1.val+localRank b.2<6*a.1.val+localRank a.2 := by omega
  exact z

theorem later_neighbors {m} {a b c : V m} (ab : (G m).Adj a b) (ac : (G m).Adj a c)
    (hb : rank a<rank b) (hc : rank a<rank c) (bc : b≠c) : (G m).Adj b c := by
  rcases ab with ⟨eqB,eB⟩|⟨stepB,pB,qB⟩|⟨revB,_,_⟩
  · rcases ac with ⟨eqC,eC⟩|⟨stepC,pC,_⟩|⟨revC,_,_⟩
    · have hB : localRank a.2<localRank b.2 := by unfold rank at hb; simpa [eqB] using hb
      have hC : localRank a.2<localRank c.2 := by unfold rank at hc; simpa [eqC] using hc
      have ne : b.2≠c.2 := fun E=>bc (Prod.ext (eqB.symm.trans eqC) E)
      exact Or.inl ⟨eqB.symm.trans eqC,local_simplicial _ _ _ eB eC hB hC ne⟩
    · exfalso
      have hB : localRank a.2<localRank b.2 := by unfold rank at hb; simpa [eqB] using hb
      have hA : a.2=1 := pC
      rw [hA] at hB
      have q : localRank 1=5 := by decide
      rw [q] at hB
      exact (not_lt_of_ge (local_range _)) hB
    · exact False.elim ((not_lt_of_ge (earlier revC).le) hc)
  · rcases ac with ⟨eqC,eC⟩|⟨stepC,pC,qC⟩|⟨revC,_,_⟩
    · exfalso
      have hC : localRank a.2<localRank c.2 := by unfold rank at hc; simpa [eqC] using hc
      have hA : a.2=1 := pB
      rw [hA] at hC
      have q : localRank 1=5 := by decide
      rw [q] at hC
      exact (not_lt_of_ge (local_range _)) hC
    · exfalso
      have d : b.1=c.1 := Fin.ext (stepB.symm.trans stepC)
      exact bc (Prod.ext d (qB.trans qC.symm))
    · exact False.elim ((not_lt_of_ge (earlier revC).le) hc)
  · exact False.elim ((not_lt_of_ge (earlier revB).le) hb)

private theorem cycle_adj_indices {n : ℕ} (hn : 3≤n) {a b : Fin n} :
    (cycleGraph n).Adj a b ↔
      a.val+1=b.val ∨ b.val+1=a.val ∨
      (a.val=0 ∧ b.val+1=n) ∨ (b.val=0 ∧ a.val+1=n) := by
  rw [cycleGraph_adj']
  rcases lt_trichotomy a.val b.val with h|h|h
  · rw [Fin.coe_sub_iff_lt.mpr h,Fin.sub_val_of_le h.le]
    have := a.isLt
    have := b.isLt
    omega
  · have eq : a=b := Fin.ext h
    subst b
    let _ : NeZero n := ⟨by omega⟩
    rw [sub_self]
    simp only [Fin.val_zero]
    omega
  · rw [Fin.sub_val_of_le h.le,Fin.coe_sub_iff_lt.mpr h]
    have := a.isLt
    have := b.isLt
    omega

private theorem two_cycle_neighbors {n : ℕ} (h : 4≤n) (i : Fin n) :
    ∃ a b : Fin n,(cycleGraph n).Adj i a ∧ (cycleGraph n).Adj i b ∧
      i≠a ∧ i≠b ∧ a≠b ∧ ¬(cycleGraph n).Adj a b := by
  have hi := i.isLt
  have ad := @cycle_adj_indices n (by omega)
  by_cases z : i.val=0
  · let a : Fin n := ⟨1,by omega⟩
    let b : Fin n := ⟨n-1,by omega⟩
    refine ⟨a,b,ad.mpr (Or.inl (by dsimp [a]; omega)),
      ad.mpr (Or.inr (Or.inr (Or.inl ⟨z,by dsimp [b]; omega⟩))),?_,?_,?_,?_⟩
    · intro e; have q:=congrArg Fin.val e; dsimp [a] at q; omega
    · intro e; have q:=congrArg Fin.val e; dsimp [b] at q; omega
    · intro e; have q:=congrArg Fin.val e; dsimp [a,b] at q; omega
    · intro e; have q:=ad.mp e; dsimp [a,b] at q; omega
  · by_cases endpos : i.val+1=n
    · let a : Fin n := ⟨0,by omega⟩
      let b : Fin n := ⟨n-2,by omega⟩
      refine ⟨a,b,ad.mpr (Or.inr (Or.inr (Or.inr ⟨rfl,endpos⟩))),
        ad.mpr (Or.inr (Or.inl (by dsimp [b]; omega))),?_,?_,?_,?_⟩
      · intro e; have q:=congrArg Fin.val e; dsimp [a] at q; omega
      · intro e; have q:=congrArg Fin.val e; dsimp [b] at q; omega
      · intro e; have q:=congrArg Fin.val e; dsimp [a,b] at q; omega
      · intro e; have q:=ad.mp e; dsimp [a,b] at q; omega
    · let a : Fin n := ⟨i.val-1,by omega⟩
      let b : Fin n := ⟨i.val+1,by omega⟩
      refine ⟨a,b,ad.mpr (Or.inr (Or.inl (by dsimp [a]; omega))),
        ad.mpr (Or.inl rfl),?_,?_,?_,?_⟩
      · intro e; have q:=congrArg Fin.val e; dsimp [a] at q; omega
      · intro e; have q:=congrArg Fin.val e; dsimp [b] at q; omega
      · intro e; have q:=congrArg Fin.val e; dsimp [a,b] at q; omega
      · intro e; have q:=ad.mp e; dsimp [a,b] at q; omega

theorem no_induced_long_cycle (m n : ℕ) : IsEmpty (cycleGraph (n+4) ↪g G m) := by
  classical
  constructor
  intro f
  obtain ⟨i,_,h⟩ := Finset.exists_min_image (univ : Finset (Fin (n+4))) (fun j=>rank (f j))
    ⟨0,mem_univ _⟩
  obtain ⟨b,c,ib,ic,ibn,icn,bcn,no⟩ := two_cycle_neighbors (n:=n+4) (by omega) i
  have k (x : Fin (n+4)) (ne : i≠x) : rank (f i)<rank (f x) := by
    have E := h x (mem_univ _)
    by_contra! L
    exact ne (f.injective (rank_inj _ (by omega)))
  exact no (f.map_rel_iff.mp
    (later_neighbors (f.map_rel_iff.mpr ib) (f.map_rel_iff.mpr ic)
      (k b ibn) (k c icn) (fun e=>bcn (f.injective e))))

theorem chordal (m : ℕ) : ChordalRestrained.Chordal (G m) :=
  ChordalRestrained.chordal_of_no_induced (no_induced_long_cycle m)

private theorem triangleLocal :
    ∀ a : Fin 6,∃ b c : Fin 6,localAdj a b ∧ localAdj a c ∧ localAdj b c := by decide
theorem triangle_at {m} (a : V m) : ∃ b c,(G m).Adj a b ∧ (G m).Adj a c ∧ (G m).Adj b c := by
  rcases a with ⟨i,a⟩
  obtain ⟨b,c,e,f,g⟩ := triangleLocal a
  exact ⟨(i,b),(i,c),inside i e,inside i f,inside i g⟩

private def localNeighbors (a : Fin 6) : Finset (Fin 6) :=
  univ.filter (localAdj a)

private theorem localBudget :
    ∀ a : Fin 6,(localNeighbors a).card+(if a=0 ∨ a=1 then 1 else 0)≤3 := by decide

theorem subcubic {m : ℕ} (u : V m) : (G m).degree u≤3 := by
  classical
  rcases u with ⟨i,a⟩
  let N := (G m).neighborFinset (i,a)
  let A := N.filter (fun v=>v.1=i)
  let B := N.filter (fun v=>v.1≠i)
  have cut : A.card+B.card=N.card := card_filter_add_card_filter_not (s:=N) (fun v=>v.1=i)
  have E : A=(localNeighbors a).image (Prod.mk i) := by
    ext x; rcases x with ⟨j,b⟩
    simp only [A,N,localNeighbors,mem_filter,mem_neighborFinset,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨he,hj⟩
      subst j
      rcases he with ⟨_,e⟩|⟨d,_,_⟩|⟨d,_,_⟩
      · exact ⟨b,e,rfl⟩
      · change i.val+1=i.val at d; omega
      · change i.val+1=i.val at d; omega
    · rintro ⟨x,e,eq⟩
      cases eq
      exact ⟨inside i e,rfl⟩
  have nA : A.card=(localNeighbors a).card := by
    rw [E,card_image_of_injective]
    exact fun _ _ e=>congrArg Prod.snd e
  have Bspec (v : V m) (hv : v∈B) :
      (i.val+1=v.1.val ∧ a=1 ∧ v.2=0) ∨ (v.1.val+1=i.val ∧ a=0 ∧ v.2=1) := by
    obtain ⟨adj,d⟩ := mem_filter.mp hv
    rcases (G m).mem_neighborFinset _ _ |>.mp adj with ⟨e,_⟩|h|h
    · exact (d e.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  have ub : B.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rcases Bspec x hx with ⟨x1,xa,xb⟩|⟨x1,xa,xb⟩ <;>
      rcases Bspec y hy with ⟨y1,ya,yb⟩|⟨y1,ya,yb⟩
    · exact Prod.ext (Fin.ext (by omega)) (xb.trans yb.symm)
    · exact ((by decide : (1:Fin 6)≠0) (xa.symm.trans ya)).elim
    · exact ((by decide : (0:Fin 6)≠1) (xa.symm.trans ya)).elim
    · exact Prod.ext (Fin.ext (by omega)) (xb.trans yb.symm)
  have ub2 : B.card ≤ (if a=0 ∨ a=1 then 1 else 0) := by
    split
    · exact ub
    · rename_i h
      have empty : B=∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨v,hv⟩
        rcases Bspec v hv with q|q
        · exact h (Or.inr q.2.1)
        · exact h (Or.inl q.2.1)
      simp [empty]
  have z := localBudget a
  rw [←card_neighborFinset_eq_degree]
  change N.card≤3
  omega

theorem clawfree {m : ℕ} {a b c d : V m} (ab : (G m).Adj a b) (ac : (G m).Adj a c) (ad : (G m).Adj a d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d) : (G m).Adj b c ∨ (G m).Adj b d ∨ (G m).Adj c d := by
  classical
  have k := subcubic a
  have D : ({b,c,d}:Finset (V m)).card=3 := by rw [card_insert_of_notMem,card_pair cd]; simp [bc,bd]
  have sub : ({b,c,d}:Finset (V m))⊆(G m).neighborFinset a := by
    intro w h
    simp only [mem_insert,mem_singleton] at h
    simp only [mem_neighborFinset]
    rcases h with rfl|rfl|rfl <;> assumption
  have E := eq_of_subset_of_card_le sub (by rw [D,card_neighborFinset_eq_degree]; exact k)
  obtain ⟨u,v,e,f,j⟩ := triangle_at a
  have eU := ((G m).mem_neighborFinset a u).mpr e
  have eV := ((G m).mem_neighborFinset a v).mpr f
  rw [←E] at eU eV
  simp only [mem_insert,mem_singleton] at eU eV
  rcases eU with rfl|rfl|rfl <;> rcases eV with rfl|rfl|rfl
  all_goals first | exact False.elim (j.ne rfl) | exact Or.inl j | exact Or.inl j.symm |
    exact Or.inr (Or.inl j) | exact Or.inr (Or.inl j.symm) | exact Or.inr (Or.inr j) | exact Or.inr (Or.inr j.symm)

theorem no_four_clique {m : ℕ} (pos : 0<m) (S : Finset (V m)) (h : S.card=4) :
    ¬∀ a∈S,∀ b∈S,a≠b→(G m).Adj a b := by
  classical
  intro hC
  have P (x : V m) (xs : x∈S) : S.erase x=(G m).neighborFinset x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨nx,ys⟩ := mem_erase.mp hy
      exact ((G m).mem_neighborFinset _ _).mpr (hC x xs y ys nx.symm)
    · rw [card_neighborFinset_eq_degree,card_erase_of_mem xs,h]
      exact subcubic _
  have stay {a b : V m} (p : (G m).Walk a b) (h : a∈S) : b∈S := by
    induction p with
    | nil => exact h
    | @cons a v b e p ih =>
      have w := ((G m).mem_neighborFinset _ _).mpr e
      rw [←P a h] at w
      exact ih (mem_of_mem_erase w)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<S.card)
  have E : S=univ := eq_univ_of_forall (fun u=>stay ((conn pos) x u).some hx)
  rw [E,card_univ] at h
  have C : Fintype.card (V m)=6*m := by simp [Nat.mul_comm]
  omega

#print axioms chordal
#print axioms subcubic
#print axioms clawfree
#print axioms no_four_clique
end BurningForts
