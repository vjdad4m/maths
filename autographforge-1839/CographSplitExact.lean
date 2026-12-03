import CographSplitJoin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CographSplitJoin
open Finset SimpleGraph
set_option maxHeartbeats 14000000

def WellSplit {m : ℕ} (T : Finset (V m)) : Prop :=
  ∀ u : T,Nat.card {v : T // ((G m).induce (T : Set (V m))).Reachable u v}≤(T.card+1)/2

noncomputable def splitNum (m : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset (V m),S.card=k ∧ WellSplit (univ \ S)}

private theorem missing_side_cap {m : ℕ} (T : Finset (V m)) (b : Bool)
    (noCore : ∀ a : Fin 2,core a∉T) (noSide : ∀ i : Fin m,bip b i∉T) :
    T.card≤2*m-1 := by
  have support (v : T) :
      (∃ i : Fin m,v.val=bip (!b) i) ∨ ∃ j : Fin (m-1),v.val=island j := by
    obtain ⟨v,mem⟩ := v
    rcases v with a|(⟨c,i⟩|j)
    · exact (noCore a mem).elim
    · have ne : c≠b := fun eq=>by subst c; exact noSide i mem
      have ce : c=(!b) := by cases c <;> cases b <;> simp_all
      exact Or.inl ⟨i,by cases ce; rfl⟩
    · exact Or.inr ⟨j,rfl⟩
  classical
  let decode : Fin m⊕Fin (m-1)→V m := Sum.elim (bip (!b)) island
  have ex : ∀ v : T,∃ w,decode w=v.val := by
    intro v
    rcases support v with ⟨i,e⟩|⟨j,e⟩
    · exact ⟨.inl i,e.symm⟩
    · exact ⟨.inr j,e.symm⟩
  choose f fe using ex
  have inj : Function.Injective f := by
    intro a c eq
    apply Subtype.ext
    exact (fe a).symm.trans ((congrArg decode eq).trans (fe c))
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  omega

private theorem almost_all_reachable {m : ℕ} (T : Finset (V m)) (big : 2*m≤T.card) (p : 0<m) :
    ∃ u : T,∀ v : T,(∃ j : Fin (m-1),v.val=island j) ∨
      ((G m).induce (T : Set (V m))).Reachable u v := by
  let J := (G m).induce (T : Set (V m))
  by_cases h : ∃ a : Fin 2,core a∈T
  · obtain ⟨a,am⟩ := h
    let u : T := ⟨core a,am⟩
    refine ⟨u,fun v=>Or.inr ?_⟩
    by_cases eq : u=v
    · subst v; exact .rfl
    · have e : J.Adj u v := core_adj a v.val (fun ve=>eq (Subtype.ext ve))
      exact e.reachable
  · have noCore (a : Fin 2) : core a∉T := fun e=>h ⟨a,e⟩
    have side (b : Bool) : ∃ i : Fin m,bip b i∈T := by
      by_contra! no
      have cap := missing_side_cap T b noCore no
      omega
    obtain ⟨a,am⟩ := side false
    obtain ⟨b,bm⟩ := side true
    let u : T := ⟨bip false a,am⟩
    let w : T := ⟨bip true b,bm⟩
    have edge : J.Adj u w := bip_adj a b
    refine ⟨u,?_⟩
    rintro ⟨v,vm⟩
    rcases v with c|(⟨c,i⟩|j)
    · exact (noCore c vm).elim
    · right
      cases c
      · exact edge.reachable.trans
          (show J.Adj w ⟨bip false i,vm⟩ from (bip_adj i b).symm).reachable
      · exact (show J.Adj u ⟨bip true i,vm⟩ from bip_adj a i).reachable
    · exact Or.inl ⟨j,rfl⟩

theorem split_requires_small {m : ℕ} (p : 0<m) (T : Finset (V m))
    (ok : WellSplit T) : T.card≤2*m-1 := by
  by_contra! l
  have big : 2*m≤T.card := by omega
  obtain ⟨u,reach⟩ := almost_all_reachable T big p
  let Q := {x : T // ((G m).induce (T : Set (V m))).Reachable u x}
  let decode : Q⊕Fin (m-1)→V m := Sum.elim (fun q=>q.val.val) island
  have ex : ∀ v : T,∃ w,decode w=v.val := by
    intro v
    rcases reach v with ⟨i,e⟩|r
    · exact ⟨.inr i,e.symm⟩
    · exact ⟨.inl ⟨v,r⟩,rfl⟩
  classical
  choose f fe using ex
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    exact (fe a).symm.trans ((congrArg decode eq).trans (fe b))
  have h := Nat.card_le_card_of_injective f inj
  have k := ok u
  change Nat.card Q≤(T.card+1)/2 at k
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=Fin (m-1)),Fintype.card_fin,
    Nat.card_eq_fintype_card (α:=T),Fintype.card_coe] at h
  omega

private def bipLeft (m : ℕ) : Fin m ↪ V m :=
  ⟨bip false,fun _ _ h=>(Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2⟩
private def islands (m : ℕ) : Fin (m-1) ↪ V m :=
  ⟨island,fun _ _ h=>Sum.inr.inj (Sum.inr.inj h)⟩
private def witness (m : ℕ) : Finset (V m) :=
  univ.map (bipLeft m) ∪ univ.map (islands m)
private theorem witness_size (m : ℕ) (p : 0<m) : (witness m).card=2*m-1 := by
  have disj : Disjoint (univ.map (bipLeft m)) (univ.map (islands m)) := by
    refine disjoint_left.mpr ?_
    intro v h j
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    obtain ⟨b,_,eq⟩ := mem_map.mp j
    change island b=bip false a at eq
    have cl := congrArg (tag (m:=m)) eq
    change (3:Fin 4)=1 at cl
    exact (by decide : (3:Fin 4)≠1) cl
  rw [witness,card_union_of_disjoint disj,card_map,card_map,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  omega

private theorem witness_tag {m : ℕ} {v : V m} (h : v∈witness m) : tag v=1 ∨ tag v=3 := by
  rcases mem_union.mp h with e|e
  · obtain ⟨i,_,rfl⟩ := mem_map.mp e
    exact Or.inl rfl
  · obtain ⟨i,_,rfl⟩ := mem_map.mp e
    exact Or.inr rfl

private theorem witness_splits (m : ℕ) (p : 0<m) : WellSplit (witness m) := by
  intro u
  let S := witness m
  let J := (G m).induce (S : Set (V m))
  have noEdge (a b : S) (e : J.Adj a b) : False := by
    have e' : tagAdj (tag a.val) (tag b.val) := e.2
    have ha := witness_tag a.prop
    have hb := witness_tag b.prop
    have q : ∀ i j : Fin 4, (i=1 ∨ i=3) → (j=1 ∨ j=3) → ¬tagAdj i j := by decide +kernel
    exact q _ _ ha hb e' 
  have reach_eq (v : S) (r : J.Reachable u v) : u=v := by
    obtain ⟨w⟩ := r
    cases w with
    | nil => rfl
    | cons a b => exact (noEdge _ _ a).elim
  have cap : Nat.card {v : S // J.Reachable u v}≤1 := by
    let f (_ : {v : S // J.Reachable u v}) : Unit := ()
    have inj : Function.Injective f := by
      intro a b _
      apply Subtype.ext
      exact (reach_eq a.val a.prop).symm.trans (reach_eq b.val b.prop)
    have h := Nat.card_le_card_of_injective f inj
    simpa using h
  exact cap.trans (by rw [witness_size m p]; omega)

theorem split_exact (m : ℕ) (p : 0<m) : splitNum m=m+2 := by
  let T := witness m
  let U : Finset (V m) := univ \ T
  have complement : univ \ U=T := by ext x; simp [U]
  have sum := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ,order m p,witness_size m p] at sum
  change U.card+(2*m-1)=3*m+1 at sum
  have uc : U.card=m+2 := by omega
  let A : Set ℕ := {k | ∃ S : Finset (V m),S.card=k ∧ WellSplit (univ \ S)}
  have w : m+2∈A := ⟨U,uc,complement.symm ▸ witness_splits m p⟩
  apply le_antisymm (Nat.sInf_le w)
  obtain ⟨D,ds,ok⟩ := Nat.sInf_mem (show A.Nonempty from ⟨m+2,w⟩)
  have e := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ,order m p] at e
  have h := split_requires_small p (univ \ D) ok
  change D.card=splitNum m at ds
  change m+2≤splitNum m
  omega

def averageDegree (m : ℕ) : ℚ := (∑ v : V m,(G m).degree v : ℕ) / (Fintype.card (V m) : ℕ)

theorem normalized1839_counter : (G 8).Connected ∧ CographDistances.Cograph (G 8) ∧
    (∀ v,Even ((G 8).degree v)) ∧ splitNum 8=10 ∧ averageDegree 8=222/25 ∧
    ¬(splitNum 8 : ℚ)≤averageDegree 8 := by
  have sp := split_exact 8 (by decide)
  have av : averageDegree 8=222/25 := by
    rw [averageDegree,degree_sum (by decide),order 8 (by decide)]
    norm_num
  refine ⟨connected 8,cograph 8,eulerian (by decide) (by decide),sp,av,?_⟩
  rw [sp,av]
  norm_num

theorem threshold (m : ℕ) (p : 0<m) :
    averageDegree m < (splitNum m : ℚ) ↔ 5≤m := by
  rw [split_exact m p,averageDegree,degree_sum p,order m p]
  rw [div_lt_iff₀ (by positivity : (0:ℚ)<(3*m+1:ℕ))]
  have h : 2≤2*m*m+12*m := by omega
  push_cast [Nat.cast_sub h]
  constructor
  · intro bad
    by_contra! e
    have bounds : (1:ℚ)≤m ∧ (m:ℚ)≤4 := by
      exact ⟨by exact_mod_cast (show 1≤m by omega),by exact_mod_cast (show m≤4 by omega)⟩
    have fact := mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ)≤m-1 by linarith)
      (show (m:ℚ)-4≤0 by linarith)
    nlinarith
  · intro e
    have cap : (5:ℚ)≤m := by exact_mod_cast e
    have fact := mul_pos (show (0:ℚ)<m-1 by linarith) (show (0:ℚ)<m-4 by linarith)
    nlinarith

theorem nineteen_vertex_counter : (G 6).Connected ∧ CographDistances.Cograph (G 6) ∧
    (∀ v,Even ((G 6).degree v)) ∧ splitNum 6=8 ∧ averageDegree 6=142/19 ∧
    ¬(splitNum 6 : ℚ)≤averageDegree 6 := by
  have sp := split_exact 6 (by decide)
  have av : averageDegree 6=142/19 := by
    rw [averageDegree,degree_sum (by decide),order 6 (by decide)]
    norm_num
  exact ⟨connected 6,cograph 6,eulerian (by decide) (by decide),sp,av,
    not_le.mpr ((threshold 6 (by decide)).mpr (by decide))⟩

#print axioms threshold
#print axioms nineteen_vertex_counter

theorem average_cap (m : ℕ) (p : 0<m) : averageDegree m≤(2*(m:ℚ)+12)/3 := by
  rw [averageDegree,degree_sum p,order m p]
  apply (div_le_iff₀ (by positivity : (0:ℚ)<(3*m+1:ℕ))).mpr
  have bound : 2≤2*m*m+12*m := by omega
  push_cast [Nat.cast_sub bound]
  have nonneg : (0:ℚ)≤m := Nat.cast_nonneg _
  nlinarith

theorem no_affine_slope_below_three_halves (a b k : ℕ) (sl : 2*a<3*b) :
    ∃ m, 0<m ∧ Even m ∧ (a:ℚ)*averageDegree m+k < (b:ℚ)*splitNum m := by
  let m := 2*(12*a+3*k+1)
  have p : 0<m := by dsimp [m]; omega
  refine ⟨m,p,⟨12*a+3*k+1,by dsimp [m]; omega⟩,?_⟩
  rw [split_exact m p]
  push_cast
  have Q : (m:ℚ)=2*(12*(a:ℚ)+3*(k:ℚ)+1) := by dsimp [m]; push_cast; ring
  have diff := Nat.mul_le_mul_right m (show 2*a+1≤3*b by omega)
  have diff' : (2*(a:ℚ)+1)*(m:ℚ)≤3*(b:ℚ)*(m:ℚ) := by exact_mod_cast diff
  have up := mul_le_mul_of_nonneg_left (average_cap m p) (Nat.cast_nonneg a : (0:ℚ)≤a)
  have nn : (0:ℚ)≤b := Nat.cast_nonneg b
  nlinarith

#print axioms no_affine_slope_below_three_halves
#print axioms split_exact
#print axioms normalized1839_counter
end CographSplitJoin
