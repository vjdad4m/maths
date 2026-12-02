import DiamondDegree
import RainbowClique
import Mathlib.Tactic.Ring

/-! Explicit covers and distance certificates for arbitrary chain lengths. -/
namespace ClawRegularTriameter.DiamondChain
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000

def height {k : ℕ} : Vertex k→ℕ
  | .inl a => tHeight a
  | .inr (.inl (i,a)) => 4+3*i.val+dHeight a
  | .inr (.inr a) => 4+3*k+(3-tHeight a)

private theorem cap_step : ∀ a b,cap.Adj a b → tHeight b≤tHeight a+1 := by decide
private theorem d_step : ∀ a b,diamond.Adj a b → dHeight b≤dHeight a+1 := by decide
private theorem reverse_step :
    ∀ a b,cap.Adj a b → 3-tHeight b≤3-tHeight a+1 := by decide

private theorem left_height {k : ℕ} (i : Fin (k+1)) :
    height (leftEnd i)=3*i.val+3 := by
  unfold leftEnd
  split
  · rename_i h
    change tHeight 8=3*i.val+3
    rw [h]; decide
  · rename_i h
    change 4+3*(i.val-1)+dHeight 1=3*i.val+3
    have e : dHeight 1=2 := by decide
    rw [e]; omega

private theorem right_height {k : ℕ} (i : Fin (k+1)) :
    height (rightEnd i)=3*i.val+4 := by
  unfold rightEnd
  split
  · rename_i h
    change 4+3*k+(3-tHeight 8)=3*i.val+4
    have e : tHeight 8=3 := by decide
    rw [h,e]; omega
  · change 4+3*i.val+dHeight 0=3*i.val+4
    have e : dHeight 0=0 := by decide
    rw [e]; omega

theorem height_step {k : ℕ} {a b : Vertex k} (h : (net k).Adj a b) :
    height b≤height a+1 := by
  rcases h with inner|outer
  · change inAdj a b at inner
    rcases a with a|(⟨i,a⟩|a) <;> rcases b with b|(⟨j,b⟩|b)
    all_goals try exact False.elim inner
    · exact cap_step a b inner
    · obtain ⟨rfl,e⟩ := inner
      have B := d_step a b e
      change 4+3*i.val+dHeight b≤4+3*i.val+dHeight a+1
      omega
    · have B := reverse_step a b inner
      change 4+3*k+(3-tHeight b)≤4+3*k+(3-tHeight a)+1
      omega
  · rcases outer with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> rw [left_height,right_height] <;> omega

private theorem walk_bound {k : ℕ} {a b : Vertex k} (p : (net k).Walk a b) :
    height b≤height a+p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have H := height_step e
    simp only [Walk.length_cons]
    omega

theorem far (k : ℕ) : 3*k+7≤(net k).dist (L 1) (R 1) := by
  obtain ⟨p,h⟩ := (conn k).exists_walk_length_eq_dist (L 1) (R 1)
  have E := walk_bound p
  have H : tHeight 1=0 := by decide
  have A : height (L 1 : Vertex k)=0 := H
  have B : height (R 1 : Vertex k)=3*k+7 := by change 4+3*k+(3-tHeight 1)=_; rw [H]; omega
  rw [A,B,h] at E
  omega

theorem triple_lower (k : ℕ) :
    6*k+14≤(net k).dist (L 1) (L 0)+(net k).dist (L 0) (R 1)+(net k).dist (R 1) (L 1) := by
  have t : (net k).dist (L 1) (R 1)≤(net k).dist (L 1) (L 0)+(net k).dist (L 0) (R 1) :=
    (conn k).dist_triangle
  have r : (net k).dist (R 1) (L 1)=(net k).dist (L 1) (R 1) := dist_comm
  have l := far k
  omega

private def E {m : ℕ} (i : Fin m) : Fin (2*m) := ⟨2*i.val,by have := i.isLt; omega⟩
private def O {m : ℕ} (i : Fin m) : Fin (2*m) := ⟨2*i.val+1,by have := i.isLt; omega⟩
private def capLocal : Fin 3→Finset T := ![{0,1,2},{3,4,5},{6,7,8}]
private def capOf (v : T) : Fin 3 := ⟨v.val/3,by have := v.isLt; omega⟩
private theorem capMem : ∀ v : T,v∈capLocal (capOf v) := by decide
private theorem capClique :
    ∀ i : Fin 3,∀ a b : T,a∈capLocal i → b∈capLocal i → a≠b → cap.Adj a b := by decide

private def capSet (k : ℕ) (p : Bool×Fin 3) : Finset (Vertex k) :=
  if p.1 then (capLocal p.2).image R else (capLocal p.2).image L

private def paired {m : ℕ} (i : Fin m) (b : Fin 3) : Finset (Vertex (2*m)) :=
  (![ {mid (E i) 0,mid (E i) 2,mid (E i) 3},
      {mid (E i) 1,mid (O i) 0},
      {mid (O i) 1,mid (O i) 2,mid (O i) 3}]) b

private theorem pair_bridge {m : ℕ} (i : Fin m) : (net (2*m)).Adj (mid (E i) 1) (mid (O i) 0) := by
  have K : (E i).succ=(O i).castSucc := Fin.ext rfl
  have H := out_link (E i).succ
  rw [left_succ,K,right_cast] at H
  exact H

private theorem two_clique {k : ℕ} {a b : Vertex k} (h : (net k).Adj a b) :
    ∀ u∈({a,b}:Finset (Vertex k)),∀ v∈({a,b}:Finset (Vertex k)),u≠v → (net k).Adj u v := by
  intro u hu v hv ne
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  all_goals first | exact h | exact h.symm | exact (ne rfl).elim

private theorem three_clique {k : ℕ} {a b c : Vertex k} (ab : (net k).Adj a b)
    (ac : (net k).Adj a c) (bc : (net k).Adj b c) :
    ∀ u∈({a,b,c}:Finset (Vertex k)),∀ v∈({a,b,c}:Finset (Vertex k)),u≠v → (net k).Adj u v := by
  intro u hu v hv ne
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
  all_goals first | exact ab | exact ac | exact bc | exact ab.symm | exact ac.symm | exact bc.symm |
    exact (ne rfl).elim

private theorem paired_clique {m : ℕ} (i : Fin m) (b : Fin 3) :
    ∀ x∈paired i b,∀ y∈paired i b,x≠y → (net (2*m)).Adj x y := by
  fin_cases b
  · exact three_clique (d_in (E i) (by decide)) (d_in (E i) (by decide)) (d_in (E i) (by decide))
  · exact two_clique (pair_bridge i)
  · exact three_clique (d_in (O i) (by decide)) (d_in (O i) (by decide)) (d_in (O i) (by decide))

private theorem cap_clique {k : ℕ} (p : Bool×Fin 3) :
    ∀ x∈capSet k p,∀ y∈capSet k p,x≠y → (net k).Adj x y := by
  obtain ⟨b,i⟩ := p
  cases b
  · intro x ex y ey no
    obtain ⟨a,ma,rfl⟩ := mem_image.mp (show x∈(capLocal i).image L from ex)
    obtain ⟨b,mb,rfl⟩ := mem_image.mp (show y∈(capLocal i).image L from ey)
    exact l_in (capClique i a b ma mb (fun z=>no (congrArg L z)))
  · intro x ex y ey no
    obtain ⟨a,ma,rfl⟩ := mem_image.mp (show x∈(capLocal i).image R from ex)
    obtain ⟨b,mb,rfl⟩ := mem_image.mp (show y∈(capLocal i).image R from ey)
    exact r_in (capClique i a b ma mb (fun z=>no (congrArg R z)))

def family (m : ℕ) : Finset (Finset (Vertex (2*m))) :=
  ((univ : Finset (Bool×Fin 3)).image (capSet (2*m))) ∪
  ((univ : Finset (Fin m×Fin 3)).image fun p=>paired p.1 p.2)

theorem family_budget (m : ℕ) : (family m).card≤3*m+6 := by
  let A := (univ : Finset (Bool×Fin 3)).image (capSet (2*m))
  let B := (univ : Finset (Fin m×Fin 3)).image fun p=>paired p.1 p.2
  have ca : A.card≤6 := by simpa [A] using (card_image_le (s:=(univ : Finset (Bool×Fin 3))) (f:=capSet (2*m)))
  have cb : B.card≤3*m := by
    simpa [B,Nat.mul_comm] using (card_image_le (s:=(univ : Finset (Fin m×Fin 3)))
      (f:=fun p=>paired p.1 p.2))
  have U := card_union_le A B
  change (A∪B).card≤_
  omega

theorem family_clique_cover (m : ℕ) : RainbowClique.CliqueCover (net (2*m)) (family m) := by
  constructor
  · intro U uU
    rcases mem_union.mp uU with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact cap_clique i
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact paired_clique i.1 i.2
  · rintro (a|(⟨i,a⟩|a))
    · refine ⟨capSet (2*m) (false,capOf a),mem_union_left _
        (mem_image_of_mem _ (mem_univ (false,capOf a))),?_⟩
      exact mem_image_of_mem _ (capMem a)
    · let j : Fin m := ⟨i.val/2,by have := i.isLt; omega⟩
      have which : i=E j ∨ i=O j := by
        by_cases even : i.val%2=0
        · exact Or.inl (Fin.ext (by dsimp [E,j]; omega))
        · exact Or.inr (Fin.ext (by dsimp [O,j]; omega))
      have mark (b : Fin 3) : paired j b∈family m :=
        mem_union_right _ (mem_image_of_mem _ (mem_univ (j,b)))
      rcases which with e|e
      · fin_cases a
        · exact ⟨_,mark 0,by simp [e,paired,mid]⟩
        · exact ⟨_,mark 1,by simp [e,paired,mid]⟩
        · exact ⟨_,mark 0,by simp [e,paired,mid]⟩
        · exact ⟨_,mark 0,by simp [e,paired,mid]⟩
      · fin_cases a
        · exact ⟨_,mark 1,by simp [e,paired,mid]⟩
        · exact ⟨_,mark 2,by simp [e,paired,mid]⟩
        · exact ⟨_,mark 2,by simp [e,paired,mid]⟩
        · exact ⟨_,mark 2,by simp [e,paired,mid]⟩
    · refine ⟨capSet (2*m) (true,capOf a),mem_union_left _
        (mem_image_of_mem _ (mem_univ (true,capOf a))),?_⟩
      exact mem_image_of_mem _ (capMem a)

theorem unbounded_gap (m : ℕ) :
    2*(family m).card+1+6*m+1 ≤
      (net (2*m)).dist (L 1) (L 0)+(net (2*m)).dist (L 0) (R 1)+(net (2*m)).dist (R 1) (L 1) := by
  have U := family_budget m
  have L := triple_lower (2*m)
  omega

theorem no_smaller_constant {p q : ℕ} (h : p<4*q) :
    ∃ m : ℕ,p*(family m).card<q*((net (2*m)).dist (L 1) (L 0)+
      (net (2*m)).dist (L 0) (R 1)+(net (2*m)).dist (R 1) (L 1)) := by
  let m := 6*p+1
  refine ⟨m,?_⟩
  have C := Nat.mul_le_mul_left p (family_budget m)
  have D0 := triple_lower (2*m)
  have D : 12*m+14≤(net (2*m)).dist (L 1) (L 0)+
      (net (2*m)).dist (L 0) (R 1)+(net (2*m)).dist (R 1) (L 1) := by
    omega
  have K := Nat.mul_le_mul_left q D
  have X := Nat.mul_le_mul_right (3*m) (show p+1≤4*q by omega)
  rw [Nat.add_mul,one_mul] at X
  have A : p*(3*m+6)=p*(3*m)+6*p := by ring
  have B : q*(12*m+14)=(4*q)*(3*m)+14*q := by ring
  have E : p*(3*m+6)<q*(12*m+14) := by
    rw [A,B]
    have mpos : 6*p<3*m := by dsimp [m]; omega
    omega
  exact (C.trans_lt E).trans_le K

#print axioms no_smaller_constant
#print axioms family_clique_cover
#print axioms unbounded_gap
end ClawRegularTriameter.DiamondChain
