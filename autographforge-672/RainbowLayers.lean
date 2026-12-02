import RainbowPSD
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-! Disjoint greedy independent layers yield singleton rainbow labels. -/
namespace RainbowLayers
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

def Independent (S : Finset V) : Prop := ∀ a∈S,∀ b∈S,¬G.Adj a b

private theorem indep_empty : Independent G ∅ := by simp [Independent]

theorem layer (U : Finset V) :
    ∃ B⊆U, Independent G B ∧ ∀ x∈U,x∉B → ∃ b∈B,G.Adj x b := by
  classical
  let I := U.powerset.filter (Independent G)
  have noempty : I.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),indep_empty G⟩⟩
  obtain ⟨S,hS,max⟩ := Finset.exists_max_image I Finset.card noempty
  have sub := mem_powerset.mp (mem_filter.mp hS).1
  have ind := (mem_filter.mp hS).2
  refine ⟨S,sub,ind,?_⟩
  intro x xu xs
  by_contra! h
  have e : Independent G (insert x S) := by
    intro a ha b hb ab
    rcases mem_insert.mp ha with rfl|aS <;> rcases mem_insert.mp hb with rfl|bS
    · exact ab.ne rfl
    · exact h b bS ab
    · exact h a aS ab.symm
    · exact ind a aS b bS ab
  have t : insert x S∈I := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xu sub),e⟩
  have c := max _ t
  rw [card_insert_of_notMem xs] at c
  omega

theorem layers (k : ℕ) (U : Finset V) :
    ∃ B : Fin k→Finset V,
      (∀ i,B i⊆U ∧ Independent G (B i)) ∧
      (∀ i j,i≠j → Disjoint (B i) (B j)) ∧
      ∀ x∈U,(∀ i,x∉B i) → ∀ i,∃ v∈B i,G.Adj x v := by
  induction k generalizing U with
  | zero =>
    exact ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun _ _ _ i=>Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨A,aU,aI,aD⟩ := layer G U
    obtain ⟨C,cU,cD,cA⟩ := ih (U\A)
    let B : Fin (k+1)→Finset V := Fin.cases A C
    have dA (i : Fin k) : Disjoint A (C i) := by
      rw [Finset.disjoint_left]
      exact fun _ a b=>(mem_sdiff.mp ((cU i).1 b)).2 a
    refine ⟨B,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact ⟨aU,aI⟩
      · exact ⟨(cU j).1.trans sdiff_subset,(cU j).2⟩
    · intro i j
      refine Fin.cases ?_ (fun a=>?_) i
      · refine Fin.cases ?_ (fun b=>?_) j
        · exact fun h=>(h rfl).elim
        · exact fun _=>dA b
      · refine Fin.cases ?_ (fun b=>?_) j
        · exact fun _=>(dA a).symm
        · exact fun ne=>cD a b (fun e=>ne (congrArg Fin.succ e))
    · intro x xU none i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact aD x xU (none 0)
      · exact cA x (mem_sdiff.mpr ⟨xU,none 0⟩) (fun d=>none d.succ) j

noncomputable def independenceNumber : ℕ :=
  sSup {n | ∃ S : Finset V,Independent G S ∧ S.card=n}

private theorem ind_bound {S : Finset V} (h : Independent G S) :
    S.card≤ independenceNumber G := by
  have bounded : BddAbove {n | ∃ S : Finset V,Independent G S ∧ S.card=n} := by
    refine ⟨Fintype.card V,?_⟩
    rintro n ⟨S,ind,rfl⟩
    exact card_le_univ _
  exact le_csSup bounded ⟨S,h,rfl⟩

theorem coloring_by_independence (k : ℕ) :
    ∃ f : V→Finset (Fin k), (∑ x,(f x).card)≤k*independenceNumber G ∧
      DegreeTwoRainbow.Rainbow G f ∧ ∀ x,(f x).card≤1 := by
  classical
  obtain ⟨B,bU,d,dom⟩ := layers G k (univ : Finset V)
  let A := (univ : Finset (Fin k)).biUnion B
  let f (x : V) : Finset (Fin k) := if h : ∃ i,x∈B i then {Classical.choose h} else ∅
  have assigned (x : V) (i : Fin k) (xi : x∈B i) : f x={i} := by
    let h : ∃ i,x∈B i := ⟨i,xi⟩
    have Z : Classical.choose h=i := by
      by_contra neq
      exact Finset.disjoint_left.mp (d _ _ neq) (Classical.choose_spec h) xi
    unfold f
    rw [dif_pos h,Z]
  have light (x : V) : (f x).card≤1 := by
    unfold f; split <;> simp
  have mass : (∑ x,(f x).card)=A.card := by
    rw [card_eq_sum_ones]
    have E : A=(univ : Finset V).filter (fun x=>∃ i,x∈B i) := by ext x; simp [A,mem_biUnion]
    rw [E,sum_filter]
    apply sum_congr rfl
    intro a _
    unfold f
    split <;> simp [*]
  have (i : Fin k) (_ : i∈(univ : Finset (Fin k))) : (B i).card≤ independenceNumber G :=
    ind_bound G (bU i).2
  have co : A.card≤k*independenceNumber G := by
    simpa using card_biUnion_le_card_mul univ B (independenceNumber G) this
  refine ⟨f,mass ▸ co,?_,light⟩
  intro x hx i
  have none (j : Fin k) : x∉B j := by
    intro h
    exact singleton_ne_empty j ((assigned x j h).symm.trans hx)
  obtain ⟨q,hq,e⟩ := dom x (mem_univ _) none i
  exact ⟨q,e,by rw [assigned q i hq]; exact mem_singleton_self _⟩

theorem singleton_le (k : ℕ) : RainbowPSD.singletonNumber G k≤k*independenceNumber G := by
  obtain ⟨f,b,h,p⟩ := coloring_by_independence G k
  exact (Nat.sInf_le (show (∑ x,(f x).card) ∈
    {n | ∃ f : V→Finset (Fin k),(∑ u,(f u).card)=n ∧ DegreeTwoRainbow.Rainbow G f ∧
      ∀ u,(f u).card≤1} from ⟨f,rfl,h,p⟩)).trans b

#print axioms singleton_le
end RainbowLayers
