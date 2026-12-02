import TriameterTwo
import SlaterResidue

/-! Regularity turns small domination weights into dense graph structure. -/
namespace DiameterTwo
open Finset SimpleGraph
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem complete_of_adjacent_all_but_none (deg : ∀ a,Fintype.card V≤G.degree a+1) :
    ∀ a b,a≠b→G.Adj a b := by
  intro a b ab
  by_contra e
  have sub : G.neighborFinset a⊆(univ : Finset V)\{a,b} := by
    intro x h
    have X := (G.mem_neighborFinset a x).mp h
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨X.ne.symm,fun eq=>e (eq ▸ X)⟩
  have B := card_le_card sub
  rw [card_neighborFinset_eq_degree] at B
  have q := card_sdiff_add_card_eq_card (subset_univ ({a,b}:Finset V))
  rw [card_pair ab,card_univ] at q
  have lim := deg a
  omega

private theorem slater_min [Nonempty V] :
    ∃ S : Finset V,S.card=SlaterResidue.slaterNumber G ∧ SlaterResidue.SlaterWitness G S := by
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ SlaterResidue.SlaterWitness G S}
  have hw : SlaterResidue.SlaterWitness G univ := by
    unfold SlaterResidue.SlaterWitness
    calc
      _ = ∑ _v : V,1 := by simp
      _ ≤ _ := sum_le_sum (fun _ _=>by omega)
  exact Nat.sInf_mem (s:=A) ⟨_,univ,rfl,hw⟩

theorem three_times_slater [Nonempty V] (sm : Small G) {d : ℕ}
    (reg : ∀a,G.degree a=d) : CographDistances.triameter G≤3*SlaterResidue.slaterNumber G := by
  obtain ⟨S,sz,P⟩ := slater_min G
  by_cases much : 2≤S.card
  · have tr := tri_le_six G sm
    omega
  · have eq : S.card=1 := by
      by_contra h
      have empty : S=∅ := card_eq_zero.mp (by omega)
      unfold SlaterResidue.SlaterWitness at P
      rw [empty,sum_empty] at P
      have n : 0<Fintype.card V := Fintype.card_pos
      omega
    obtain ⟨a,hs⟩ := card_eq_one.mp eq
    unfold SlaterResidue.SlaterWitness at P
    rw [hs,sum_singleton] at P
    have uniform (x : V) : Fintype.card V≤G.degree x+1 := by rw [reg x,←reg a]; exact P
    have E := complete_le_three G sm (complete_of_adjacent_all_but_none G uniform)
    omega

def Roman (f : V→ℕ) : Prop :=
  (∀ v,f v≤2) ∧ ∀ v,f v=0 → ∃ w,G.Adj w v ∧ f w=2

noncomputable def romanNumber : ℕ :=
  sInf {n | ∃ f : V→ℕ,(∑v,f v)=n ∧ Roman G f}

private theorem min_roman :
    ∃ f : V→ℕ,(∑ v,f v)=romanNumber G ∧ Roman G f := by
  let A : Set ℕ := {n | ∃ f : V→ℕ,(∑v,f v)=n ∧ Roman G f}
  have all : Roman G (fun _=>1) := ⟨fun _=>by change (1:ℕ)≤2; decide,fun _ e=>by simp at e⟩
  exact Nat.sInf_mem (s:=A) ⟨_,_,rfl,all⟩

omit [DecidableRel G.Adj] in
private theorem no_two_pays_order {f : V→ℕ} (h : Roman G f)
    (none : ¬∃ a,f a=2) : Fintype.card V≤∑v,f v := by
  calc
    _ = ∑ _v : V,1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro v _
      by_contra! p
      obtain ⟨w,_,e⟩ := h.2 v (by omega)
      exact none ⟨w,e⟩

theorem roman_small_budget {f : V→ℕ} (h : Roman G f)
    (small : (∑v,f v)≤3) :
    Fintype.card V≤(∑ v,f v) ∨ ∃ a : V,f a=2 ∧ Fintype.card V+1≤G.degree a+(∑v,f v) := by
  classical
  by_cases two : ∃ a,f a=2
  · obtain ⟨a,x⟩ := two
    let N := insert a (G.neighborFinset a)
    let W := (univ : Finset V)\N
    have only (b : V) (b2 : f b=2) : b=a := by
      by_contra q
      have L := sum_le_sum_of_subset (f:=f) (subset_univ ({b,a}:Finset V))
      rw [sum_pair q,x,b2] at L
      omega
    have Wpos (b : V) (bW : b∈W) : 1≤f b := by
      by_contra! p
      obtain ⟨c,cb,c2⟩ := h.2 b (by omega)
      obtain rfl := only c c2
      exact (mem_sdiff.mp bW).2 (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr cb))
    have bounds : 2+W.card≤∑v,f v := by
      have out : a∉W := fun av=>(mem_sdiff.mp av).2 (mem_insert_self _ _)
      have L := sum_le_sum_of_subset (f:=f) (subset_univ (insert a W))
      rw [sum_insert out,x] at L
      have H : W.card≤∑ v∈W,f v := by
        simpa using (sum_le_sum (s:=W) (f:=fun _=>1) Wpos)
      omega
    have c := card_sdiff_add_card_eq_card (subset_univ N)
    rw [card_univ] at c
    have nc : N.card=G.degree a+1 := by
      dsimp only [N]
      rw [card_insert_of_notMem (by simp),card_neighborFinset_eq_degree]
    change W.card+N.card=Fintype.card V at c
    exact Or.inr ⟨a,x,by omega⟩
  · exact Or.inl (no_two_pays_order G h two)

private theorem degree_nonzero [Nontrivial V] (conn : G.Connected) (a : V) : 1≤G.degree a := by
  obtain ⟨b,e⟩ := conn.preconnected.exists_adj_of_nontrivial a
  rw [←card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨b,(G.mem_neighborFinset _ _).mpr e⟩

theorem roman_times_three [Nontrivial V] (conn : G.Connected) (sm : Small G)
    {d : ℕ} (reg : ∀ a,G.degree a=d) :
    2*CographDistances.triameter G≤3*romanNumber G := by
  obtain ⟨f,sz,F⟩ := min_roman G
  by_cases high : 4≤romanNumber G
  · have H := tri_le_six G sm
    omega
  have lo : 2≤romanNumber G := by
    by_cases two : ∃ a,f a=2
    · obtain ⟨x,h⟩ := two
      have B := single_le_sum (f:=f) (fun _ _=>Nat.zero_le _) (mem_univ x)
      omega
    · have h := no_two_pays_order G F two
      have n := Fintype.one_lt_card (α:=V)
      omega
  have budgets := roman_small_budget G F (by omega)
  by_cases W : romanNumber G=2
  · have all (v : V) : Fintype.card V≤G.degree v+1 := by
      rcases budgets with b|⟨a,_,b⟩
      · have d := degree_nonzero G conn v
        omega
      · rw [reg v,←reg a]
        omega
    have tr := complete_le_three G sm (complete_of_adjacent_all_but_none G all)
    omega
  · have all (v : V) : Fintype.card V≤G.degree v+2 := by
      rcases budgets with b|⟨a,_,b⟩
      · have d := degree_nonzero G conn v
        omega
      · rw [reg v,←reg a]
        omega
    have tr := dense_le_four G conn sm all
    omega

theorem normalized_1128 [Nonempty V] (cograph : CographDistances.Cograph G)
    {d : ℕ} (reg : ∀ a,G.degree a=d) :
    CographDistances.triameter G≤3*SlaterResidue.slaterNumber G :=
  three_times_slater G (CographDistances.finite_dist_le_two cograph) reg

theorem normalized_1129 [Nontrivial V] (conn : G.Connected) (cograph : CographDistances.Cograph G)
    {d : ℕ} (reg : ∀ a,G.degree a=d) : 2*CographDistances.triameter G≤3*romanNumber G :=
  roman_times_three G conn (CographDistances.finite_dist_le_two cograph) reg

#print axioms normalized_1128
#print axioms normalized_1129
end DiameterTwo
