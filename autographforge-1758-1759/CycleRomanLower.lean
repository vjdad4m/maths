import EulerianSubcubicTriameter


namespace CompleteCycle
open Finset SimpleGraph
open scoped BigOperators

def Roman {V : Type*} (G : SimpleGraph V) (f : V → Fin 3) : Prop :=
  ∀ v,f v=0 → ∃ u,G.Adj v u ∧ f u=2

noncomputable def romanNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ f : V → Fin 3, Roman G f ∧ ∑ v,(f v : ℕ)=n}

theorem roman_degree_two_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cap : ∀ v,G.degree v≤2) :
    2 * Fintype.card V ≤ 3 * romanNumber G := by
  classical
  let sizes := {n | ∃ f : V → Fin 3, Roman G f ∧ ∑ v, (f v : ℕ) = n}
  have feasible : sizes.Nonempty :=
    ⟨_,fun _=>1,fun _ eq=>((by decide : (1:Fin 3)≠0) eq).elim,rfl⟩
  obtain ⟨f,valid,eq⟩ := Nat.sInf_mem feasible
  change (∑ v, (f v).val)=romanNumber G at eq
  let Z := (univ : Finset V).filter (fun v=>f v=0)
  let O := (univ : Finset V).filter (fun v=>f v=1)
  let T := (univ : Finset V).filter (fun v=>f v=2)
  have all (v : V) : f v=0 ∨ f v=1 ∨ f v=2 := by
    have h := (f v).isLt
    have c : (f v).val=0 ∨ (f v).val=1 ∨ (f v).val=2 := by omega
    rcases c with l|l|l
    · exact Or.inl (Fin.ext l)
    · exact Or.inr (Or.inl (Fin.ext l))
    · exact Or.inr (Or.inr (Fin.ext l))
  have zeroCards : Z.card≤2*T.card := by
    calc
      Z.card ≤ (T.biUnion (fun u=>G.neighborFinset u)).card := by
        apply card_le_card
        intro v h
        obtain ⟨u,adj,two⟩ := valid v (mem_filter.mp h).2
        exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,two⟩,(G.mem_neighborFinset u v).mpr adj.symm⟩
      _ ≤ ∑ u∈T,(G.neighborFinset u).card := card_biUnion_le
      _ ≤ ∑ _u∈T,2 := sum_le_sum fun v _=>by simpa using cap v
      _ = 2*T.card := by simp [Nat.mul_comm]
  have weight : (∑ v, (f v).val)=O.card+2*T.card := by
    calc
      _ = ∑ v,((if f v=1 then 1 else 0)+(if f v=2 then 2 else 0) : ℕ) := by
        apply sum_congr rfl
        intro v _
        rcases all v with h|h|h <;> simp [h]
      _ = _ := by
        simp only [sum_add_distrib,←sum_filter]
        simp [O,T,Nat.mul_comm]
  have card : Fintype.card V=Z.card+O.card+T.card := by
    calc
      _ = ∑ _v : V, (1:ℕ) := by simp
      _ = ∑ v,((if f v=0 then 1 else 0)+(if f v=1 then 1 else 0)+(if f v=2 then 1 else 0) : ℕ) := by
        apply sum_congr rfl
        intro v _
        rcases all v with h|h|h <;> simp [h]
      _ = _ := by
        simp only [sum_add_distrib,←sum_filter]
        simp [Z,O,T]
  omega

theorem normalized1832 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (nt : 2≤Fintype.card V) (even : ∀ v,Even (G.degree v))
    (cap : ∀ v,G.degree v≤3) : 2 * triameter G≤3 * romanNumber G := by
  obtain ⟨k,⟨F⟩⟩ := nontrivial_eulerian_subcubic_iso G conn nt even cap
  have deg (v : V) : G.degree v=2 := by
    obtain ⟨x,rfl⟩ := F.surjective v
    rw [F.degree_eq,cycleGraph_degree_three_le]
  rw [triameter_regular_two G conn deg]
  exact roman_degree_two_lower G (fun v=>(deg v).le)

#print axioms normalized1832
end CompleteCycle
