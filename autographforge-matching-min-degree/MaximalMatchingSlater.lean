import MaximalMatchingPSD

namespace MaximumMatchingAugment.MaximalMatchingSlater
open SimpleGraph Finset MatchingTotal
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Equivalently, the least k such that the k largest degrees sum to at least n-k. -/
noncomputable def slater : ℕ :=
  sInf {k | ∃ S : Finset V,S.card=k ∧ Fintype.card V≤k+∑ v∈S,G.degree v}

private def touch (p : Finset V) (x : V) : Finset V := p.filter (G.Adj x)

private theorem neighborhood_count {M : Family V} (m : MaxMatching (edges G) M)
    {x : V} (unmatched : x∉used M) :
    G.degree x=∑ p∈M,(touch G p x).card := by
  classical
  have E : G.neighborFinset x=M.biUnion (fun p=>touch G p x) := by
    ext y
    constructor
    · intro hy
      have e := (G.mem_neighborFinset x y).mp hy
      have em : ({x,y}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨x,y,e,rfl⟩
      obtain ⟨p,hp,hit⟩ := m.2.2 _ em
      obtain ⟨z,z₁,z₂⟩ := not_disjoint_iff.mp hit
      rcases (show z=x ∨ z=y by simpa using z₁) with rfl|rfl
      · exact (unmatched (mem_used.mpr ⟨p,hp,z₂⟩)).elim
      · exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨z₂,e⟩⟩
    · intro hy
      obtain ⟨p,_,h⟩ := mem_biUnion.mp hy
      exact (G.mem_neighborFinset x y).mpr (mem_filter.mp h).2
  rw [←card_neighborFinset_eq_degree,E]
  apply card_biUnion
  intro p hp q hq pq
  exact (m.2.1 _ hp _ hq pq).mono (filter_subset _ _) (filter_subset _ _)

private theorem local_budget {M : Family V} (m : MaxMatching (edges G) M)
    {p : Finset V} (hp : p∈M) {z : V} (large : ∀ a∈p,G.degree a≤G.degree z) :
    (∑ x∈(univ\used M),(touch G p x).card)+2≤2*G.degree z := by
  classical
  obtain ⟨a,b,ab,rfl⟩ := (edge_iff' G _).mp (m.1 hp)
  let U := (univ:Finset V)\used M
  let A := U.filter (fun x=>G.Adj x a)
  let B := U.filter (fun x=>G.Adj x b)
  have noA : b∉A := fun hh=>(mem_sdiff.mp (mem_filter.mp hh).1).2
    (mem_used.mpr ⟨_,hp,by simp⟩)
  have noB : a∉B := fun hh=>(mem_sdiff.mp (mem_filter.mp hh).1).2
    (mem_used.mpr ⟨_,hp,by simp⟩)
  have subsA : insert b A⊆G.neighborFinset a := by
    intro x h
    rcases mem_insert.mp h with rfl|h
    · exact (G.mem_neighborFinset _ _).mpr ab
    · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.symm
  have subsB : insert a B⊆G.neighborFinset b := by
    intro x h
    rcases mem_insert.mp h with rfl|h
    · exact (G.mem_neighborFinset _ _).mpr ab.symm
    · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.symm
  have ha := card_le_card subsA
  have hb := card_le_card subsB
  rw [card_insert_of_notMem noA,card_neighborFinset_eq_degree] at ha
  rw [card_insert_of_notMem noB,card_neighborFinset_eq_degree] at hb
  have parts (x : V) : (touch G {a,b} x).card =
      (if G.Adj x a then 1 else 0)+(if G.Adj x b then 1 else 0) := by
    by_cases ea : G.Adj x a <;> by_cases eb : G.Adj x b <;>
      simp [touch,filter_insert,filter_singleton,ea,eb,ab.ne]
  have F : (∑ x∈U,(touch G {a,b} x).card)=A.card+B.card := by
    simp only [parts,sum_add_distrib,sum_boole,Nat.cast_id,A,B]
  change (∑ x∈U,(touch G {a,b} x).card)+2≤_
  rw [F]
  have c := large a (by simp)
  have d := large b (by simp)
  omega

theorem slater_certificate {M : Family V} (m : MaxMatching (edges G) M)
    (degree : ∀ v,2≤G.degree v) :
    ∃ S : Finset V,S.card=M.card ∧ Fintype.card V≤M.card+∑ v∈S,G.degree v := by
  classical
  have ex (p : M) : ∃ v∈p.val,∀ a∈p.val,G.degree a≤G.degree v := by
    obtain ⟨a,b,e,eq⟩ := (edge_iff' G _).mp (m.1 p.2)
    have P : p.val.Nonempty := by rw [eq]; exact ⟨a,by simp⟩
    exact exists_max_image p.val (fun a=>G.degree a) P
  choose v belongs big using ex
  have inj : Function.Injective v := by
    intro a b eq
    by_contra h
    have ne : a.val≠b.val := fun e=>h (Subtype.ext e)
    exact disjoint_left.mp (m.2.1 _ a.2 _ b.2 ne) (belongs a) (eq.symm ▸ belongs b)
  let S : Finset V := univ.image v
  have card : S.card=M.card := by
    rw [show S=univ.image v from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  have sumE : ∑ a∈S,G.degree a = ∑ p : M,G.degree (v p) := by
    unfold S
    rw [sum_image]
    intro a _ b _ eq
    exact inj eq
  let U := (univ:Finset V)\used M
  have S2 : 2*U.card ≤ ∑ x∈U,G.degree x := by
    simpa [Nat.mul_comm] using (sum_le_sum (s:=U) (f:=fun _=>2) (g:=fun a=>G.degree a)
      (fun a _=>degree a))
  have Count : (∑ x∈U,G.degree x)=∑ p : M,∑ x∈U,(touch G p.val x).card := by
    calc
      _ = ∑ x∈U,∑ p∈M,(touch G p x).card := sum_congr rfl
        (fun x hx=>neighborhood_count G m (mem_sdiff.mp hx).2)
      _ = ∑ p∈M,∑ x∈U,(touch G p x).card := sum_comm
      _ = _ := by rw [←sum_attach M (fun p=>∑ x∈U,(touch G p x).card),attach_eq_univ]
  have bigE : (∑ p : M,∑ x∈U,(touch G p.val x).card)+2*M.card ≤
      2*(∑ p : M,G.degree (v p)) := by
    have h := sum_le_sum (s:=univ)
      (f:=fun p : M=>(∑ x∈U,(touch G p.val x).card)+2)
      (g:=fun p : M=>2*G.degree (v p))
      (fun p _=>local_budget G m p.2 (big p))
    rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at h
    simpa [Nat.mul_comm] using h
  have total := card_sdiff_add_card_eq_card (subset_univ (used M))
  rw [MaximalMatchingPSD.maximum_used_card G m.1 m.2.1,card_univ] at total
  change U.card+2*M.card=Fintype.card V at total
  rw [Count] at S2
  refine ⟨S,card,?_⟩
  rw [sumE]
  omega

theorem slater_le_maximal {M : Family V} (m : MaxMatching (edges G) M)
    (degree : ∀ v,2≤G.degree v) : slater G≤M.card := by
  obtain ⟨S,hS,c⟩ := slater_certificate G m degree
  exact Nat.sInf_le ⟨S,hS,c⟩

theorem row5199 {M : Family V} (m : MaxMatching (edges G) M)
    (p : ∀ v,0<G.degree v) (bad : M.card<slater G) : ¬∀ v,Even (G.degree v) := by
  intro evenDeg
  have deg (v : V) : 2≤G.degree v := by
    obtain ⟨g,e⟩ := evenDeg v
    have h := p v
    omega
  exact not_lt_of_ge (slater_le_maximal G m deg) bad

#print axioms slater_certificate
#print axioms slater_le_maximal
#print axioms row5199
end MaximumMatchingAugment.MaximalMatchingSlater
