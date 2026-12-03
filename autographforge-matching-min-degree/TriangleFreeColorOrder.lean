import TriangleFreeColorSmall

namespace TriangleFreeColorSmall
open SimpleGraph Finset
set_option linter.unusedSimpArgs false
universe u

private theorem color_extend {V : Type u} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (ind : ∀ a∈S,∀ b∈S,¬G.Adj a b) {k : ℕ}
    (cl : (G.induce {v | v∉S}).Colorable k) : G.Colorable (k+1) := by
  obtain ⟨C⟩ := cl
  let col (a : V) : Fin (k+1) := if ha : a∈S then Fin.last k else (C ⟨a,ha⟩).castSucc
  refine ⟨Coloring.mk col ?_⟩
  intro a b e
  by_cases aS : a∈S <;> by_cases bS : b∈S
  · exact (ind a aS b bS e).elim
  · simpa only [col,dif_pos aS,dif_neg bS] using (Fin.castSucc_ne_last (C ⟨b,bS⟩)).symm
  · simpa only [col,dif_neg aS,dif_pos bS] using Fin.castSucc_ne_last (C ⟨a,aS⟩)
  · intro h
    simp only [col,dif_neg aS,dif_neg bS] at h
    exact C.valid (show (G.induce {v | v∉S}).Adj ⟨a,aS⟩ ⟨b,bS⟩ from e)
      (Fin.castSucc_injective _ h)

private theorem clique_end {V : Type u} [DecidableEq V] (G : SimpleGraph V) {a b c : V}
    (ab : ¬G.Adj a b) (ac : ¬G.Adj a c) (bc : ¬G.Adj b c) :
    ∀ x∈({a,b,c}:Finset V),∀ y∈({a,b,c}:Finset V),¬G.Adj x y := by
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact G.loopless.irrefl _
  · exact ab
  · exact ac
  · exact fun h=>ab h.symm
  · exact G.loopless.irrefl _
  · exact bc
  · exact fun h=>ac h.symm
  · exact fun h=>bc h.symm
  · exact G.loopless.irrefl _

private theorem indep_three {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (nt : NoTriangle G) (small : 6≤Fintype.card V) :
    ∃ S : Finset V,S.card=3 ∧ ∀ a∈S,∀ b∈S,¬G.Adj a b := by
  by_cases high : ∃ v,3≤G.degree v
  · obtain ⟨v,hv⟩ := high
    obtain ⟨S,sub,eq⟩ := exists_subset_card_eq (show 3≤(G.neighborFinset v).card from hv)
    exact ⟨S,eq,fun a ha b hb=>nt v a b ((G.mem_neighborFinset _ _).mp (sub ha))
      ((G.mem_neighborFinset _ _).mp (sub hb))⟩
  have xHas : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨x,_⟩ := xHas
  let U := (univ : Finset V)\insert x (G.neighborFinset x)
  have xc : x∉G.neighborFinset x := by simp
  have le : G.degree x<3 := lt_of_not_ge (fun ge=>high ⟨x,ge⟩)
  have size : 2<U.card := by
    rw [show U=(univ:Finset V)\insert x (G.neighborFinset x) from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,card_insert_of_notMem xc,card_neighborFinset_eq_degree]
    omega
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp size
  have neX (v : V) (h : v∈U) : x≠v ∧ ¬G.Adj x v := by
    have q := (mem_sdiff.mp h).2
    exact ⟨fun e=>q (mem_insert.mpr (Or.inl e.symm)),fun av=>q (mem_insert_of_mem
      ((G.mem_neighborFinset _ _).mpr av))⟩
  have ex (y z : V) (hy : y∈U) (hz : z∈U) (ne : y≠z) (flat : ¬G.Adj y z) :
      ∃ S : Finset V,S.card=3 ∧ ∀ a∈S,∀ b∈S,¬G.Adj a b := by
    refine ⟨{x,y,z},?_,clique_end G (neX y hy).2 (neX z hz).2 flat⟩
    rw [card_insert_of_notMem (by simp [(neX y hy).1,(neX z hz).1]),card_pair ne]
  by_cases eab : G.Adj a b
  · by_cases eac : G.Adj a c
    · exact ex b c hb hc bc (nt a b c eab eac)
    · exact ex a c ha hc ac eac
  · exact ex a b ha hb ab eab

private theorem induce_no_triangle {V : Type u} (G : SimpleGraph V) (nt : NoTriangle G) (A : Set V) :
    NoTriangle (G.induce A) :=
  fun a b c=>nt a.val b.val c.val

theorem color_order_exact_bound (vcount : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Fintype.card V=vcount →
      NoTriangle G → G.Colorable ((vcount+4)/3) := by
  induction vcount using Nat.strong_induction_on with
  | h n ih =>
    intro V fin G card nt
    classical
    by_cases large : 6≤n
    · obtain ⟨S,sc,inS⟩ := indep_three G nt (by omega)
      let H := G.induce {a | a∉S}
      have ec : Fintype.card {a : V // a∉S}=n-3 := by
        rw [Fintype.card_subtype_compl (fun a : V=>a∈S),Fintype.card_coe,card,sc]
      have h := ih (n-3) (by omega) _ H ec (induce_no_triangle G nt _)
      exact (color_extend G S inS h).mono (by omega)
    · by_cases five : n=5
      · have : 0<Fintype.card V := by omega
        have ⟨v⟩ := Fintype.card_pos_iff.mp this
        let S : Finset V := {v}
        have ind : ∀ a∈S,∀ b∈S,¬G.Adj a b := by
          intro a ha b hb
          change a∈({v}:Finset V) at ha
          change b∈({v}:Finset V) at hb
          rw [mem_singleton] at ha hb
          subst a b
          exact G.loopless.irrefl v
        let H := G.induce {a | a∉S}
        have ec : Fintype.card {a : V // a∉S}=4 := by
          rw [Fintype.card_subtype_compl (fun a : V=>a∈S),Fintype.card_coe,card,five]
          simp [S]
        have h := color_small H (induce_no_triangle G nt _) (by change Fintype.card {a : V // a∉S}≤4; exact ec.le)
        exact (color_extend G S ind h).mono (by omega)
      · by_cases tiny : n≤1
        · have e : G=⊥ := by
            apply eq_bot_iff_forall_not_adj.mpr
            intro a b ab
            have m : ({a,b}:Finset V).card≤Fintype.card V := card_le_univ _
            rw [card_pair ab.ne,card] at m
            omega
          exact ((colorable_one_iff.mpr e)).mono (by omega)
        · exact (color_small G nt (by omega)).mono (by omega)

theorem row5261 {V : Type u} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (kc : G.chromaticNumber=(k:ℕ∞)) (h : Fintype.card V+4<3*k) : ¬NoTriangle G := by
  intro nt
  have c := (color_order_exact_bound (Fintype.card V) V G rfl nt).chromaticNumber_le
  rw [kc] at c
  have b : k≤(Fintype.card V+4)/3 := by exact_mod_cast c
  omega

#print axioms color_order_exact_bound
#print axioms row5261
end TriangleFreeColorSmall
