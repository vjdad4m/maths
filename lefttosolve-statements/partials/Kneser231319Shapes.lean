import Kneser231319Exceptional

namespace OMA.S_mo_231319
open Finset

private theorem two_card_eq {s : Finset (Fin 8)} {a b : Fin 8}
    (h : s.card = 2) (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : s = {a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff, ha, hb]
  · simp [h,hne]

private theorem two_card_at {s : Finset (Fin 8)} {a : Fin 8}
    (h : s.card = 2) (ha : a ∈ s) : ∃ b ≠ a, s = {a,b} := by
  have hc : (s.erase a).card = 1 := by rw [card_erase_of_mem ha,h]
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (s.erase a).card by omega)
  obtain ⟨hne,hbs⟩ := mem_erase.mp hb
  exact ⟨b,hne,two_card_eq h ha hbs hne.symm⟩

/-- Three distinct, pairwise intersecting pairs form precisely a triangle
or a three-edge star. The parameters are explicitly distinct. -/
theorem three_pairs_shape (P : Finset (Finset (Fin 8))) (hc : P.card = 3)
    (hp : ∀ p ∈ P, p.card = 2)
    (hi : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ Disjoint p q) :
    (∃ x a b : Fin 8, a ≠ x ∧ b ≠ x ∧ a ≠ b ∧
      P = {{x,a},{x,b},{a,b}}) ∨
    (∃ x a b c : Fin 8, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P = {{x,a},{x,b},{x,c}}) := by
  classical
  obtain ⟨A,hA,B,hB,hab⟩ := one_lt_card.mp (show 1 < P.card by omega)
  have hBA : B ∈ P.erase A := mem_erase.mpr ⟨hab.symm,hB⟩
  have hrem : ((P.erase A).erase B).card = 1 := by rw [card_erase_of_mem hBA,card_erase_of_mem hA,hc]
  obtain ⟨C,hC'⟩ := card_pos.mp (show 0 < ((P.erase A).erase B).card by omega)
  obtain ⟨hCB,hC''⟩ := mem_erase.mp hC'
  obtain ⟨hCA,hC⟩ := mem_erase.mp hC''
  have hP : P = {A,B,C} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hA,hB,hC]
    · rw [hc,card_insert_of_notMem (by simp [hab,hCA.symm]),
        card_insert_of_notMem (by simp [hCB.symm]),card_singleton]
  obtain ⟨x,hxA,hxB⟩ := Finset.not_disjoint_iff.mp (hi A hA B hB hab)
  obtain ⟨a,hax,ha⟩ := two_card_at (hp A hA) hxA
  obtain ⟨b,hbx,hb⟩ := two_card_at (hp B hB) hxB
  have hnab : a ≠ b := by
    intro h
    subst b
    exact hab (ha.trans hb.symm)
  by_cases hxC : x ∈ C
  · obtain ⟨c,hcx,hCeq⟩ := two_card_at (hp C hC) hxC
    have hnac : a ≠ c := by
      intro h
      subst c
      exact hCA (hCeq.trans ha.symm)
    have hnbc : b ≠ c := by
      intro h
      subst c
      exact hCB (hCeq.trans hb.symm)
    exact Or.inr ⟨x,a,b,c,hax,hbx,hcx,hnab,hnac,hnbc,by rw [hP,ha,hb,hCeq]⟩
  · obtain ⟨u,hu,huA⟩ := Finset.not_disjoint_iff.mp (hi C hC A hA hCA)
    obtain ⟨v,hv,hvB⟩ := Finset.not_disjoint_iff.mp (hi C hC B hB hCB)
    have hua : u = a := by simpa [ha,show u ≠ x from fun h => hxC (h ▸ hu)] using huA
    have hvb : v = b := by simpa [hb,show v ≠ x from fun h => hxC (h ▸ hv)] using hvB
    have hCeq := two_card_eq (hp C hC) (hua ▸ hu) (hvb ▸ hv) hnab
    exact Or.inl ⟨x,a,b,hax,hbx,hnab,by rw [hP,ha,hb,hCeq]⟩

theorem fiber_three_shape {S : Finset Vertex} (hS : independent S)
    {A : Finset (Fin 8)} (hf : (fiber S A).card = 3) :
    (∃ x a b : Fin 8, a ≠ x ∧ b ≠ x ∧ a ≠ b ∧
      fiber S A = {{x,a},{x,b},{a,b}}) ∨
    (∃ x a b c : Fin 8, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ fiber S A = {{x,a},{x,b},{x,c}}) := by
  refine three_pairs_shape _ hf (fun p hp => (hS.1 _ (mem_fiber.mp hp)).2.1) ?_
  intro p hp q hq ne hd
  have hv : (A,p) ≠ (A,q) := fun h => ne (congrArg Prod.snd h)
  exact hS.2 (mem_fiber.mp hp) (mem_fiber.mp hq) hv (Or.inl ⟨rfl,hd⟩)

#print axioms fiber_three_shape
end OMA.S_mo_231319


namespace OMA.S_mo_231319
open Finset

def relabelVertex (e : Equiv.Perm (Fin 8)) : Vertex ↪ Vertex :=
  (mapEmbedding e.toEmbedding).toEmbedding.prodMap (mapEmbedding e.toEmbedding).toEmbedding

def relabel (e : Equiv.Perm (Fin 8)) (S : Finset Vertex) : Finset Vertex :=
  S.map (relabelVertex e)

theorem relabel_card (e : Equiv.Perm (Fin 8)) (S : Finset Vertex) :
    (relabel e S).card = S.card := card_map _

theorem valid_relabel_iff (e : Equiv.Perm (Fin 8)) (v : Vertex) :
    valid (relabelVertex e v) ↔ valid v := by
  change (_ = _ ∧ _ = _ ∧ Disjoint (v.1.map e.toEmbedding) (v.2.map e.toEmbedding)) ↔ _
  simp [valid,relabelVertex,disjoint_map]

theorem adjacent_relabel_iff (e : Equiv.Perm (Fin 8)) (v w : Vertex) :
    adjacent (relabelVertex e v) (relabelVertex e w) ↔ adjacent v w := by
  change
    (v.1.map e.toEmbedding = w.1.map e.toEmbedding ∧ Disjoint (v.2.map e.toEmbedding) (w.2.map e.toEmbedding)) ∨
    (v.2.map e.toEmbedding = w.2.map e.toEmbedding ∧ Disjoint (v.1.map e.toEmbedding) (w.1.map e.toEmbedding)) ↔ _
  simp [adjacent,disjoint_map]

theorem independent_relabel (e : Equiv.Perm (Fin 8)) {S : Finset Vertex} (hS : independent S) :
    independent (relabel e S) := by
  refine ⟨?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    exact (valid_relabel_iff e a).2 (hS.1 a ha)
  · intro v hv w hw hne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
    exact fun adj => hS.2 ha hb (fun eq => hne (congrArg (relabelVertex e) eq))
      ((adjacent_relabel_iff e a b).1 adj)

theorem fiber_relabel (e : Equiv.Perm (Fin 8)) (S : Finset Vertex) (A : Finset (Fin 8)) :
    fiber (relabel e S) (A.map e.toEmbedding) =
      (fiber S A).map (mapEmbedding e.toEmbedding).toEmbedding := by
  ext p
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_map.mp (mem_fiber.mp h)
    change (a.map e.toEmbedding,b.map e.toEmbedding) = (A.map e.toEmbedding,p) at he
    have hA : a = A := map_inj.mp (congrArg Prod.fst he)
    subst a
    exact mem_map.mpr ⟨b,mem_fiber.mpr hab,congrArg Prod.snd he⟩
  · intro h
    obtain ⟨b,hb,he⟩ := mem_map.mp h
    apply mem_fiber.mpr
    exact mem_map.mpr ⟨(A,b),mem_fiber.mp hb,Prod.ext rfl he⟩

#print axioms independent_relabel
#print axioms fiber_relabel
end OMA.S_mo_231319
