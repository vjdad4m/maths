import DiamondChain

namespace ClawRegularTriameter.DiamondChain
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option autoImplicit false
set_option linter.unnecessarySimpa false
variable {k : ℕ}

noncomputable instance (k : ℕ) : DecidableRel (inside k).Adj := Classical.decRel _
noncomputable instance (k : ℕ) : DecidableRel (outside k).Adj := Classical.decRel _
noncomputable instance (k : ℕ) : DecidableRel (net k).Adj :=
  inferInstanceAs (DecidableRel (inside k ⊔ outside k).Adj)

private theorem from_left (i : Fin (k+1)) (v : Vertex k) :
    (outside k).Adj (leftEnd i) v ↔ v=rightEnd i := by
  constructor
  · rintro ⟨j,h|h⟩
    · have eq := left_inj k h.1; simpa [eq] using h.2
    · exact False.elim (end_sep i j h.1)
  · intro h
    exact ⟨i,Or.inl ⟨rfl,h⟩⟩

private theorem from_right (i : Fin (k+1)) (v : Vertex k) :
    (outside k).Adj (rightEnd i) v ↔ v=leftEnd i := by
  constructor
  · rintro ⟨j,h|h⟩
    · exact False.elim (end_sep j i h.1.symm)
    · have eq := right_inj k h.1; simpa [eq] using h.2
  · intro h
    exact ⟨i,Or.inr ⟨rfl,h⟩⟩

def IsPort (v : Vertex k) : Prop :=
  ∃ i : Fin (k+1),v=leftEnd i ∨ v=rightEnd i

noncomputable instance (v : Vertex k) : Decidable (IsPort v) := Classical.propDecidable _

private theorem port_L (a : T) : IsPort (L a : Vertex k) ↔ a=8 := by
  constructor
  · rintro ⟨i,e|e⟩
    · unfold leftEnd at e
      split at e <;> simpa [L,mid] using e
    · unfold rightEnd at e
      split at e <;> simp [L,R,mid] at e
  · rintro rfl
    exact ⟨0,Or.inl (left_zero k).symm⟩
private theorem port_R (a : T) : IsPort (R a : Vertex k) ↔ a=8 := by
  constructor
  · rintro ⟨i,e|e⟩
    · unfold leftEnd at e
      split at e <;> simp [L,R,mid] at e
    · unfold rightEnd at e
      split at e <;> simpa [R,mid] using e
  · rintro rfl
    exact ⟨Fin.last k,Or.inr (right_last k).symm⟩
private theorem port_mid (i : Fin k) (v : D) : IsPort (mid i v) ↔ v=0 ∨ v=1 := by
  constructor
  · rintro ⟨j,e|e⟩
    · unfold leftEnd at e
      split at e
      · simp [L,mid] at e
      · right
        exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))).2
    · unfold rightEnd at e
      split at e
      · simp [R,mid] at e
      · left
        exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))).2
  · rintro (rfl|rfl)
    · exact ⟨i.castSucc,Or.inr (right_cast i).symm⟩
    · exact ⟨i.succ,Or.inl (left_succ i).symm⟩

theorem inner_degree (p : Vertex k) :
    (inside k).degree p=if IsPort p then 2 else 3 := by
  classical
  rcases p with a|(⟨i,a⟩|a)
  · have N : (inside k).neighborFinset (L a)=(cap.neighborFinset a).image (L (k:=k)) := by
      ext v
      simp only [mem_neighborFinset,mem_image]
      rcases v with v|(⟨j,v⟩|v) <;> simp [inside,inAdj,L,mem_neighborFinset]
    have I : Function.Injective (L (k:=k)) := fun _ _=>Sum.inl.inj
    change (inside k).degree (L a)=if IsPort (L a : Vertex k) then 2 else 3
    rw [←card_neighborFinset_eq_degree,N,card_image_of_injective _ I,card_neighborFinset_eq_degree,cap_degrees]
    simp only [port_L]
  · have N : (inside k).neighborFinset (mid i a)=(diamond.neighborFinset a).image (mid i) := by
      ext v
      simp only [mem_neighborFinset,mem_image]
      rcases v with v|(⟨j,v⟩|v) <;> simp [inside,inAdj,mid,mem_neighborFinset,eq_comm,and_comm]
    have I : Function.Injective (mid i) := fun _ _ e=>congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj e))
    change (inside k).degree (mid i a)=if IsPort (mid i a) then 2 else 3
    rw [←card_neighborFinset_eq_degree,N,card_image_of_injective _ I,card_neighborFinset_eq_degree,diamond_degrees]
    simp only [port_mid]
  · have N : (inside k).neighborFinset (R a)=(cap.neighborFinset a).image (R (k:=k)) := by
      ext v
      simp only [mem_neighborFinset,mem_image]
      rcases v with v|(⟨j,v⟩|v) <;> simp [inside,inAdj,R,mem_neighborFinset]
    have I : Function.Injective (R (k:=k)) := fun _ _ e=>Sum.inr.inj (Sum.inr.inj e)
    change (inside k).degree (R a)=if IsPort (R a : Vertex k) then 2 else 3
    rw [←card_neighborFinset_eq_degree,N,card_image_of_injective _ I,card_neighborFinset_eq_degree,cap_degrees]
    simp only [port_R]

theorem outer_degree (p : Vertex k) :
    (outside k).degree p=if IsPort p then 1 else 0 := by
  classical
  rw [←card_neighborFinset_eq_degree]
  by_cases q : IsPort p
  · rw [if_pos q]
    rcases q with ⟨i,e|e⟩
    · subst p
      have N : (outside k).neighborFinset (leftEnd i)={rightEnd i} := by
        ext v; simp [mem_neighborFinset,from_left]
      simp [N]
    · subst p
      have N : (outside k).neighborFinset (rightEnd i)={leftEnd i} := by
        ext v; simp [mem_neighborFinset,from_right]
      simp [N]
  · rw [if_neg q]
    have N : (outside k).neighborFinset p=∅ := by
      ext v
      simp only [mem_neighborFinset,notMem_empty,iff_false]
      rintro ⟨i,kx|kx⟩
      · exact q ⟨i,Or.inl kx.1⟩
      · exact q ⟨i,Or.inr kx.1⟩
    simp [N]

theorem cubic (p : Vertex k) :
    (net k).degree p=3 := by
  classical
  have dis : Disjoint ((inside k).neighborFinset p) ((outside k).neighborFinset p) := by
    rw [Finset.disjoint_left]
    intro b hb he
    have H := ((inside k).mem_neighborFinset _ _).mp hb
    rcases ((outside k).mem_neighborFinset _ _).mp he with ⟨i,h|h⟩
    · exact in_external_false i (h.1 ▸ h.2 ▸ H)
    · exact in_external_false i (h.2 ▸ h.1 ▸ H.symm)
  change (inside k ⊔ outside k).degree p=3
  rw [←card_neighborFinset_eq_degree,neighborFinset_sup,card_union_of_disjoint dis,
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
  have A := inner_degree p
  have B := outer_degree p
  by_cases E : IsPort p <;> simp only [E,if_true,if_false] at A B <;> omega

theorem neighbor_triangle (v : Vertex k) :
    ∃ a b,(net k).Adj v a ∧ (net k).Adj v b ∧ (net k).Adj a b := by
  rcases v with w|(⟨i,w⟩|w)
  · obtain ⟨a,b,e,f,g⟩ := cap_triangle w
    exact ⟨L a,L b,l_in e,l_in f,l_in g⟩
  · obtain ⟨a,b,e,f,g⟩ := diamond_triangle w
    exact ⟨mid i a,mid i b,d_in i e,d_in i f,d_in i g⟩
  · obtain ⟨a,b,e,f,g⟩ := cap_triangle w
    exact ⟨R a,R b,r_in e,r_in f,r_in g⟩

theorem clawfree (x a b c : Vertex k) (xa : (net k).Adj x a)
    (xb : (net k).Adj x b) (xc : (net k).Adj x c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (net k).Adj a b ∨ (net k).Adj a c ∨ (net k).Adj b c := by
  classical
  have d := cubic x
  have H : ({a,b,c}:Finset (Vertex k)).card=3 := by
    rw [card_insert_of_notMem,card_pair bc]; simp [ab,ac]
  have sub : ({a,b,c}:Finset (Vertex k))⊆(net k).neighborFinset x := by
    intro w h
    simp only [mem_insert,mem_singleton] at h
    simp only [mem_neighborFinset]
    rcases h with rfl|rfl|rfl <;> assumption
  have N := eq_of_subset_of_card_le sub (by rw [H,card_neighborFinset_eq_degree]; exact d.le)
  obtain ⟨u,v,e,f,j⟩ := neighbor_triangle x
  have eU := ((net k).mem_neighborFinset x u).mpr e
  have eV := ((net k).mem_neighborFinset x v).mpr f
  rw [←N] at eU eV
  simp only [mem_insert,mem_singleton] at eU eV
  rcases eU with rfl|rfl|rfl <;> rcases eV with rfl|rfl|rfl
  all_goals first | exact False.elim (j.ne rfl) | exact Or.inl j | exact Or.inl j.symm |
    exact Or.inr (Or.inl j) | exact Or.inr (Or.inl j.symm) | exact Or.inr (Or.inr j) | exact Or.inr (Or.inr j.symm)

#print axioms cubic
#print axioms clawfree
end ClawRegularTriameter.DiamondChain
