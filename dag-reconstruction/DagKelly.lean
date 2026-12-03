import DagArcCount
import Mathlib.Logic.Equiv.Set

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer

namespace DagKelly
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V W : Type} [DecidableEq V] [DecidableEq W]

def Copy (P : Graph m) (G : V→V→Bool) (S : Finset V) : Prop :=
  ∃ e : Fin m ≃ S,∀ i j,P i j=G (e i) (e j)

noncomputable def copies (P : Graph m) (G : V→V→Bool) (S : Finset V) : Finset (Finset V) :=
  @filter _ (Copy P G) (fun _=>Classical.propDecidable _) S.powerset

noncomputable def occurrences (P : Graph m) (G : V→V→Bool) (S : Finset V) : ℕ :=
  (copies P G S).card

theorem mem_copies {P : Graph m} {G : V→V→Bool} {S U : Finset V} :
    U∈copies P G S ↔ U⊆S ∧ Copy P G U := by simp [copies]

theorem copy_card {P : Graph m} {G : V→V→Bool} {S : Finset V} (c : Copy P G S) :
    S.card=m := by
  obtain ⟨e,_⟩ := c
  simpa using (Fintype.card_congr e).symm

theorem copy_transfer {P : Graph m} {G : V→V→Bool} {H : W→W→Bool} {S : Finset V} {T : Finset W}
    (f : FIso G S H T) : Copy P G S ↔ Copy P H T := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e.trans f.val,fun i j=>(h i j).trans (f.property (e i) (e j))⟩
  · rintro ⟨e,h⟩
    refine ⟨e.trans f.val.symm,fun i j=>?_⟩
    have z := f.property (f.val.symm (e i)) (f.val.symm (e j))
    rw [f.val.apply_symm_apply,f.val.apply_symm_apply] at z
    exact (h i j).trans z.symm

noncomputable def complementEquiv [Fintype V] {S T : Finset V} (e : S≃T) :
    {v : V // v∉S}≃{v : V // v∉T} := by
  have bs : Fintype.card {v : V // v∉S}=Fintype.card V-S.card := by
    rw [Fintype.card_subtype_compl]
    simp
  have bt : Fintype.card {v : V // v∉T}=Fintype.card V-T.card := by
    rw [Fintype.card_subtype_compl]
    simp
  have z : S.card=T.card := by simpa using Fintype.card_congr e
  exact Fintype.equivOfCardEq (by rw [bs,bt,z])

noncomputable def extend [Fintype V] {S T : Finset V} (e : S≃T) : Equiv.Perm V :=
  (Equiv.sumCompl (fun v=>v∈S)).symm.trans
    ((Equiv.sumCongr e (complementEquiv e)).trans (Equiv.sumCompl (fun v=>v∈T)))

theorem extend_on [Fintype V] {S T : Finset V} (e : S≃T) (v : S) :
    extend e v=(e v : V) := by
  have x : (Equiv.sumCompl (fun v=>v∈S)).symm v=Sum.inl v := by
    apply (Equiv.sumCompl (fun v=>v∈S)).injective
    simp
  simp [extend,x]

theorem map_extend [Fintype V] {S T : Finset V} (e : S≃T) :
    S.map (extend e).toEmbedding=T := by
  ext v
  constructor
  · rintro hv
    obtain ⟨u,hu,hv⟩ := mem_map.mp hv
    have h := extend_on e (⟨u,hu⟩ : S)
    change extend e u=v at hv
    exact hv ▸ h.symm ▸ (e ⟨u,hu⟩).prop
  · intro hv
    let u : S := e.symm ⟨v,hv⟩
    refine mem_map.mpr ⟨u.val,u.prop,?_⟩
    change extend e u=v
    rw [extend_on]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)

private theorem mapped_copy {P : Graph m} {G : V→V→Bool} {H : W→W→Bool}
    {S U : Finset V} (sub : U⊆S) (e : V≃W)
    (h : ∀ a∈S,∀ b∈S,G a b=H (e a) (e b)) :
    Copy P G U ↔ Copy P H (U.map e.toEmbedding) := by
  let iso := Finset.equivMap e.toEmbedding U
  apply copy_transfer ⟨iso,?_⟩
  intro a b
  have n (v : U) : (iso v : W)=e v := rfl
  rw [n,n]
  exact h a (sub a.prop) b (sub b.prop)

theorem mapped_occurrences {P : Graph m} {G : V→V→Bool} {H : W→W→Bool}
    {S : Finset V} (e : V≃W) (h : ∀ a∈S,∀ b∈S,G a b=H (e a) (e b)) :
    occurrences P G S=occurrences P H (S.map e.toEmbedding) := by
  classical
  unfold occurrences
  have go (U : Finset V) : (U.map e.toEmbedding).map e.symm.toEmbedding=U := by
    ext x
    simp
  have back (U : Finset W) : (U.map e.symm.toEmbedding).map e.toEmbedding=U := by
    ext x
    simp
  refine card_bij' (fun U _=>U.map e.toEmbedding) (fun U _=>U.map e.symm.toEmbedding)
    ?_ ?_ (fun U _=>go U) (fun U _=>back U)
  · intro U hu
    obtain ⟨us,uc⟩ := mem_copies.mp hu
    exact mem_copies.mpr ⟨map_subset_map.mpr us,(mapped_copy us e h).mp uc⟩
  · intro U hu
    obtain ⟨ut,uc⟩ := mem_copies.mp hu
    have sub : U.map e.symm.toEmbedding⊆S := by
      have z := map_subset_map (f:=e.symm.toEmbedding).mpr ut
      rwa [go] at z
    refine mem_copies.mpr ⟨sub,(mapped_copy sub e h).mpr ?_⟩
    rwa [back]

theorem iso_occs [Fintype V] {P : Graph m} {G H : V→V→Bool}
    {S T : Finset V} (e : FIso G S H T) :
    occurrences P G S=occurrences P H T := by
  rw [←map_extend e.val]
  apply mapped_occurrences (extend e.val)
  intro a ha b hb
  have aa := extend_on e.val (⟨a,ha⟩ : S)
  have bb := extend_on e.val (⟨b,hb⟩ : S)
  change extend e.val a=_ at aa
  change extend e.val b=_ at bb
  rw [aa,bb]
  exact e.property ⟨a,ha⟩ ⟨b,hb⟩

theorem card_occs [Fintype V] (P : Graph m) (G : V→V→Bool) (p : V) :
    copies P G (univ.erase p)=(copies P G univ).filter (fun U=>p∉U) := by
  ext U
  rw [mem_filter,mem_copies,mem_copies]
  constructor
  · rintro ⟨h,u⟩
    exact ⟨⟨subset_univ _,u⟩,fun v=>(mem_erase.mp (h v)).1 rfl⟩
  · rintro ⟨⟨_,u⟩,z⟩
    exact ⟨fun x hx=>mem_erase.mpr ⟨fun e=>z (e ▸ hx),mem_univ _⟩,u⟩

theorem kelly_identity [Fintype V] (P : Graph m) (G : V→V→Bool) :
    (∑ p : V,occurrences P G (univ.erase p))=(Fintype.card V-m)*occurrences P G univ := by
  unfold occurrences
  simp_rw [card_occs]
  let A := copies P G univ
  have as_sum (p : V) : (A.filter (fun U=>p∉U)).card=∑ U∈A,if p∉U then (1:ℕ) else 0 :=
    (sum_boole (fun U=>p∉U) A).symm
  change (∑ p : V,(A.filter (fun U=>p∉U)).card)=(Fintype.card V-m)*A.card
  simp_rw [as_sum]
  rw [sum_comm]
  have count (U : Finset V) (u : U∈A) : (∑ p : V,if p∉U then (1:ℕ) else 0)=Fintype.card V-m := by
    have sz := copy_card (mem_copies.mp u).2
    have e : (univ : Finset V).filter (fun p=>p∉U)=univ\U := by ext p; simp
    rw [←sum_filter,e,sum_const,Nat.nsmul_eq_mul,mul_one,
      card_sdiff_of_subset (subset_univ _),card_univ,sz]
  rw [sum_congr rfl count,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

theorem kelly {G H : Graph (n+1)} (d : SameDeck G H) {P : Graph m} (small : m≤n) :
    occurrences P G univ=occurrences P H univ := by
  obtain ⟨π,mate⟩ := d
  have eq : (∑ p : Fin (n+1),occurrences P G (univ.erase p))=
      ∑ p : Fin (n+1),occurrences P H (univ.erase p) := by
    calc
      _ = ∑ p : Fin (n+1),occurrences P H (univ.erase (π p)) := by
        apply sum_congr rfl
        intro p _
        obtain ⟨σ,h⟩ := mate p
        exact iso_occs (cardIso σ h)
      _ = _ := Equiv.sum_comp π (fun p=>occurrences P H (univ.erase p))
  rw [kelly_identity,kelly_identity,Fintype.card_fin] at eq
  exact Nat.eq_of_mul_eq_mul_left (by omega) eq

#print axioms kelly
end DagKelly
