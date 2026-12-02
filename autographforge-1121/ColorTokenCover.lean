import RainbowClique

/-! Giving each color occurrence its own token removes the singleton
assumption from the clique-cover theorem. -/
namespace RainbowClique
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem set_valued_from_labels {k : ℕ} (hk : 0<k) (upper : ∀ a,G.degree a≤k)
    {f : V→Finset (Fin k)} (hf : DegreeTwoRainbow.Rainbow G f) :
    ∃ T : Finset (Finset V), CliqueCover G T ∧ T.card≤∑ u,(f u).card := by
  classical
  let C := (univ : Finset V).filter fun u=>f u=∅
  let B := (univ : Finset V)\C
  let tok (v : V) := (f v).image (Prod.mk v)
  let A := (univ : Finset V).biUnion tok
  have memA (p : V×Fin k) : p∈A ↔ p.2∈f p.1 := by
    rcases p with ⟨v,j⟩
    constructor
    · intro h
      obtain ⟨a,_,b⟩ := mem_biUnion.mp h
      obtain ⟨i,hi,E⟩ := mem_image.mp b
      cases E
      exact hi
    · intro h
      exact mem_biUnion.mpr ⟨v,mem_univ _,mem_image_of_mem _ h⟩
  have cardA : A.card=∑ v,(f v).card := by
    have H (v w : V) (ne : v≠w) : Disjoint (tok v) (tok w) := by
      rw [Finset.disjoint_left]
      intro p pv pw
      obtain ⟨i,_,I⟩ := mem_image.mp pv
      obtain ⟨j,_,J⟩ := mem_image.mp pw
      exact ne (congrArg Prod.fst (I.trans J.symm))
    unfold A
    rw [card_biUnion (fun x _ y _ e=>H x y e)]
    apply sum_congr rfl
    intro x _
    exact card_image_of_injective _ fun _ _ e=>congrArg Prod.snd e
  let nbr (x : C) := A.filter fun p=>G.Adj x.val p.1
  have degreeTokens (x : C) : k≤(nbr x).card := by
    have E : (nbr x).image Prod.snd=univ := by
      apply eq_univ_of_forall
      intro j
      obtain ⟨y,e,hy⟩ := hf x.val (mem_filter.mp x.prop).2 j
      exact mem_image.mpr ⟨(y,j),mem_filter.mpr ⟨(memA (y,j)).mpr hy,e⟩,rfl⟩
    have P := card_image_le (s:=nbr x) (f:=Prod.snd)
    rw [E,card_univ,Fintype.card_fin] at P
    exact P
  have hall (K : Finset C) : K.card≤(K.biUnion nbr).card := by
    let N := K.biUnion nbr
    let inc (x : C) (b : V×Fin k) : ℕ := if G.Adj x.val b.1 then 1 else 0
    have front (x : C) (hx : x∈K) : k≤∑ b∈N,inc x b := by
      have E : N.filter (fun b=>G.Adj x.val b.1)=nbr x := by
        ext p
        constructor
        · intro h
          obtain ⟨a,_,z⟩ := mem_biUnion.mp (mem_filter.mp h).1
          exact mem_filter.mpr ⟨(mem_filter.mp z).1,(mem_filter.mp h).2⟩
        · intro h
          exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,h⟩,(mem_filter.mp h).2⟩
      change k≤∑ b∈N, if G.Adj x.val b.1 then (1:ℕ) else 0
      rw [←sum_filter,E]
      simpa using degreeTokens x
    have back (b : V×Fin k) : (∑ x∈K,inc x b)≤k := by
      let S := K.filter fun x : C=>G.Adj x.val b.1
      have sub : S.image Subtype.val ⊆ G.neighborFinset b.1 := by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2.symm
      have L := card_le_card sub
      rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree] at L
      change (∑ x∈K,if G.Adj x.val b.1 then (1:ℕ) else 0)≤k
      rw [←sum_filter]
      change (∑ _x∈S,(1:ℕ))≤k
      simpa using L.trans (upper b.1)
    have D : K.card*k≤N.card*k := calc
      _ = ∑ _x∈K,k := by simp
      _ ≤ ∑ x∈K,∑ b∈N,inc x b := sum_le_sum front
      _ = ∑ b∈N,∑ x∈K,inc x b := sum_comm
      _ ≤ ∑ _b∈N,k := sum_le_sum fun b _=>back b
      _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right D hk
  obtain ⟨g,inj,hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  let Y := (univ : Finset C).image fun a=>(g a).1
  let R := B\Y
  have colored (v : R) : ∃ j,j∈f v.val := by
    have b := (mem_sdiff.mp v.prop).1
    have Q : f v.val≠∅ := fun n=>(mem_sdiff.mp b).2 (mem_filter.mpr ⟨mem_univ _,n⟩)
    exact nonempty_iff_ne_empty.mpr Q
  choose pick hpick using colored
  let out : C⊕R→A := Sum.elim (fun a=>⟨g a,(mem_filter.mp (hg a)).1⟩)
    (fun b=>⟨(b.val,pick b),(memA _).mpr (hpick b)⟩)
  have noMeet (c : C) (r : R) : (g c).1 ≠ r.val := by
    intro E
    exact (mem_sdiff.mp r.prop).2 (mem_image.mpr ⟨c,mem_univ _,E⟩)
  have outInj : Function.Injective out := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (inj (congrArg Subtype.val he))
    · exact False.elim (noMeet a b (congrArg (fun c : A=>c.val.1) he))
    · exact False.elim (noMeet b a (congrArg (fun c : A=>c.val.1) he.symm))
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun c : A=>c.val.1) he))
  have card : C.card+R.card≤A.card := by
    have L := Fintype.card_le_of_injective out outInj
    rwa [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at L
  let M := (univ : Finset C).image fun a=>({a.val,(g a).1}:Finset V)
  let J := R.image fun a=>({a}:Finset V)
  have mc : M.card≤C.card := by
    have h : M.card ≤ (univ : Finset C).card := card_image_le
    simpa only [card_univ,Fintype.card_coe] using h
  have jc : J.card≤R.card := card_image_le
  have tc : (M∪J).card≤M.card+J.card := card_union_le _ _
  rw [cardA] at card
  refine ⟨M∪J,⟨?_,?_⟩,by omega⟩
  · intro U uU x hx y hy ne
    rcases mem_union.mp uU with he|he
    · obtain ⟨a,_,rfl⟩ := mem_image.mp he
      have e : G.Adj a.val (g a).1 := (mem_filter.mp (hg a)).2
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact False.elim (ne rfl)
      · exact e
      · exact e.symm
      · exact False.elim (ne rfl)
    · obtain ⟨a,_,rfl⟩ := mem_image.mp he
      simp only [mem_singleton] at hx hy
      exact False.elim (ne (hx.trans hy.symm))
  · intro a
    by_cases ca : a∈C
    · let c : C := ⟨a,ca⟩
      exact ⟨{c.val,(g c).1},mem_union_left _
        (mem_image_of_mem _ (mem_univ c)),mem_insert_self _ _⟩
    · by_cases ay : a∈Y
      · obtain ⟨c,_,rfl⟩ := mem_image.mp ay
        exact ⟨{c.val,(g c).1},mem_union_left _
          (mem_image_of_mem _ (mem_univ c)),mem_insert_of_mem (mem_singleton_self _)⟩
      · have ra : a∈R := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ca⟩,ay⟩
        exact ⟨{a},mem_union_right _ (mem_image_of_mem _ ra),mem_singleton_self _⟩

noncomputable def rainbowNumber (k : ℕ) : ℕ :=
  sInf {n | ∃ f : V→Finset (Fin k),(∑ u,(f u).card)=n ∧ DegreeTwoRainbow.Rainbow G f}

theorem set_valued_clique_cover_le {k : ℕ} (hk : 0<k) (upper : ∀ a,G.degree a≤k) :
    ∃ T : Finset (Finset V), CliqueCover G T ∧ T.card≤rainbowNumber G k := by
  let S : Set ℕ := {n | ∃ f : V→Finset (Fin k),(∑ u,(f u).card)=n ∧
    DegreeTwoRainbow.Rainbow G f}
  let base : V→Finset (Fin k) := fun _=>{⟨0,hk⟩}
  have hw : (∑ u,(base u).card)∈S := ⟨base,rfl,fun _ e=>False.elim (singleton_ne_empty _ e)⟩
  obtain ⟨f,hf,hr⟩ := Nat.sInf_mem (s:=S) ⟨_,hw⟩
  change _=rainbowNumber G k at hf
  rw [←hf]
  exact set_valued_from_labels G hk upper hr

#print axioms set_valued_clique_cover_le
end RainbowClique
