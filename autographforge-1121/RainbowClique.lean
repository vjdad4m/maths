import RainbowPSD
import Mathlib.Combinatorics.Hall.Finite

/-! Hall pairs all uncolored vertices with different colored neighbors. -/
namespace RainbowClique
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bounded_neighbor_injection {d : ℕ} (hd : 0<d) (upper : ∀ a,G.degree a≤d)
    (C : Finset V) (lower : ∀ x∈C,d≤G.degree x) : ∃ f : C→V, Function.Injective f ∧ ∀ x, G.Adj x.val (f x) := by
  classical
  let nbr (x : C) := G.neighborFinset x.val
  have hall (K : Finset C) : K.card≤(K.biUnion nbr).card := by
    let B := K.biUnion nbr
    let inc (a : C) (b : V) : ℕ := if G.Adj a.val b then 1 else 0
    have front (a : C) (ha : a∈K) : d≤(∑ b∈B,inc a b) := by
      have e : B.filter (G.Adj a.val) = nbr a := by
        ext b
        rw [mem_filter,G.mem_neighborFinset]
        exact ⟨And.right,fun h => ⟨mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr h⟩,h⟩⟩
      change d≤(∑ b∈B, if G.Adj a.val b then (1:ℕ) else 0)
      rw [← sum_filter,e,sum_const]
      simpa [nbr,card_neighborFinset_eq_degree] using lower a.val a.prop
    have back (b : V) : (∑ a∈K,inc a b)≤d := by
      let S := K.filter (fun a : C=>G.Adj a.val b)
      have e : S.image Subtype.val ⊆ G.neighborFinset b := by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact (G.mem_neighborFinset _ _).mpr ((mem_filter.mp hx).2.symm)
      have lc := card_le_card e
      rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree] at lc
      change (∑ a∈K, if G.Adj a.val b then (1:ℕ) else 0)≤d
      rw [← sum_filter]
      change (∑ _a∈S, (1:ℕ))≤d
      simpa [sum_const] using lc.trans (upper b)
    have H : K.card*d ≤ B.card*d := calc
      _ = ∑ _a∈K,d := by simp
      _ ≤ ∑ a∈K,∑ b∈B,inc a b := sum_le_sum front
      _ = ∑ b∈B,∑ a∈K,inc a b := sum_comm
      _ ≤ ∑ _b∈B,d := sum_le_sum fun b _=>back b
      _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right H hd
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  exact ⟨f,inj,fun x=>(G.mem_neighborFinset _ _).mp (hf x)⟩

def CliqueCover (T : Finset (Finset V)) : Prop :=
  (∀ U∈T,∀ a∈U,∀ b∈U,a≠b → G.Adj a b) ∧ ∀ a,∃ U∈T,a∈U

omit [DecidableEq V] in
private theorem color_neighbors {k : ℕ} {f : V→Finset (Fin k)} (hf : DegreeTwoRainbow.Rainbow G f)
    (one : ∀ u,(f u).card≤1) {x : V} (hx : f x=∅) :
    k≤((G.neighborFinset x).filter (fun u=>f u≠∅)).card := by
  classical
  let Q := (G.neighborFinset x).filter (fun u=>f u≠∅)
  have E : Q.biUnion f=univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨u,adj,c⟩ := hf x hx i
    have non : f u≠∅ := fun h=>by rw [h] at c; exact notMem_empty _ c
    exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨(G.mem_neighborFinset x u).mpr adj,non⟩,c⟩
  have C := card_biUnion_le_card_mul Q f 1 (fun u _=>one u)
  rw [E,card_univ,Fintype.card_fin,Nat.mul_one] at C
  exact C

theorem from_labels {k : ℕ} (hk : 0<k) (upper : ∀ a,G.degree a≤k)
    {f : V→Finset (Fin k)} (hf : DegreeTwoRainbow.Rainbow G f)
    (one : ∀ u,(f u).card≤1) :
    ∃ T : Finset (Finset V), CliqueCover G T ∧ T.card≤∑ u,(f u).card := by
  classical
  let C := (univ : Finset V).filter fun u=>f u=∅
  let B := (univ : Finset V) \ C
  have lower (u : V) (hu : u∈C) : k≤G.degree u := by
    have H := color_neighbors G hf one (mem_filter.mp hu).2
    exact H.trans ((card_le_card (filter_subset _ _)).trans_eq (card_neighborFinset_eq_degree G u))
  have onlyColor {u v : V} (hu : u∈C) (e : G.Adj u v) : v∈B := by
    have p := color_neighbors G hf one (mem_filter.mp hu).2
    have q := upper u
    rw [←card_neighborFinset_eq_degree] at q
    have E : (G.neighborFinset u).filter (fun z=>f z≠∅)=G.neighborFinset u :=
      eq_of_subset_of_card_le (filter_subset _ _) (q.trans p)
    have h := (G.mem_neighborFinset u v).mpr e
    rw [←E] at h
    exact mem_sdiff.mpr ⟨mem_univ _,fun hv=>(mem_filter.mp h).2 (mem_filter.mp hv).2⟩
  obtain ⟨g,inj,hg⟩ := bounded_neighbor_injection G hk upper C lower
  let Y := (univ : Finset C).image g
  have YB : Y⊆B := by
    intro a ha
    obtain ⟨c,_,rfl⟩ := mem_image.mp ha
    exact onlyColor c.prop (hg c)
  have cy : Y.card=C.card := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  let R := B \ Y
  let M := (univ : Finset C).image (fun a=>({a.val,g a}:Finset V))
  let N := R.image (fun a=>({a}:Finset V))
  have cardR : R.card+C.card=B.card := by
    have h := card_sdiff_add_card_eq_card YB
    simpa [R,cy] using h
  have mc : M.card≤C.card := by
    have h : M.card ≤ (univ : Finset C).card := card_image_le
    simpa only [card_univ,Fintype.card_coe] using h
  have nc : N.card≤R.card := card_image_le
  have ec : (M∪N).card≤M.card+N.card := card_union_le _ _
  have bc : B.card≤∑ u,(f u).card := by
    have E : B=(univ : Finset V).filter (fun u=>f u≠∅) := by ext a; simp [B,C]
    rw [E,card_filter]
    apply sum_le_sum
    intro u _
    by_cases h : f u=∅
    · simp [h]
    · have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      simpa [h] using hp
  refine ⟨M∪N,⟨?_,?_⟩,by omega⟩
  · intro U uU x hx y hy ne
    rcases mem_union.mp uU with he|he
    · obtain ⟨a,_,rfl⟩ := mem_image.mp he
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact False.elim (ne rfl)
      · exact hg a
      · exact (hg a).symm
      · exact False.elim (ne rfl)
    · obtain ⟨a,_,rfl⟩ := mem_image.mp he
      simp only [mem_singleton] at hx hy
      exact False.elim (ne (hx.trans hy.symm))
  · intro a
    by_cases ca : a∈C
    · let c : C := ⟨a,ca⟩
      exact ⟨{c.val,g c},mem_union_left _
        (mem_image_of_mem _ (mem_univ c)),mem_insert_self _ _⟩
    · by_cases ay : a∈Y
      · obtain ⟨c,_,rfl⟩ := mem_image.mp ay
        exact ⟨{c.val,g c},mem_union_left _
          (mem_image_of_mem _ (mem_univ c)),mem_insert_of_mem (mem_singleton_self _)⟩
      · have ra : a∈R := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ca⟩,ay⟩
        exact ⟨{a},mem_union_right _ (mem_image_of_mem _ ra),mem_singleton_self _⟩

theorem vertex_clique_cover_le {k : ℕ} (hk : 0<k) (upper : ∀ a,G.degree a≤k) :
    ∃ T : Finset (Finset V), CliqueCover G T ∧ T.card≤RainbowPSD.singletonNumber G k := by
  classical
  let S : Set ℕ := {n | ∃ f : V→Finset (Fin k),(∑ u,(f u).card)=n ∧
    DegreeTwoRainbow.Rainbow G f ∧ ∀ u,(f u).card≤1}
  let base : V→Finset (Fin k) := fun _=>{⟨0,hk⟩}
  have hw : (∑ u,(base u).card)∈S := ⟨base,rfl,fun _ e=>False.elim (singleton_ne_empty _ e),
    fun _=>by simp [base]⟩
  obtain ⟨f,hf,hr,one⟩ := Nat.sInf_mem (s:=S) ⟨_,hw⟩
  change _=RainbowPSD.singletonNumber G k at hf
  rw [←hf]
  exact from_labels G hk upper hr one

theorem normalized_1121 (upper : ∀ a,G.degree a≤3) :
    ∃ T : Finset (Finset V), CliqueCover G T ∧ T.card≤RainbowPSD.singletonNumber G 3 :=
  vertex_clique_cover_le G (by decide) upper

#print axioms normalized_1121
end RainbowClique
