import CographPSD
import DegreeTwoRainbow

/-! A singleton rainbow labeling controls the size of the white components.
A PSD forcing process can start from the colored support. -/
namespace RainbowPSD
open Finset SimpleGraph
open CographPSD
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Rainbow {k : ℕ} (f : V→Finset (Fin k)) := DegreeTwoRainbow.Rainbow G f

noncomputable def singletonNumber (k : ℕ) : ℕ :=
  sInf {n | ∃ f : V→Finset (Fin k),(∑ u,(f u).card)=n ∧ Rainbow G f ∧ ∀ u,(f u).card≤1}

private def WGraph (W : Finset V) : SimpleGraph V where
  Adj a b := a∈W ∧ b∈W ∧ G.Adj a b
  symm := ⟨fun _ _ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h=>G.loopless.irrefl _ h.2.2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem close_white (W : Finset V)
    (uniq : ∀ a∈W,∀ b∈W,∀ c∈W,G.Adj a b→G.Adj a c→b=c)
    {x y : V} (hx : x∈W) (r : (WGraph G W).Reachable x y) :
    y=x ∨ G.Adj x y := by
  have E := ((WGraph G W).reachable_iff_reflTransGen x y).mp r
  clear r
  induction E with
  | refl => exact Or.inl rfl
  | @tail a b _ e ih =>
    rcases ih with rfl|ea
    · exact Or.inr e.2.2
    · exact Or.inl (uniq a e.1 b e.2.1 x hx e.2.2 ea.symm)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem ready_trace (W : Finset V)
    (parent : ∀ x∈W,∃ p∉W,G.Adj p x)
    (uniq : ∀ a∈W,∀ b∈W,∀ c∈W,G.Adj a b→G.Adj a c→b=c)
    (noc : ∀ a∈W,∀ b∈W,∀ p,G.Adj a b→G.Adj p a→¬G.Adj p b) :
    Trace G W := by
  classical
  revert parent uniq noc
  induction n : W.card using Nat.strong_induction_on generalizing W with
  | h n ih =>
    intro cp cu cn
    by_cases non : W.Nonempty
    · obtain ⟨x,hx⟩ := non
      obtain ⟨p,hp,e⟩ := cp x hx
      have valid : CanForce G W p x := by
        refine ⟨hp,hx,e,?_⟩
        intro y hw reach py
        change (WGraph G W).Reachable x y at reach
        rcases close_white G W cu hx reach with rfl|a
        · rfl
        · exact False.elim (cn x hx y hw p a e py)
      apply Trace.step valid
      apply ih (W.erase x).card (by rw [←n]; exact card_erase_lt_of_mem hx) (W.erase x) rfl
      · intro w hw
        obtain ⟨a,ha,e⟩ := cp w (mem_of_mem_erase hw)
        exact ⟨a,fun ht=>ha (mem_of_mem_erase ht),e⟩
      · intro a ha b hb c hc e f
        exact cu a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc) e f
      · intro a ha b hb p e f
        exact cn a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) p e f
    · have h : W=∅ := not_nonempty_iff_eq_empty.mp non
      subst W
      exact .done

omit [DecidableEq V] in
private theorem colored_nbrs {k : ℕ} {f : V→Finset (Fin k)} (hf : Rainbow G f)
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

theorem rainbow_psd_compare {k : ℕ} (pos : 0<k)
    (hyp : (∀ u,G.degree u≤k) ∨
      (DegreeTwoMatching.TriangleFree G ∧ ∀ u,G.degree u≤k+1)) :
    psdNumber G≤ singletonNumber G k := by
  classical
  let S : Set ℕ := {n | ∃ f : V→Finset (Fin k),(∑ u,(f u).card)=n ∧ Rainbow G f ∧ ∀ u,(f u).card≤1}
  let base : V→Finset (Fin k) := fun _=>{⟨0,pos⟩}
  have hw : (∑ u,(base u).card)∈S := ⟨base,rfl,fun _ e=>False.elim (singleton_ne_empty _ e),
    fun _=>by simp [base]⟩
  obtain ⟨f,hf,hr,one⟩ := Nat.sInf_mem (s:=S) ⟨_,hw⟩
  let B := (univ : Finset V).filter fun u=>f u≠∅
  let W := (univ : Finset V)\B
  have w (u : V) : u∈W ↔ f u=∅ := by simp [W,B]
  have C (u : V) (hu : u∈W) : k≤((G.neighborFinset u).filter (·∉W)).card := by
    have h := colored_nbrs G hr one ((w u).mp hu)
    have E : ((G.neighborFinset u).filter (·∉W))=((G.neighborFinset u).filter (fun a=>f a≠∅)) := by
      ext a; simp [w]
    rw [E]
    exact h
  have black : ∀ u∈W,∃ p∉W,G.Adj p u := by
    intro u hu
    obtain ⟨p,e,c⟩ := hr u ((w u).mp hu) ⟨0,pos⟩
    exact ⟨p,fun pw=>notMem_empty _ (((w p).mp pw) ▸ c),e.symm⟩
  have part (u : V) : ((G.neighborFinset u).filter (·∈W)).card+
      ((G.neighborFinset u).filter (·∉W)).card=G.degree u := by
    rw [←card_neighborFinset_eq_degree]
    exact card_filter_add_card_filter_not _
  have small (a : V) (ha : a∈W) : ((G.neighborFinset a).filter (·∈W)).card≤1 := by
    have P := part a
    have U := C a ha
    rcases hyp with h|h
    · have K := h a
      omega
    · have K := h.2 a
      omega
  have unique : ∀ a∈W,∀ b∈W,∀ c∈W,G.Adj a b→G.Adj a c→b=c := by
    intro a ha b hb c hc e f
    by_contra neq
    have sub : ({b,c}:Finset V)⊆(G.neighborFinset a).filter (·∈W) := by
      intro q hq
      rcases mem_insert.mp hq with rfl|hs
      · exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hb⟩
      · obtain rfl := mem_singleton.mp hs
        exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr f,hc⟩
    have N := card_le_card sub
    rw [card_pair neq] at N
    exact (by have p := small a ha; omega : False)
  have noc : ∀ a∈W,∀ b∈W,∀ p,G.Adj a b→G.Adj p a→¬G.Adj p b := by
    intro a ha b hb p ab pa pb
    rcases hyp with h|h
    · have i := part a
      have c := C a ha
      have p := h a
      have q : 0<((G.neighborFinset a).filter (·∈W)).card :=
        card_pos.mpr ⟨b,mem_filter.mpr ⟨(G.mem_neighborFinset a b).mpr ab,hb⟩⟩
      omega
    · exact h.1 p a b pa pb ab
  have tr : Trace G W := ready_trace G W black unique noc
  have size : B.card=∑ u,(f u).card := by
    change ((univ : Finset V).filter fun u=>f u≠∅).card=_
    rw [card_eq_sum_ones,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases e : f u=∅
    · simp [e]
    · have hp : 0 < (f u).card := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      have hd : (f u).card=1 := by have a := one u; omega
      simp [e,hd]
  have U : psdNumber G≤B.card := Nat.sInf_le
    (s:={n | ∃ D : Finset V,D.card=n ∧ Trace G (univ\D)}) ⟨B,rfl,tr⟩
  change _=singletonNumber G k at hf
  rwa [size,hf] at U

theorem normalized_1149 (deg : ∀ u,G.degree u≤3) :
    psdNumber G≤singletonNumber G 3 := rainbow_psd_compare G (by decide) (Or.inl deg)

theorem trianglefree_max_degree_four (tri : DegreeTwoMatching.TriangleFree G)
    (deg : ∀ u,G.degree u≤4) : psdNumber G≤singletonNumber G 3 :=
  rainbow_psd_compare G (by decide) (Or.inr ⟨tri,deg⟩)

#print axioms rainbow_psd_compare
#print axioms normalized_1149
#print axioms trianglefree_max_degree_four
end RainbowPSD
