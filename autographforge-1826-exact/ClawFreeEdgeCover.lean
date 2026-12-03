import ClawFreeRemovableEdge
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace ClawFreeEdgeCover
open Finset SimpleGraph ClawFreeRemovableEdge
open scoped Sym2
universe u
variable {V : Type u}
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
open private crossing length_three from ClawFreeRemovableEdge

def Covered (E : Finset (Sym2 V)) : Prop := ∀ v : V,∃ e∈E,v∈e

private theorem liftEdge {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {R : Set V} [Fintype R] [DecidableRel (G.induce R).Adj] {e : Sym2 R}
    (h : e∈(G.induce R).edgeFinset) : Sym2.map Subtype.val e ∈ G.edgeFinset := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [Sym2.map_mk]
    exact G.mem_edgeFinset.mpr ((G.induce R).mem_edgeFinset.mp h)

private theorem mem_map {R : Set V} {v : R} {e : Sym2 R} (h : v∈e) :
    v.val∈Sym2.map Subtype.val e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [Sym2.map_mk,Sym2.mem_iff]
    exact (Sym2.mem_iff.mp h).imp (congrArg Subtype.val) (congrArg Subtype.val)

private theorem remaining_card [Fintype V] {a b : V} (ne : a≠b) :
    ∀ [Fintype (Remaining a b)], Fintype.card (Remaining a b) + 2 = Fintype.card V := by
  classical
  intro _
  rw [Fintype.card_subtype]
  have e : (univ.filter (fun x=>x∈Remaining a b)) = ({a,b}:Finset V)ᶜ := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_compl,mem_insert,mem_singleton,not_or]
    change (x≠a ∧ x≠b) ↔ (¬x=a ∧ ¬x=b)
    rfl
  rw [e,card_compl,card_pair ne]
  have bnd : 2≤Fintype.card V := by
    have h := card_le_univ ({a,b}:Finset V)
    rwa [card_pair ne] at h
  omega

private theorem inherit {G : SimpleGraph V} (cl : ClawFree G) (R : Set V) :
    ClawFree (G.induce R) := by
  intro v a b c va vb vc ab ac bc nab nac nbc
  exact cl v.val a.val b.val c.val va vb vc
    (fun h=>ab (Subtype.ext h)) (fun h=>ac (Subtype.ext h)) (fun h=>bc (Subtype.ext h)) nab nac nbc

private theorem two_base {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (conn : G.Connected) (sz : Fintype.card V=2) :
    ∃ E : Finset (Sym2 V), E⊆G.edgeFinset ∧ Covered E ∧ E.card≤1 := by
  classical
  obtain ⟨a⟩ := conn.nonempty
  have c : ({a}:Finset V).card < (univ : Finset V).card := by simp [sz]
  obtain ⟨b,_,h⟩ := exists_mem_notMem_of_card_lt_card c
  obtain ⟨x,y,xa,yn,xy⟩ := crossing conn (S:=fun v=>v=a) (x:=a) (y:=b)
    rfl (by simpa using h)
  subst x
  have both : ({a,y}:Finset V)=univ := by
    apply eq_univ_of_card
    rw [card_pair (Ne.symm yn),sz]
  refine ⟨{s(a,y)},?_,?_,by simp⟩
  · intro e h
    rw [mem_singleton.mp h]
    exact mem_edgeFinset.mpr xy
  · intro v
    refine ⟨s(a,y),by simp,?_⟩
    apply Sym2.mem_iff.mpr
    have m : v∈({a,y}:Finset V) := both.symm ▸ mem_univ _
    simpa using m

private theorem three_base {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (conn : G.Connected) (sz : Fintype.card V=3) :
    ∃ E : Finset (Sym2 V), E⊆G.edgeFinset ∧ Covered E ∧ E.card≤2 := by
  classical
  obtain ⟨l,hlen,nd,ch⟩ := length_three conn (by omega)
  rcases l with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have tt : t=[] := List.length_eq_zero_iff.mp (by
      simp only [List.length_cons] at hlen; omega)
    subst t
    have ab := (List.isChain_cons_cons.mp ch).1
    have bc := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ch).2).1
    have ac : a≠c := fun h=>(List.nodup_cons.mp nd).1 (by simp [h])
    have all : ({a,b,c}:Finset V)=univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem (by simp [ab.ne,ac]),card_pair bc.ne,sz]
    refine ⟨{s(a,b),s(b,c)},?_,?_,(card_insert_le _ _).trans (by simp)⟩
    · intro e h
      rcases (by simpa using h : e=s(a,b) ∨ e=s(b,c)) with rfl|rfl
      · exact mem_edgeFinset.mpr ab
      · exact mem_edgeFinset.mpr bc
    · intro v
      have m : v∈({a,b,c}:Finset V) := all.symm ▸ mem_univ _
      rcases (by simpa using m : v=a ∨ v=b ∨ v=c) with hh|hh|hh
      · exact ⟨s(a,b),by simp,Sym2.mem_iff.mpr (.inl hh)⟩
      · exact ⟨s(a,b),by simp,Sym2.mem_iff.mpr (.inr hh)⟩
      · exact ⟨s(b,c),by simp,Sym2.mem_iff.mpr (.inr hh)⟩

theorem cover_of_card (n : ℕ) : ∀ {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V=n →
    2≤n → G.Connected → ClawFree G →
    ∃ E : Finset (Sym2 V),E⊆G.edgeFinset ∧ Covered E ∧ E.card≤(n+1)/2 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst G dG hV low con cl
    by_cases e₂ : n=2
    · rw [e₂]
      exact two_base con (hV.trans e₂)
    by_cases e₃ : n=3
    · rw [e₃]
      exact three_base con (hV.trans e₃)
    obtain ⟨a,b,ab,rem⟩ := removable con cl (by omega)
    let R := Remaining a b
    let _ : Fintype R := Fintype.ofFinite R
    let _ : DecidableRel (G.induce R).Adj := fun a b=>dG a.val b.val
    have cnt : Fintype.card R+2=n := (remaining_card ab.ne).trans hV
    obtain ⟨E,hE,cov,sz⟩ := ih (Fintype.card R) (by omega)
      (G.induce R) rfl (by omega) rem (inherit cl R)
    let Lift := E.image (Sym2.map (Subtype.val : R→V))
    refine ⟨insert s(a,b) Lift,?_,?_,?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl|inE
      · exact mem_edgeFinset.mpr ab
      · obtain ⟨ee,em,rfl⟩ := mem_image.mp inE
        exact liftEdge (hE em)
    · intro v
      by_cases va : v=a
      · exact ⟨s(a,b),mem_insert_self _ _,Sym2.mem_iff.mpr (.inl va)⟩
      by_cases vb : v=b
      · exact ⟨s(a,b),mem_insert_self _ _,Sym2.mem_iff.mpr (.inr vb)⟩
      obtain ⟨e,eE,ev⟩ := cov (⟨v,va,vb⟩ : R)
      exact ⟨Sym2.map Subtype.val e,mem_insert_of_mem (mem_image.mpr ⟨e,eE,rfl⟩),mem_map ev⟩
    · have l : Lift.card≤E.card := card_image_le
      have s := card_insert_le s(a,b) Lift
      omega

theorem upper {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : 2≤Fintype.card V) (con : G.Connected) (cl : ClawFree G) :
    ∃ E : Finset (Sym2 V),E⊆G.edgeFinset ∧ Covered E ∧ E.card≤(Fintype.card V+1)/2 :=
  cover_of_card (Fintype.card V) G rfl low con cl

#print axioms upper
end ClawFreeEdgeCover
