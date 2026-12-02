import InternalBridgeCut

/-! A finite family of internal bridge edges can be divided between the shores. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Marked (A : Finset V) (e : Sym2 V) : Prop :=
  ∃ u v : (A : Set V), (G.induce (A : Set V)).Adj u v ∧
    (G.induce (A : Set V)).IsBridge s(u,v) ∧ s(u.val,v.val)=e

def inside (A : Finset V) (e : Sym2 V) : Prop :=
  ∃ a∈A,∃ b∈A,s(a,b)=e

instance (A : Finset V) (e : Sym2 V) : Decidable (inside A e) := by unfold inside; infer_instance

theorem inside_pair {A : Finset V} {x y : V} : inside A s(x,y) ↔ x∈A ∧ y∈A := by
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    rcases (Sym2.mk_eq_mk_iff (p:=(a,b)) (q:=(x,y))).mp e with e|e
    · cases e; exact ⟨ha,hb⟩
    · have h₁ : a=y := congrArg Prod.fst e
      have h₂ : b=x := congrArg Prod.snd e
      exact ⟨h₂ ▸ hb,h₁ ▸ ha⟩
  · rintro ⟨hx,hy⟩
    exact ⟨x,hx,y,hy,rfl⟩

theorem marked_restrict {A B : Finset V} (sub : B⊆A) {e : Sym2 V}
    (h : Marked G A e) (ii : inside B e) : Marked G B e := by
  obtain ⟨u,v,uv,br,rfl⟩ := h
  obtain ⟨hu,hv⟩ := inside_pair.mp ii
  let u' : (B : Set V) := ⟨u.val,hu⟩
  let v' : (B : Set V) := ⟨v.val,hv⟩
  refine ⟨u',v',uv,?_,rfl⟩
  let up (t : (B : Set V)) : (A : Set V) := ⟨t.val,sub t.prop⟩
  have inj : Function.Injective up := fun x y h=>Subtype.ext (congrArg (fun z : (A : Set V)=>z.val) h)
  let J := (G.induce (B : Set V)).deleteEdges {s(u',v')}
  let H := (G.induce (A : Set V)).deleteEdges {s(u,v)}
  let f : J →g H := {
    toFun := up
    map_rel' := by
      intro a b t
      obtain ⟨ab,ne⟩ := deleteEdges_adj.mp t
      apply deleteEdges_adj.mpr
      refine ⟨ab,?_⟩
      intro hb
      have E : Sym2.map up s(a,b)=Sym2.map up s(u',v') := Set.mem_singleton_iff.mp hb
      have eq : s(a,b)=s(u',v') := Sym2.map.injective inj E
      exact ne (Set.mem_singleton_iff.mpr eq) }
  rw [SimpleGraph.isBridge_iff] at br ⊢
  rintro ⟨w⟩
  exact br ⟨w.map f⟩

theorem other_inside_one_shore {A : Finset V} {u v : V} (S : Cut G A u v)
    {e : Sym2 V} (h : Marked G A e) (ne : e≠s(u,v)) :
    inside S.left e ∨ inside (A\S.left) e := by
  obtain ⟨x,y,xy,_,rfl⟩ := h
  by_cases xB : x.val∈S.left
  · by_cases yB : y.val∈S.left
    · exact Or.inl (inside_pair.mpr ⟨xB,yB⟩)
    · obtain ⟨E,F⟩ := S.uniqueCross x.val xB y.val (mem_sdiff.mpr ⟨y.prop,yB⟩) xy
      exact False.elim (ne (by rw [E,F]))
  · by_cases yB : y.val∈S.left
    · obtain ⟨E,F⟩ := S.uniqueCross y.val yB x.val (mem_sdiff.mpr ⟨x.prop,xB⟩) xy.symm
      exact False.elim (ne (by rw [E,F,Sym2.eq_swap]))
    · exact Or.inr (inside_pair.mpr ⟨mem_sdiff.mpr ⟨x.prop,xB⟩,mem_sdiff.mpr ⟨y.prop,yB⟩⟩)

theorem divide_marked {A : Finset V} {u v : V} (S : Cut G A u v)
    {E : Finset (Sym2 V)} (marks : ∀ e∈E,Marked G A e) (eIn : s(u,v)∈E) :
    ∃ L R : Finset (Sym2 V), L.card+R.card+1=E.card ∧
      (∀ e∈L,Marked G S.left e) ∧ (∀ e∈R,Marked G (A\S.left) e) := by
  let O := E.erase s(u,v)
  let L := O.filter (inside S.left)
  let R := O.filter (fun x=>¬inside S.left x)
  have sizes : L.card+R.card+1=E.card := by
    change (O.filter (inside S.left)).card+(O.filter (fun x=>¬inside S.left x)).card+1=E.card
    rw [Finset.card_filter_add_card_filter_not,card_erase_add_one eIn]
  refine ⟨L,R,sizes,?_,?_⟩
  · intro x t
    have m := mem_filter.mp t
    exact marked_restrict G S.sub (marks x (mem_of_mem_erase m.1)) m.2
  · intro x t
    have m := mem_filter.mp t
    have m0 := marks x (mem_of_mem_erase m.1)
    have ne : x≠s(u,v) := ne_of_mem_erase m.1
    have r := (other_inside_one_shore G S m0 ne).resolve_left m.2
    exact marked_restrict G (fun _ h=>(mem_sdiff.mp h).1) m0 r

#print axioms marked_restrict
#print axioms divide_marked
end CubicAttachment.BridgeWeight
