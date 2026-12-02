import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-! Exact single-label rainbow domination on a corona, and unbounded
connected K₄-free counterexamples to AutoGraphForge normalized row 1163. -/
namespace RainbowCorona
open Finset SimpleGraph
variable {V : Type*}

def corona (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V × Option (Fin k)) where
  Adj x y := (x.1=y.1 ∧ x.2≠y.2) ∨ (x.2=none ∧ y.2=none ∧ G.Adj x.1 y.1)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm,h.2.symm⟩)
    (fun h => Or.inr ⟨h.2.1,h.1,h.2.2.symm⟩)⟩
  loopless := ⟨fun v => by simp⟩

def Rainbow (G : SimpleGraph V) {k : ℕ} (f : V → Option (Fin k)) : Prop :=
  ∀ x, f x=none → ∀ i, ∃ y, G.Adj x y ∧ f y=some i
def Dominates (G : SimpleGraph V) (D : Finset V) := ∀ v, v∉D → ∃ d∈D, G.Adj v d
variable [Fintype V]
def weight {k : ℕ} (f : V → Option (Fin k)) := (univ.filter fun x => f x≠none).card
noncomputable def rainbowNumber (G : SimpleGraph V) (k : ℕ) :=
  sInf {n | ∃ f : V → Option (Fin k), Rainbow G f ∧ weight f=n}
noncomputable def domNumber (G : SimpleGraph V) :=
  sInf {n | ∃ D : Finset V, Dominates G D ∧ D.card=n}

private theorem dom_attain (G : SimpleGraph V) : ∃ D : Finset V, Dominates G D ∧ D.card=domNumber G :=
  Nat.sInf_mem (s:={n | ∃ D : Finset V, Dominates G D ∧ D.card=n})
    ⟨_,univ,fun v h => (h (mem_univ v)).elim,rfl⟩

/-- A blank vertex needs a colored neighbor outside its own clique of k+1 vertices. -/
private theorem outside (G : SimpleGraph V) (k : ℕ)
    (f : V × Option (Fin k) → Option (Fin (k+1))) (hf : Rainbow (corona G k) f)
    (x : V × Option (Fin k)) (hx : f x=none) :
    ∃ y, (corona G k).Adj x y ∧ f y≠none ∧ y.1≠x.1 := by
  classical
  by_contra! h
  choose v adj cv using hf x hx
  have within (i : Fin (k+1)) : (v i).1=x.1 := h _ (adj i) (by simp [cv])
  have nself (i : Fin (k+1)) : (v i).2≠x.2 := by
    intro eq
    have e := Prod.ext (within i) eq
    exact (adj i).ne e.symm
  let em (i : Fin (k+1)) : ↥((univ : Finset (Option (Fin k))).erase x.2) :=
    ⟨(v i).2,mem_erase.mpr ⟨nself i,mem_univ _⟩⟩
  have inj : Function.Injective em := by
    intro i j hh
    have e := Prod.ext ((within i).trans (within j).symm) (congrArg Subtype.val hh)
    exact Option.some.inj ((cv i).symm.trans ((congrArg f e).trans (cv j)))
  have hcard := Fintype.card_le_of_injective em inj
  simp at hcard

private theorem private_colored (G : SimpleGraph V) (k : ℕ)
    (f : V × Option (Fin k) → Option (Fin (k+1))) (hf : Rainbow (corona G k) f)
    (v : V) (j : Fin k) : f (v,some j)≠none := by
  intro h; obtain ⟨y,hy,_,hne⟩ := outside G k f hf _ h
  rcases hy with he|he
  · exact hne he.1.symm
  · simpa using he.1

private theorem center_dom (G : SimpleGraph V) (k : ℕ)
    (f : V × Option (Fin k) → Option (Fin (k+1))) (hf : Rainbow (corona G k) f) :
    Dominates G (univ.filter fun v => f (v,none)≠none) := by
  intro x hx
  have h : f (x,none)=none := by simpa using hx
  obtain ⟨⟨y,b⟩,hy,hcol,hne⟩ := outside G k f hf _ h
  rcases hy with he|he
  · exact (hne he.1.symm).elim
  · obtain ⟨_,rfl,adj⟩ := he
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,hcol⟩,adj⟩

private theorem weight_exact {k : ℕ} (f : V × Option (Fin k) → Option (Fin (k+1)))
    (hp : ∀ v j, f (v,some j)≠none) :
    weight f=k*Fintype.card V+(univ.filter fun v => f (v,none)≠none).card := by
  classical
  calc weight f = ∑ x, if f x≠none then 1 else 0 := by simp only [weight,sum_boole,Nat.cast_id]
       _ = ∑ v : V, ((if f (v,none)≠none then 1 else 0)+k) := by
         rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro v _
         simp [Fintype.sum_option,hp]
       _ = _ := by simp only [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,card_univ,nsmul_eq_mul]; ac_rfl

/-- At each old vertex, attach a clique of k private vertices. Here the k+1
colors are single labels (not subsets of labels, as in multicolour variants). -/
theorem rainbow_corona (G : SimpleGraph V) (k : ℕ) :
    rainbowNumber (corona G k) (k+1)=k*Fintype.card V+domNumber G := by
  classical
  obtain ⟨D,hD,wD⟩ := dom_attain G
  let f : V × Option (Fin k) → Option (Fin (k+1)) := fun (v,j) => match j with
    | none => if v∈D then some 0 else none
    | some a => some a.succ
  have priv (v : V) (a : Fin k) : f (v,some a)≠none := by simp [f]
  have hf : Rainbow (corona G k) f := by
    rintro ⟨v,j⟩ hv i
    cases j with
    | some a => exact (priv v a hv).elim
    | none =>
      have hn : v∉D := by simpa [f] using hv
      refine Fin.cases ?_ (fun a => ?_) i
      · obtain ⟨d,hd,hadj⟩ := hD v hn
        exact ⟨(d,none),Or.inr ⟨rfl,rfl,hadj⟩,by simp [f,hd]⟩
      · exact ⟨(v,some a),Or.inl ⟨rfl,by simp⟩,rfl⟩
  have wf : weight f=k*Fintype.card V+domNumber G := by
    rw [weight_exact f priv,←wD]
    congr 2
    ext v; simp [f]
  apply le_antisymm
  · exact Nat.sInf_le (s:={n | ∃ f, Rainbow (corona G k) (k:=k+1) f ∧ weight f=n}) ⟨f,hf,wf⟩
  · obtain ⟨g,hg,wg⟩ := Nat.sInf_mem (s:={n | ∃ f, Rainbow (corona G k) (k:=k+1) f ∧ weight f=n}) ⟨_,f,hf,rfl⟩
    change weight g=rainbowNumber (corona G k) (k+1) at wg
    rw [←wg,weight_exact g (private_colored G k g hg)]
    apply Nat.add_le_add_left
    exact Nat.sInf_le (s:={n | ∃ D, Dominates G D ∧ D.card=n}) ⟨_,center_dom G k g hg,rfl⟩

theorem independence_corona (G : SimpleGraph V) (k : ℕ) (hk : 0<k) :
    (corona G k).indepNum=Fintype.card V := by
  classical
  let j : Fin k := ⟨0,hk⟩
  let emb (v : V) : V × Option (Fin k) := (v,some j)
  let S := univ.image emb
  have he : Function.Injective emb := fun _ _ h => congrArg Prod.fst h
  have hi : (corona G k).IsIndepSet (S : Set _) := by
    intro x hx y hy hn hadj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rcases hadj with ha|ha
    · exact ha.2 rfl
    · simpa [emb] using ha.1
  have hl := hi.card_le_indepNum
  rw [show S.card=Fintype.card V by simp [S,card_image_of_injective _ he]] at hl
  obtain ⟨I,hI⟩ := (corona G k).maximumIndepSet_exists
  have inj : Function.Injective (fun x : I => x.val.1) := by
    intro a b eq
    by_contra ne
    have diff : a.val≠b.val := fun h => ne (Subtype.ext h)
    have snd : a.val.2≠b.val.2 := fun h => diff (Prod.ext eq h)
    exact hI.isIndepSet a.property b.property diff (Or.inl ⟨eq,snd⟩)
  have hu := Fintype.card_le_of_injective _ inj
  simpa only [Fintype.card_coe,(corona G k).maximumIndepSet_card_eq_indepNum I hI] using le_antisymm hu (by simpa [(corona G k).maximumIndepSet_card_eq_indepNum I hI] using hl)

theorem dom_leafCorona (G : SimpleGraph V) : domNumber (corona G 1)=Fintype.card V := by
  classical
  let S := (univ : Finset V).image (fun v => (v,(none : Option (Fin 1))))
  have he : Function.Injective (fun v : V => (v,(none : Option (Fin 1)))) := fun _ _ h => congrArg Prod.fst h
  have hS : Dominates (corona G 1) S := by
    rintro ⟨v,j⟩ hn
    cases j with
    | none => exact (hn (mem_image.mpr ⟨v,mem_univ _,rfl⟩)).elim
    | some a => exact ⟨(v,none),mem_image.mpr ⟨v,mem_univ _,rfl⟩,Or.inl ⟨rfl,by simp⟩⟩
  have hu : domNumber (corona G 1)≤S.card := Nat.sInf_le (s:={n | ∃ D, Dominates (corona G 1) D ∧ D.card=n}) ⟨_,hS,rfl⟩
  rw [show S.card=Fintype.card V by simp [S,card_image_of_injective _ he]] at hu
  obtain ⟨D,hD,wD⟩ := dom_attain (corona G 1)
  have proj : (D.image Prod.fst)=univ := by
    apply eq_univ_of_forall; intro v
    let x := (v,some (0 : Fin 1))
    by_cases h : x∈D
    · exact mem_image.mpr ⟨x,h,rfl⟩
    · obtain ⟨d,hd,he⟩ := hD x h
      rcases he with a|a
      · exact mem_image.mpr ⟨d,hd,a.1.symm⟩
      · have : False := by simpa [x] using a.1
        contradiction
  have hl : (D.image Prod.fst).card ≤ D.card := card_image_le
  rw [proj,card_univ,wD] at hl
  exact le_antisymm hu hl

omit [Fintype V] in
theorem connected_corona (G : SimpleGraph V) (k : ℕ) (hG : G.Connected) :
    (corona G k).Connected := by
  let f : G →g corona G k := ⟨fun v => (v,none),fun h => Or.inr ⟨rfl,rfl,h⟩⟩
  have reach (v : V) (j : Option (Fin k)) : (corona G k).Reachable (v,none) (v,j) := by
    cases j with
    | none => exact .rfl
    | some a => exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl,by simp⟩ : (corona G k).Adj (v,none) (v,some a))
  have := hG.nonempty
  refine ⟨?_⟩
  rintro ⟨v,i⟩ ⟨w,j⟩
  exact (reach v i).symm.trans (((hG v w).map f).trans (reach w j))

omit [Fintype V] in
theorem colorable_corona (G : SimpleGraph V) (k : ℕ) (hG : G.Colorable (k+1)) :
    (corona G k).Colorable (k+1) := by
  obtain ⟨c⟩ := hG
  let pos : Option (Fin k) → Fin (k+1) := fun j => j.elim 0 Fin.succ
  have hp : Function.Injective pos := by
    rintro (a|a) (b|b) e <;> simp [pos] at *
    · exact Fin.succ_ne_zero b e.symm
    · exact e
  let f : V × Option (Fin k) → Fin (k+1) := fun (v,j) => Equiv.swap 0 (c v) (pos j)
  refine ⟨Coloring.mk f ?_⟩
  rintro ⟨v,i⟩ ⟨w,j⟩ (⟨he,hne⟩|⟨hi,hj,adj⟩)
  · change v=w at he
    subst w
    exact fun h => hne (hp ((Equiv.swap 0 (c v)).injective h))
  · change i=none at hi
    change j=none at hj
    subst i; subst j
    simpa [f,pos] using c.valid adj

def star (t : ℕ) : SimpleGraph (Fin (t+1)) where
  Adj a b := (a=0 ∧ b≠0) ∨ (b=0 ∧ a≠0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v => by simp⟩

private theorem star_connected (t : ℕ) : (star t).Connected := by
  have r (v : Fin (t+1)) : (star t).Reachable 0 v := by
    by_cases hv : v=0
    · subst v; exact .rfl
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl,hv⟩ : (star t).Adj 0 v)
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

private theorem star_colorable (t : ℕ) : (star t).Colorable 2 := by
  refine ⟨Coloring.mk (fun v => if v=0 then (0 : Fin 2) else 1) ?_⟩
  intro u v h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb]

/-- Start with a star on t+1 vertices, give each vertex one pendant leaf,
and then give every vertex of the resulting graph its private triangle. -/
def witness (t : ℕ) := corona (corona (star t) 1) 2

theorem witness_exact (t : ℕ) : (witness t).Connected ∧ (witness t).CliqueFree 4 ∧
    (witness t).indepNum=2*(t+1) ∧ rainbowNumber (witness t) 3=5*(t+1) := by
  have ht := dom_leafCorona (star t)
  have ha := independence_corona (corona (star t) 1) 2 (by decide)
  have hr := rainbow_corona (corona (star t) 1) 2
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin] at ht ha hr
  refine ⟨connected_corona _ 2 (connected_corona _ 1 (star_connected t)),?_,?_,?_⟩
  · exact (colorable_corona _ 2 (Colorable.mono (by decide : 2≤3) (colorable_corona _ 1 (star_colorable t)))).cliqueFree (by decide)
  · change (corona (corona (star t) 1) 2).indepNum=_
    omega
  · change rainbowNumber (corona (corona (star t) 1) 2) (2+1)=_
    omega

theorem normalized_1163 (t : ℕ) : (witness (t+1)).Connected ∧ (witness (t+1)).CliqueFree 4 ∧
    2*(witness (t+1)).indepNum+1+(t+1)=rainbowNumber (witness (t+1)) 3 := by
  obtain ⟨hc,hk,ha,hr⟩ := witness_exact (t+1)
  exact ⟨hc,hk,by rw [ha,hr]; omega⟩

#print axioms rainbow_corona
#print axioms independence_corona
#print axioms dom_leafCorona
#print axioms witness_exact
#print axioms normalized_1163
end RainbowCorona
