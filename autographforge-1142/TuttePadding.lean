import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card.Arithmetic

/-! Obtain a large matching by adding an even number of universal vertices and
applying Tutte's theorem. -/
namespace TuttePadding
open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

def padded (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj a b := match a,b with
    | .inl a,.inl b => G.Adj a b
    | .inr a,.inr b => a≠b
    | _,_ => True
  symm := ⟨by rintro (a|a) (b|b) h; exacts [h.symm,trivial,trivial,h.symm]⟩
  loopless := ⟨by rintro (a|a) h; exacts [G.loopless.irrefl a h,h rfl]⟩

abbrev D {X : Type*} (H : SimpleGraph X) (U : Set X) := (⊤ : H.Subgraph).deleteVerts U

def coreCut {k : ℕ} (U : Set (V ⊕ Fin k)) : Set V := Sum.inl ⁻¹' U

def cutIso {k : ℕ} (U : Set (V ⊕ Fin k)) (keep : ∀ i : Fin k, Sum.inr i∈U) :
    (D G (coreCut U)).coe ≃g (D (padded G k) U).coe where
  toEquiv := {
    toFun x := ⟨.inl x.val,⟨by simp,x.prop.2⟩⟩
    invFun y := match y with
      | ⟨.inl x,hy⟩ => ⟨x,⟨by simp,hy.2⟩⟩
      | ⟨.inr i,hy⟩ => False.elim (hy.2 (keep i))
    left_inv x := by rcases x with ⟨x,hx⟩; rfl
    right_inv y := by
      rcases y with ⟨(x|i),hy⟩
      · rfl
      · exact False.elim (hy.2 (keep i)) }
  map_rel_iff' := by
    intro x y
    change (D (padded G k) U).Adj (.inl x.val) (.inl y.val) ↔
      (D G (coreCut U)).Adj x.val y.val
    simp only [Subgraph.deleteVerts_adj,Subgraph.verts_top,Set.mem_univ,true_and,
      Subgraph.top_adj,padded,coreCut,Set.mem_preimage]

private theorem odd_iso {X Y : Type*} {A : SimpleGraph X} {B : SimpleGraph Y} (e : A ≃g B) :
    A.oddComponents.ncard=B.oddComponents.ncard := by
  let f := e.connectedComponentEquiv
  have P (c : A.ConnectedComponent) : c∈A.oddComponents ↔ f c∈B.oddComponents := by
    have q := Nat.card_congr (c.isoEquivSupp e)
    change Odd c.supp.ncard ↔ Odd (f c).supp.ncard
    rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,q]
  exact Nat.card_congr (f.subtypeEquiv P)

private theorem full_cut_card [Fintype V] {k : ℕ} (U : Set (V ⊕ Fin k))
    (keep : ∀ i : Fin k,Sum.inr i∈U) : U.ncard=(coreCut U).ncard+k := by
  let E : U ≃ (coreCut U) ⊕ Fin k :=
    { toFun := fun x => match x with
      | ⟨.inl v,hv⟩ => .inl ⟨v,hv⟩
      | ⟨.inr i,_⟩ => .inr i
      invFun := fun x => match x with
        | .inl v => ⟨.inl v.val,v.prop⟩
        | .inr i => ⟨.inr i,keep i⟩
      left_inv := by rintro ⟨(v|i),h⟩ <;> rfl
      right_inv := by rintro (v|i) <;> rfl }
  have n := Nat.card_congr E
  simpa [Nat.card_sum] using n

theorem left_cut_card [Fintype V] (S : Set V) :
    Nat.card (D G S).verts + S.ncard=Fintype.card V := by
  rw [Subgraph.deleteVerts_verts,Subgraph.verts_top,←Set.compl_eq_univ_sdiff,Nat.card_coe_set_eq]
  have e := Set.ncard_add_ncard_compl S
  simpa [Nat.card_eq_fintype_card,add_comm] using e

private theorem uncut_pad_preconnected {k : ℕ} {U : Set (V ⊕ Fin k)}
    {i : Fin k} (h : Sum.inr i∉U) : (D (padded G k) U).coe.Preconnected := by
  let t : (D (padded G k) U).verts := ⟨.inr i,⟨by simp,h⟩⟩
  have link (x : (D (padded G k) U).verts) : (D (padded G k) U).coe.Reachable x t := by
    by_cases q : x=t
    · rw [q]
    have n : x.val≠t.val := fun e=>q (Subtype.ext e)
    apply Adj.reachable
    change (D (padded G k) U).Adj x.val t.val
    rw [Subgraph.deleteVerts_adj]
    refine ⟨by simp,x.prop.2,by simp,h,?_⟩
    change (padded G k).Adj x.val (.inr i)
    rcases x with ⟨(v|j),hj⟩
    · exact trivial
    · exact fun eq=>n (congrArg Sum.inr eq)
  exact fun a b=>(link a).trans (link b).symm

theorem perfect_extension_scaled [Fintype V] (stronger : Bool) (even : Even (Fintype.card V))
    (deficiency : ∀ S : Set V,(if stronger then 15 else 12)*(D G S).coe.oddComponents.ncard≤
      Fintype.card V+(if stronger then 15 else 12)*S.ncard+2) :
    ∃ M : (padded G (2*((Fintype.card V+2)/(if stronger then 30 else 24)))).Subgraph,M.IsPerfectMatching := by
  classical
  let k := 2*((Fintype.card V+2)/(if stronger then 30 else 24))
  obtain ⟨r,hr⟩ := even
  change ∃ M : (padded G k).Subgraph,M.IsPerfectMatching
  apply tutte.mpr
  intro U
  rw [IsTutteViolator,not_lt]
  by_cases all : ∀ i : Fin k,Sum.inr i∈U
  · rw [←odd_iso (cutIso G U all),full_cut_card U all]
    let S := coreCut U
    change (D G S).coe.oddComponents.ncard≤S.ncard+k
    have count := deficiency S
    have ord := left_cut_card G S
    have parity := odd_ncard_oddComponents ((D G S).coe)
    by_cases q : Odd (D G S).coe.oddComponents.ncard
    · obtain ⟨a,ha⟩ := q
      obtain ⟨b,hb⟩ := parity.mp ⟨a,ha⟩
      dsimp [k]
      cases stronger <;> simp at count ⊢ <;> omega
    · have hq : Even (D G S).coe.oddComponents.ncard := Nat.not_odd_iff_even.mp q
      obtain ⟨a,ha⟩ := hq
      have E : Even (Nat.card (D G S).verts) := Nat.not_odd_iff_even.mp (fun h=>q (parity.mpr h))
      obtain ⟨b,hb⟩ := E
      dsimp [k]
      cases stronger <;> simp at count ⊢ <;> omega
  · push Not at all
    obtain ⟨i,hi⟩ := all
    have pre := uncut_pad_preconnected G hi
    have : Subsingleton (D (padded G k) U).coe.ConnectedComponent := pre.subsingleton_connectedComponent
    have C : (D (padded G k) U).coe.oddComponents.ncard≤1 := by
      rw [←Nat.card_coe_set_eq]
      have h := Nat.card_le_card_of_injective
        (fun _ : (D (padded G k) U).coe.oddComponents => ()) (fun a b _=>Subtype.ext (Subsingleton.elim a.val b.val))
      simpa using h
    by_cases emp : U=∅
    · subst U
      rw [Set.ncard_empty]
      have hsize : Nat.card (D (padded G k) (∅ : Set (V ⊕ Fin k))).verts=Fintype.card V+k := by
        simp [Fintype.card_sum]
      change (D (padded G k) (∅ : Set (V ⊕ Fin k))).coe.oddComponents.ncard ≤ 0
      change (D (padded G k) (∅ : Set (V ⊕ Fin k))).coe.oddComponents.ncard ≤ 1 at C
      by_contra! h
      have he : (D (padded G k) (∅ : Set (V ⊕ Fin k))).coe.oddComponents.ncard=1 := by omega
      obtain ⟨a,ha⟩ := (odd_ncard_oddComponents _).mp (he ▸ (show Odd (1:ℕ) by decide))
      change Nat.card (D (padded G k) (∅ : Set (V ⊕ Fin k))).verts = 2*a+1 at ha
      rw [hsize] at ha
      dsimp [k] at ha
      omega
    · exact C.trans ((Set.ncard_pos U.toFinite).mpr (Set.nonempty_iff_ne_empty.mpr emp))

/-- An even padding budget dominating every Tutte deficiency yields a perfect extension. -/
theorem perfect_extension_of [Fintype V] {k : ℕ}
    (even : Even (Fintype.card V)) (evenPad : Even k)
    (deficiency : ∀ S : Set V,(D G S).coe.oddComponents.ncard≤S.ncard+k) :
    ∃ M : (padded G k).Subgraph,M.IsPerfectMatching := by
  classical
  obtain ⟨r,hr⟩ := even
  apply tutte.mpr
  intro U
  rw [IsTutteViolator,not_lt]
  by_cases all : ∀ i : Fin k,Sum.inr i∈U
  · rw [←odd_iso (cutIso G U all),full_cut_card U all]
    let S := coreCut U
    change (D G S).coe.oddComponents.ncard≤S.ncard+k
    exact deficiency S
  · push Not at all
    obtain ⟨i,hi⟩ := all
    have pre := uncut_pad_preconnected G hi
    have : Subsingleton (D (padded G k) U).coe.ConnectedComponent := pre.subsingleton_connectedComponent
    have C : (D (padded G k) U).coe.oddComponents.ncard≤1 := by
      rw [←Nat.card_coe_set_eq]
      have h := Nat.card_le_card_of_injective
        (fun _ : (D (padded G k) U).coe.oddComponents => ()) (fun a b _=>Subtype.ext (Subsingleton.elim a.val b.val))
      simpa using h
    by_cases emp : U=∅
    · subst U
      rw [Set.ncard_empty]
      have hsize : Nat.card (D (padded G k) (∅ : Set (V ⊕ Fin k))).verts=Fintype.card V+k := by
        simp [Fintype.card_sum]
      change (D (padded G k) (∅ : Set (V ⊕ Fin k))).coe.oddComponents.ncard ≤ 0
      change (D (padded G k) (∅ : Set (V ⊕ Fin k))).coe.oddComponents.ncard ≤ 1 at C
      by_contra! h
      have he : (D (padded G k) (∅ : Set (V ⊕ Fin k))).coe.oddComponents.ncard=1 := by omega
      obtain ⟨a,ha⟩ := (odd_ncard_oddComponents _).mp (he ▸ (show Odd (1:ℕ) by decide))
      change Nat.card (D (padded G k) (∅ : Set (V ⊕ Fin k))).verts = 2*a+1 at ha
      rw [hsize] at ha
      obtain ⟨j,hj⟩ := evenPad
      omega
    · exact C.trans ((Set.ncard_pos U.toFinite).mpr (Set.nonempty_iff_ne_empty.mpr emp))

theorem perfect_extension [Fintype V] (even : Even (Fintype.card V))
    (deficiency : ∀ S : Set V,12*(D G S).coe.oddComponents.ncard≤Fintype.card V+12*S.ncard+2) :
    ∃ M : (padded G (2*((Fintype.card V+2)/24))).Subgraph,M.IsPerfectMatching :=
  perfect_extension_scaled G false even deficiency

#print axioms perfect_extension_scaled
#print axioms perfect_extension
end TuttePadding
