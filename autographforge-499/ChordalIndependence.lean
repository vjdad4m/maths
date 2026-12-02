import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat

/-! Any 2-dominating set in a subcubic chordal graph is at least as large as
any independent set. Chordality is expressed by the classical perfect-
elimination-order characterization. This is stronger than normalized row 499. -/
namespace ChordalIndependence
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Chordal : Prop := ∃ r : V → ℕ, Function.Injective r ∧
  ∀ x a b, r x<r a → r x<r b → a≠b → G.Adj x a → G.Adj x b → G.Adj a b

def Neighbors (S : Finset V) (x : V) := S.filter (G.Adj x)
def Independent (S : Finset V) : Prop := ∀ a∈S, ∀ b∈S, ¬G.Adj a b
def TwoDom (S : Finset V) : Prop := ∀ x∉S, 2≤(Neighbors G S x).card

private def supported (J T : Finset V) := J.filter fun j => ∃ t∈T, G.Adj j t

private theorem only_three (hdeg : ∀ x, G.degree x ≤ 3) {x p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : G.Adj x p) (hq : G.Adj x q) (hr : G.Adj x r) {z : V} (hz : G.Adj x z) :
    z=p ∨ z=q ∨ z=r := by
  by_contra! h
  have sub : {z,p,q,r} ⊆ G.neighborFinset x := by
    intro w hw; simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> apply (G.mem_neighborFinset _ _).mpr <;> assumption
  have hc := (card_le_card sub).trans (hdeg x)
  simp [h.1,h.2.1,h.2.2,hpq,hpr,hqr] at hc

private theorem structure_core (hdeg : ∀ x, G.degree x ≤ 3) {J K : Finset V}
    (hd : Disjoint J K)
    (expand : ∀ T : Finset V, T ⊆ K → T.Nonempty → T.card < (supported G J T).card) :
    (∀ a∈K, ∀ b∈K, ∀ c∈K, G.Adj a b → G.Adj a c → b=c) ∧
    (∀ a∈K, ∀ b∈K, G.Adj a b → ∀ u∈J, ∀ v∈J,
      G.Adj u a → G.Adj u b → G.Adj v a → G.Adj v b → u=v) := by
  have neq {j k : V} (hj : j∈J) (hk : k∈K) : j≠k := fun he => disjoint_left.mp hd hj (he ▸ hk)
  constructor
  · intro a ha b hb c hc hab hac
    have hs := expand {a} (singleton_subset_iff.mpr ha) (singleton_nonempty a)
    rw [card_singleton] at hs
    obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hs
    have hv (j : V) (hj : j∈supported G J {a}) : j∈J ∧ G.Adj a j := by
      obtain ⟨hj,z,hz,hjz⟩ := mem_filter.mp hj
      exact ⟨hj,(mem_singleton.mp hz) ▸ hjz.symm⟩
    obtain ⟨hpJ,hap⟩ := hv _ hp
    obtain ⟨hqJ,haq⟩ := hv _ hq
    rcases only_three G hdeg hpq (neq hpJ hb) (neq hqJ hb) hap haq hab hac with he|he|he
    · exact False.elim (neq hpJ hc he.symm)
    · exact False.elim (neq hqJ hc he.symm)
    · exact he.symm
  · intro a ha b hb hab u hu v hv hua hub hva hvb
    by_contra huv
    have sub : supported G J {a,b} ⊆ {u,v} := by
      intro z hz
      obtain ⟨hz,t,ht,hzt⟩ := mem_filter.mp hz
      have solve {m l} (hl : l∈K) (hm : G.Adj m l) (hmu : G.Adj m u) (hmv : G.Adj m v)
          (hmz : G.Adj m z) : z∈({u,v} : Finset V) := by
        rcases only_three G hdeg huv (neq hu hl) (neq hv hl) hmu hmv hm hmz with he|he|he
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr he))
        · exact False.elim (neq hz hl he)
      rcases mem_insert.mp ht with rfl|ht
      · exact solve hb hab hua.symm hva.symm hzt.symm
      · rw [mem_singleton.mp ht] at hzt
        exact solve ha hab.symm hub.symm hvb.symm hzt.symm
    have he := expand {a,b} (insert_subset ha (singleton_subset_iff.mpr hb)) (insert_nonempty ..)
    have hc := card_le_card sub
    simp [hab.ne,huv] at he hc
    omega
private theorem oriented (hdeg : ∀ x, G.degree x ≤ 3) (hch : Chordal G)
    {J K : Finset V} (hd : Disjoint J K) (hi : Independent G J)
    (ht : ∀ j∈J, 2≤(Neighbors G K j).card)
    (expand : ∀ T : Finset V, T ⊆ K → T.Nonempty → T.card < (supported G J T).card) :
    J.card ≤ K.card := by
  classical
  obtain ⟨r,hr,peo⟩ := hch
  obtain ⟨matching,common⟩ := structure_core G hdeg hd expand
  let X (j : V) := K.filter fun a => G.Adj j a ∧ r j<r a
  let Y (a : V) := J.filter fun j => G.Adj a j ∧ r a<r j
  have xSmall (j : V) : (X j).card≤2 := by
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
    obtain ⟨ha,hja,hra⟩ := mem_filter.mp ha
    obtain ⟨hb,hjb,hrb⟩ := mem_filter.mp hb
    obtain ⟨hc,hjc,hrc⟩ := mem_filter.mp hc
    exact hbc (matching a ha b hb c hc (peo j a b hra hrb hab hja hjb) (peo j a c hra hrc hac hja hjc))
  have ySmall (a : V) : (Y a).card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hax,hrx⟩ := mem_filter.mp hx
    obtain ⟨hy,hay,hry⟩ := mem_filter.mp hy
    by_contra hxy
    exact hi x hx y hy (peo a x y hrx hry hxy hax hay)
  let Bad := J.filter fun j => (X j).card=2
  let Dead := K.filter fun a => (Y a).card=0
  have orientPair (j : Bad) : ∃ a∈K, ∃ b∈K, r j.val<r a ∧ r a<r b ∧ G.Adj j a ∧ G.Adj j b ∧ G.Adj a b := by
    obtain ⟨a,ma,b,mb,hab⟩ := one_lt_card.mp (show 1<(X j).card by rw [(mem_filter.mp j.2).2]; decide)
    obtain ⟨ha,hja,hra⟩ := mem_filter.mp ma
    obtain ⟨hb,hjb,hrb⟩ := mem_filter.mp mb
    have e := peo j a b hra hrb hab hja hjb
    rcases lt_or_gt_of_ne (hr.ne hab) with h|h
    · exact ⟨a,ha,b,hb,hra,h,hja,hjb,e⟩
    · exact ⟨b,hb,a,ha,hrb,h,hjb,hja,e.symm⟩
  choose a ha b hb hja hab eja ejb eab using orientPair
  have dead (j : Bad) : a j∈Dead := by
    refine mem_filter.mpr ⟨ha j,card_eq_zero.mpr ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz,haz,hazr⟩ := mem_filter.mp hz
    have hznb : z≠b j := fun he => disjoint_left.mp hd hz (he ▸ hb j)
    have ezb := peo _ _ _ hazr (hab j) hznb haz (eab j)
    have he := common _ (ha j) _ (hb j) (eab j) _ (mem_filter.mp j.2).1 z hz (eja j) (ejb j) haz.symm ezb
    have hj0 := hja j
    rw [← he] at hazr
    omega
  have inj : Function.Injective a := by
    intro j l he
    have ef : b j=b l := matching _ (ha j) _ (hb j) _ (hb l) (eab j) (he ▸ eab l)
    exact Subtype.ext (common _ (ha j) _ (hb j) (eab j) _ (mem_filter.mp j.2).1 _ (mem_filter.mp l.2).1
      (eja j) (ejb j) (he ▸ eja l) (ef ▸ ejb l))
  have matchSize : Bad.card≤Dead.card := by
    let m (j : Bad) : Dead := ⟨a j,dead j⟩
    have him : Function.Injective m := fun _ _ he => inj (congrArg Subtype.val he)
    simpa using Fintype.card_le_of_injective m him
  have tallyX : ∑ j∈J,(X j).card ≤ J.card+Bad.card := by
    calc _ ≤ ∑ j∈J, (1+if (X j).card=2 then 1 else 0) := by
            apply sum_le_sum; intro j _; have := xSmall j; split <;> omega
         _ = _ := by simp [sum_add_distrib,Bad]
  have tallyY : (∑ a∈K,(Y a).card)+Dead.card ≤ K.card := by
    have he : Dead.card = ∑ a∈K, if (Y a).card=0 then 1 else 0 := by simp [Dead]
    rw [he,← sum_add_distrib]
    calc _ ≤ ∑ _a∈K, 1 := by
            apply sum_le_sum; intro a _; have := ySmall a; split <;> omega
         _ = _ := by simp
  have edges : (∑ j∈J,(X j).card) + (∑ a∈K,(Y a).card) = ∑ j∈J,(Neighbors G K j).card := by
    have hx (j : V) : (X j).card = ∑ a∈K, if G.Adj j a ∧ r j<r a then 1 else 0 := by simp [X]
    have hy (a : V) : (Y a).card = ∑ j∈J, if G.Adj a j ∧ r a<r j then 1 else 0 := by simp [Y]
    have hn (j : V) : (Neighbors G K j).card = ∑ a∈K, if G.Adj j a then 1 else 0 := by simp [Neighbors]
    simp_rw [hx,hy,hn]
    rw [sum_comm (s:=K) (t:=J),←sum_add_distrib]
    apply sum_congr rfl; intro j _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro a _
    by_cases h : G.Adj j a
    · have hne := hr.ne h.ne
      rcases lt_or_gt_of_ne hne with hh|hh <;> simp [h,h.symm,hh,not_lt_of_ge hh.le]
    · simp [h,show ¬G.Adj a j from fun he => h he.symm]
  have low : 2*J.card ≤ ∑ j∈J,(Neighbors G K j).card := by
    simpa [Nat.mul_comm] using sum_le_sum ht
  omega

/-- The Hall-type counting inequality for disjoint candidate and support sets. -/
theorem disjoint_budget (hdeg : ∀ x, G.degree x ≤ 3) (hch : Chordal G)
    (J K : Finset V) (hd : Disjoint J K) (hi : Independent G J)
    (ht : ∀ j∈J, 2≤(Neighbors G K j).card) : J.card ≤ K.card := by
  classical
  induction K using Finset.strongInductionOn generalizing J with
  | _ K ih =>
    by_cases h : ∃ T : Finset V, T ⊆ K ∧ T.Nonempty ∧ (supported G J T).card ≤ T.card
    · obtain ⟨T,hTK,hT,hcap⟩ := h
      let R := supported G J T
      have hRJ : R⊆J := filter_subset ..
      have ht' (j : V) (hj : j∈J \ R) : 2≤(Neighbors G (K \ T) j).card := by
        obtain ⟨hj,hnot⟩ := mem_sdiff.mp hj
        have eq : Neighbors G (K \ T) j = Neighbors G K j := by
          ext x
          simp only [Neighbors,mem_filter,mem_sdiff]
          constructor
          · exact fun h => ⟨h.1.1,h.2⟩
          · rintro ⟨hx,he⟩; exact ⟨⟨hx,fun hxt => hnot (mem_filter.mpr ⟨hj,x,hxt,he⟩)⟩,he⟩
        rw [eq]; exact ht j hj
      have hsmall := ih (K \ T) (sdiff_ssubset hTK hT) (J \ R) (hd.mono sdiff_subset sdiff_subset)
        (fun a ha b hb => hi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1) ht'
      have h₁ := card_sdiff_add_card_eq_card hRJ
      have h₂ := card_sdiff_add_card_eq_card hTK
      change R.card≤T.card at hcap
      omega
    · apply oriented G hdeg hch hd hi ht
      intro T hTK hT
      exact lt_of_not_ge (fun he => h ⟨T,hTK,hT,he⟩)

theorem independent_le_twoDom (hdeg : ∀ x, G.degree x ≤ 3) (hch : Chordal G)
    (I D : Finset V) (hi : Independent G I) (hD : TwoDom G D) : I.card ≤ D.card := by
  let J := I \ D
  let K := D \ I
  have hd : Disjoint J K := disjoint_left.mpr fun _ hj hk => (mem_sdiff.mp hj).2 (mem_sdiff.mp hk).1
  have ht (j : V) (hj : j∈J) : 2≤(Neighbors G K j).card := by
    obtain ⟨hjI,hjD⟩ := mem_sdiff.mp hj
    have eq : Neighbors G K j = Neighbors G D j := by
      ext x; simp only [Neighbors,K,mem_filter,mem_sdiff]
      constructor
      · exact fun hx => ⟨hx.1.1,hx.2⟩
      · rintro ⟨hx,he⟩; exact ⟨⟨hx,fun hxI => hi j hjI x hxI he⟩,he⟩
    rw [eq]; exact hD j hjD
  have hj : Independent G J := fun a ha b hb => hi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  have bound := disjoint_budget G hdeg hch J K hd hj ht
  have hI := card_sdiff_add_card_inter I D
  have hDi := card_sdiff_add_card_inter D I
  rw [inter_comm D I] at hDi
  dsimp only [J,K] at bound
  omega

noncomputable def twoDomNumber := sInf {n | ∃ D : Finset V, TwoDom G D ∧ D.card=n}

theorem independence_le_twoDomNumber (hdeg : ∀ x, G.degree x ≤ 3) (hch : Chordal G) :
    G.indepNum ≤ twoDomNumber G := by
  obtain ⟨I,hI⟩ := G.maximumIndepSet_exists
  have hi : Independent G I := by
    intro x hx y hy he
    exact hI.isIndepSet hx hy he.ne he
  have htop : TwoDom G univ := by intro x hx; exact False.elim (hx (mem_univ x))
  obtain ⟨D,hD,he⟩ := Nat.sInf_mem (s:={n | ∃ D : Finset V, TwoDom G D ∧ D.card=n}) ⟨_,univ,htop,rfl⟩
  have bound := independent_le_twoDom G hdeg hch I D hi hD
  rwa [G.maximumIndepSet_card_eq_indepNum I hI,he] at bound

def Rainbow (f : V → Option Bool) : Prop :=
  ∀ x, f x=none → ∀ c, ∃ y, G.Adj x y ∧ f y=some c

def colors (f : V → Option Bool) : Finset V := univ.filter fun x => f x ≠ none

noncomputable def rainbowNumber := sInf {n | ∃ f : V → Option Bool, Rainbow G f ∧ (colors f).card=n}

omit [DecidableEq V] in
theorem twoDom_le_rainbow : twoDomNumber G ≤ rainbowNumber G := by
  have top : Rainbow G (fun _ => some false) := by simp [Rainbow]
  obtain ⟨f,hf,he⟩ := Nat.sInf_mem (s:={n | ∃ f : V → Option Bool, Rainbow G f ∧ (colors f).card=n})
    ⟨_,_,top,rfl⟩
  have hD : TwoDom G (colors f) := by
    intro x hx
    have hnone : f x=none := by simpa [colors] using hx
    obtain ⟨u,hu,hfu⟩ := hf x hnone false
    obtain ⟨v,hv,hfv⟩ := hf x hnone true
    apply one_lt_card.mpr
    refine ⟨u,mem_filter.mpr ⟨?_,hu⟩,v,mem_filter.mpr ⟨?_,hv⟩,?_⟩
    · simp [colors,hfu]
    · simp [colors,hfv]
    · intro huv; rw [huv,hfv] at hfu; contradiction
  exact Nat.sInf_le (s:={n | ∃ D : Finset V, TwoDom G D ∧ D.card=n}) ⟨_,hD,he⟩

theorem normalized_499 (hdeg : ∀ x, G.degree x ≤ 3) (hch : Chordal G) :
    G.indepNum ≤ rainbowNumber G := (independence_le_twoDomNumber G hdeg hch).trans (twoDom_le_rainbow G)

#print axioms independence_le_twoDomNumber
#print axioms normalized_499
end ChordalIndependence
