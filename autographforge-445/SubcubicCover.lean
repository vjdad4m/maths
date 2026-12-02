import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-! A maximum matching and an independent set together occupy at least
two thirds of the order of every subcubic graph (sizes are added).
This is the packing lemma used in the normalized 445 proof. -/
namespace SubcubicCover
open Finset
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*) := Finset (Finset V)
def Matching (M : Family V) : Prop := ∀ p∈M, ∀ q∈M, p≠q → Disjoint p q
def used (M : Family V) := M.biUnion id
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
def edges : Family V := G.edgeFinset.image Sym2.toFinset
theorem edge_iff (e : Finset V) : e∈edges G ↔ ∃ x y, G.Adj x y ∧ e={x,y} := by
  constructor
  · intro he; obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,G.mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,ha,rfl⟩
    exact mem_image.mpr ⟨s(x,y),G.mem_edgeFinset.mpr ha,Sym2.toFinset_mk_eq⟩
theorem pair_card {e : Finset V} (he : e∈edges G) : e.card=2 := by
  obtain ⟨x,y,h,rfl⟩ := (edge_iff G _).mp he
  simp [h.ne]

def Independent (S : Finset V) := ∀ a∈S, ∀ b∈S, ¬G.Adj a b

omit [Fintype V] in
private theorem matching_insert {M : Family V} {e : Finset V} (hm : Matching M)
    (h : ∀ q∈M, Disjoint e q) : Matching (insert e M) := by
  intro p hp q hq hpq
  by_cases ep : p=e
  · subst p; exact h q ((mem_insert.mp hq).resolve_left hpq.symm)
  · have pm := (mem_insert.mp hp).resolve_left ep
    by_cases eq : q=e
    · subst q; exact (h p pm).symm
    · exact hm p pm q ((mem_insert.mp hq).resolve_left eq) hpq

omit [Fintype V] in
private theorem disjoint_pair {x y : V} {q : Finset V} (hx : x∉q) (hy : y∉q) :
    Disjoint ({x,y}:Finset V) q := by
  apply disjoint_left.mpr
  intro z hz hq
  rcases (by simpa using hz : z=x ∨ z=y) with rfl|rfl <;> contradiction

omit [Fintype V] in
private theorem fresh {M : Family V} {v : V} (h : v∉used M) {q : Finset V} (hq : q∈M) : v∉q :=
  fun hv => h (mem_biUnion.mpr ⟨q,hq,hv⟩)

private theorem maximum_matching :
    ∃ M : Family V, M⊆edges G ∧ Matching M ∧ ∀ T : Family V, T⊆edges G → Matching T → T.card≤M.card := by
  classical
  let L := (edges G).powerset.filter Matching
  obtain ⟨M,hm,hmax⟩ := exists_max_image L Finset.card (show L.Nonempty from ⟨∅,by simp [L,Matching]⟩)
  obtain ⟨hsub,hM⟩ := mem_filter.mp hm
  exact ⟨M,mem_powerset.mp hsub,hM,fun T hs ht => hmax T (mem_filter.mpr ⟨mem_powerset.mpr hs,ht⟩)⟩

private theorem free_indep {M : Family V} (hME : M⊆edges G) (hm : Matching M)
    (hmax : ∀ T : Family V, T⊆edges G → Matching T → T.card≤M.card) :
    Independent G (univ \ used M) := by
  intro a ha b hb he
  have fa := (mem_sdiff.mp ha).2
  have fb := (mem_sdiff.mp hb).2
  let e : Finset V := {a,b}
  have ee : e∈edges G := (edge_iff G _).mpr ⟨a,b,he,rfl⟩
  have d (q : Finset V) (hq : q∈M) : Disjoint e q := disjoint_pair (fresh fa hq) (fresh fb hq)
  have heM : e∉M := fun h => fresh fa h (mem_insert_self ..)
  have h := hmax (insert e M) (insert_subset ee hME) (matching_insert hm d)
  rw [card_insert_of_notMem heM] at h; omega

/-- Two distinct free endpoints cannot extend either end of a matched
edge: exchanging one edge for two would increase cardinality. -/
private theorem short_aug {M : Family V} (hME : M⊆edges G) (hm : Matching M)
    (hmax : ∀ T : Family V, T⊆edges G → Matching T → T.card≤M.card)
    {a b u v : V} (hab : a≠b) (huv : u≠v) (he : {a,b}∈M) (fu : u∉used M) (fv : v∉used M)
    (au : G.Adj a u) (bv : G.Adj b v) : False := by
  let e : Finset V := {a,b}
  let l : Finset V := {a,u}
  let r : Finset V := {b,v}
  have ae : a∈e := mem_insert_self ..
  have be : b∈e := mem_insert_of_mem (mem_singleton_self _)
  have le : l∈edges G := (edge_iff G _).mpr ⟨a,u,au,rfl⟩
  have re : r∈edges G := (edge_iff G _).mpr ⟨b,v,bv,rfl⟩
  have lu : u∈l := mem_insert_of_mem (mem_singleton_self _)
  have rv : v∈r := mem_insert_of_mem (mem_singleton_self _)
  have av : a≠v := fun h => fresh fv he (h ▸ ae)
  have ub : u≠b := fun h => fresh fu he (h.symm ▸ be)
  have lr : Disjoint l r := disjoint_pair (by simp [r,hab,av]) (by simp [r,ub,huv])
  have em (q : Finset V) (hq : q∈M.erase e) : Disjoint e q :=
    hm e he q (mem_erase.mp hq).2 (Ne.symm (mem_erase.mp hq).1)
  have el (q : Finset V) (hq : q∈M.erase e) : Disjoint l q := disjoint_pair
    (disjoint_left.mp (em q hq) ae) (fresh fu (mem_erase.mp hq).2)
  have er (q : Finset V) (hq : q∈M.erase e) : Disjoint r q := disjoint_pair
    (disjoint_left.mp (em q hq) be) (fresh fv (mem_erase.mp hq).2)
  have mm : Matching (M.erase e) := fun p hp q hq hn => hm p (mem_erase.mp hp).2 q (mem_erase.mp hq).2 hn
  have lm : l∉M.erase e := fun h => fresh fu (mem_erase.mp h).2 lu
  have rm : r∉insert l (M.erase e) := by
    intro h; rcases mem_insert.mp h with eq|h
    · exact disjoint_left.mp lr lu (eq ▸ lu)
    · exact fresh fv (mem_erase.mp h).2 rv
  have hi := hmax (insert r (insert l (M.erase e)))
    (insert_subset re (insert_subset le ((erase_subset ..).trans hME)))
    (matching_insert (matching_insert mm el) (by intro q hq; rcases mem_insert.mp hq with rfl|hh
                                                 · exact lr.symm
                                                 · exact er _ hh))
  rw [card_insert_of_notMem rm,card_insert_of_notMem lm,card_erase_of_mem he] at hi
  have := card_pos.mpr (show M.Nonempty from ⟨_,he⟩)
  omega
/- A graph of induced maximum degree two has an independent third.
Use a maximum independent set to cover the domain by closed neighborhoods. -/
omit [Fintype V] in
private theorem independent_third (R : Finset V) (hd : ∀ x∈R, (R.filter (G.Adj x)).card≤2) :
    ∃ I⊆R, Independent G I ∧ R.card≤3*I.card := by
  classical
  let L := R.powerset.filter (Independent G)
  have he : ∅∈L := by simp [L,Independent]
  obtain ⟨I,hi,hbest⟩ := exists_max_image L Finset.card ⟨∅,he⟩
  obtain ⟨hs,hI⟩ := mem_filter.mp hi
  have sub := mem_powerset.mp hs
  have dom (x : V) (hx : x∈R) (hn : x∉I) : ∃ y∈I, G.Adj y x := by
    by_contra! h
    have H : Independent G (insert x I) := by
      intro a ha b hb
      by_cases ea : a=x
      · subst a; rcases mem_insert.mp hb with eq|hb
        · subst b; exact G.loopless.irrefl _
        · exact fun he => h b hb he.symm
      · have hai := (mem_insert.mp ha).resolve_left ea
        rcases mem_insert.mp hb with eq|hb
        · subst b; exact h a hai
        · exact hI a hai b hb
    have hh := hbest (insert x I) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub),H⟩)
    rw [card_insert_of_notMem hn] at hh; omega
  have cover : R ⊆ I.biUnion (fun x => insert x (R.filter (G.Adj x))) := by
    intro x hx; by_cases h : x∈I
    · exact mem_biUnion.mpr ⟨x,h,mem_insert_self ..⟩
    · obtain ⟨y,hy,he⟩ := dom x hx h
      exact mem_biUnion.mpr ⟨y,hy,mem_insert_of_mem (mem_filter.mpr ⟨hx,he⟩)⟩
  refine ⟨I,sub,hI,?_⟩
  calc _ ≤ _ := card_le_card cover
       _ ≤ ∑ x∈I, (insert x (R.filter (G.Adj x))).card := card_biUnion_le
       _ ≤ ∑ _x∈I, 3 := by
         apply sum_le_sum; intro x hx
         have hh := hd x (sub hx)
         have hle := card_insert_le x (R.filter (G.Adj x)); omega
       _ = _ := by simp [Nat.mul_comm]

/-- Joint witnesses rather than just a bound on two optimal values. -/
theorem witnesses (hd : ∀ v, G.degree v≤3) :
    ∃ M : Family V, ∃ A : Finset V, M⊆edges G ∧ Matching M ∧ Independent G A ∧
        2*Fintype.card V ≤ 3*(M.card+A.card) := by
  classical
  obtain ⟨M,hME,hm,hmax⟩ := maximum_matching G
  let U := univ \ used M
  have hU : Independent G U := free_indep G hME hm hmax
  let bad := M.filter fun e => ∀ x∈e, ∃ u∈U, G.Adj x u
  let good := M \ bad
  have goodM (e : good) : e.val∈M := (mem_sdiff.mp e.2).1
  have badM (e : bad) : e.val∈M := (mem_filter.mp e.2).1
  have badCommon (e : bad) : ∃ u∈U, ∀ x∈e.val, G.Adj u x := by
    have h := (mem_filter.mp e.2).2
    obtain ⟨a,b,ab,he⟩ := (edge_iff G _).mp (hME (badM e))
    have ea : a∈e.val := he ▸ mem_insert_self ..
    have eb : b∈e.val := he ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨u,hu,au⟩ := h a ea
    obtain ⟨v,hv,bv⟩ := h b eb
    have uv : u=v := by
      by_contra ne; exact short_aug G hME hm hmax ab.ne ne (he ▸ badM e)
        (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2 au bv
    subst v
    refine ⟨u,hu,?_⟩; intro x hx; rw [he] at hx
    rcases (by simpa using hx : x=a ∨ x=b) with rfl|rfl
    · exact au.symm
    · exact bv.symm
  choose owner ownU ownAdj using badCommon
  have uniqueOwner : Function.Injective owner := by
    intro e f eq
    by_contra ne
    have ef : e.val≠f.val := fun h => ne (Subtype.ext h)
    have dis := hm _ (badM e) _ (badM f) ef
    have sub : e.val ∪ f.val ⊆ G.neighborFinset (owner e) := by
      intro x hx; apply (G.mem_neighborFinset _ _).mpr
      rcases mem_union.mp hx with he|hf
      · exact ownAdj _ _ he
      · exact eq ▸ ownAdj f _ hf
    have sz := card_le_card sub
    rw [card_union_of_disjoint dis,pair_card G (hME (badM e)),pair_card G (hME (badM f))] at sz
    change 2+2 ≤ G.degree (owner e) at sz
    have := hd (owner e); omega
  have bsize : bad.card≤U.card := by
    let em (e : bad) : U := ⟨owner e,ownU e⟩
    have h : Function.Injective em := fun _ _ he => uniqueOwner (congrArg Subtype.val he)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective em h
  have goodPick (e : good) : ∃ x∈e.val, ∀ u∈U, ¬G.Adj x u := by
    by_contra! hh
    exact (mem_sdiff.mp e.2).2 (mem_filter.mpr ⟨goodM e,hh⟩)
  choose rep repE repFree using goodPick
  have rinj : Function.Injective rep := by
    intro e f eq; by_contra ne
    have dis := hm _ (goodM e) _ (goodM f) (fun h => ne (Subtype.ext h))
    exact disjoint_left.mp dis (repE e) (eq ▸ repE f)
  let R := univ.image rep
  have rcard : R.card=good.card := by
    dsimp only [R]; rw [card_image_of_injective _ rinj]; simp
  have rdeg (x : V) (hx : x∈R) : (R.filter (G.Adj x)).card≤2 := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,ab,he⟩ := (edge_iff G _).mp (hME (goodM e))
    have side := repE e; rw [he] at side
    have pickMate : ∃ y∈e.val, y≠rep e ∧ G.Adj (rep e) y := by
      rcases (by simpa using side : rep e=a ∨ rep e=b) with ha|hb
      · exact ⟨b,he ▸ mem_insert_of_mem (mem_singleton_self _),ha ▸ ab.ne.symm,ha ▸ ab⟩
      · exact ⟨a,he ▸ mem_insert_self ..,hb ▸ ab.ne,hb ▸ ab.symm⟩
    obtain ⟨y,hy,ne,hadj⟩ := pickMate
    have yn : y∉R := by
      intro h; obtain ⟨f,_,fy⟩ := mem_image.mp h
      by_cases ef : e=f
      · subst f; exact ne fy.symm
      · have dis := hm _ (goodM e) _ (goodM f) (fun h => ef (Subtype.ext h))
        exact disjoint_left.mp dis hy (fy ▸ repE f)
    have ss : insert y (R.filter (G.Adj (rep e))) ⊆ G.neighborFinset (rep e) := by
      intro z hz; apply (G.mem_neighborFinset _ _).mpr
      rcases mem_insert.mp hz with rfl|hh
      · exact hadj
      · exact (mem_filter.mp hh).2
    have cc := card_le_card ss
    rw [card_insert_of_notMem (fun h => yn (mem_filter.mp h).1)] at cc
    change _+1≤G.degree (rep e) at cc
    have := hd (rep e); omega
  obtain ⟨I,hIR,hI,hthird⟩ := independent_third G R rdeg
  have cross (x : V) (hx : x∈I) (u : V) (hu : u∈U) : ¬G.Adj x u := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp (hIR hx)
    exact repFree e u hu
  have hA : Independent G (I∪U) := by
    intro x hx y hy; rcases mem_union.mp hx with xi|xu <;> rcases mem_union.mp hy with yi|yu
    · exact hI _ xi _ yi
    · exact cross _ xi _ yu
    · exact fun he => cross _ yi _ xu he.symm
    · exact hU _ xu _ yu
  have idis : Disjoint I U := by
    apply disjoint_left.mpr
    intro x hx hu
    obtain ⟨e,_,rfl⟩ := mem_image.mp (hIR hx)
    exact fresh (mem_sdiff.mp hu).2 (goodM e) (repE e)
  have usedSize : (used M).card=2*M.card := by
    have d : (M : Set (Finset V)).PairwiseDisjoint id := fun _ he _ hf ne => hm _ he _ hf ne
    rw [show (used M).card=∑ e∈M, e.card from card_biUnion d]
    rw [sum_congr rfl fun e he => pair_card G (hME he)]; simp [Nat.mul_comm]
  have mm : good.card+bad.card=M.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have nn : U.card+(used M).card=Fintype.card V := (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  refine ⟨M,I∪U,hME,hm,hA,?_⟩
  rw [card_union_of_disjoint idis]
  omega

#print axioms witnesses
end SubcubicCover
