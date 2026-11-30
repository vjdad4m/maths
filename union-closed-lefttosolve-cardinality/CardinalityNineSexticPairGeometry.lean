import CardinalityNineMultiSexticsBoard

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- The octics correspond bijectively to their omitted points. -/
theorem marked_octic_card (F : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U) :
    (U.filter (fun x => U.erase x ∈ F)).card = (F.filter (fun A => A.card = 8)).card := by
  classical
  let X := U.filter (fun x => U.erase x ∈ F)
  have eq : X.image (U.erase ·) = F.filter (fun A => A.card = 8) := by
    ext A
    constructor
    · intro q
      obtain ⟨x,hx,rfl⟩ := mem_image.mp q
      obtain ⟨hx,f⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨f,by rw [card_erase_of_mem hx,hU]⟩
    · intro q
      obtain ⟨hA,a8⟩ := mem_filter.mp q
      have au := hsub _ hA
      have c := card_sdiff_of_subset au
      rw [hU,a8] at c
      obtain ⟨x,hx⟩ := card_eq_one.mp c
      have xu : x ∈ U := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self _)).1
      have eq : U.erase x = A := by
        have s : U.erase x = U \ {x} := by ext z; simp [and_comm]
        rw [s,← hx,Finset.sdiff_sdiff_eq_self au]
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xu,eq.symm ▸ hA⟩,eq⟩
  rw [← eq]
  symm
  apply card_image_of_injOn
  intro x hx y hy e
  change U.erase x = U.erase y at e
  by_contra! h
  have mx : x ∈ U.erase y := mem_erase.mpr ⟨h,(mem_filter.mp hx).1⟩
  exact (notMem_erase x U) (e.symm ▸ mx)

set_option maxRecDepth 9500 in
/-- Without seven-sets, two distinct sextics have either disjoint omitted
triples or one shared omitted point. In the latter case that point is
necessarily one of the octic omission markers. -/
theorem encode_nine_two_sextics_with_exact_octics
    (F : Finset (Finset V)) (U D E : Finset V) (hU : U.card = 9)
    (hD : D ∈ F) (hE : E ∈ F) (d6 : D.card = 6) (e6 : E.card = 6) (diff : D ≠ E)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (noSeven : ∀ A ∈ F, A.card ≠ 7)
    (hO : 2 ≤ (F.filter (fun A => A.card = 8)).card) :
    ∃ t p q r, ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧ (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ y < 512, ∃ A ⊆ U, enc A = y) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      enc D = firstSexticMask t ∧ enc E = secondSexticMask t ∧ pairValid t p q r ∧
      (∀ a, a ∈ octicsAtMask (pairMarkedMask t p q r) ↔
        a ∈ (F.filter (fun A => A.card = 8)).image enc) := by
  classical
  let X := U.filter (fun x => U.erase x ∈ F)
  let P := U \ D
  let Q := U \ E
  let A := P \ Q
  let B := Q \ P
  let C := U \ (P ∪ Q)
  let Z := P ∩ Q
  let t : Bool := decide (Z.card = 1)
  have xU : X ⊆ U := filter_subset _ _
  have pU : P ⊆ U := sdiff_subset
  have qU : Q ⊆ U := sdiff_subset
  have aU : A ⊆ U := sdiff_subset.trans pU
  have bU : B ⊆ U := sdiff_subset.trans qU
  have cU : C ⊆ U := sdiff_subset
  have zU : Z ⊆ U := inter_subset_left.trans pU
  have hdU := hsub _ hD
  have heU := hsub _ hE
  have p3 : P.card = 3 := by rw [card_sdiff_of_subset hdU,hU,d6]
  have q3 : Q.card = 3 := by rw [card_sdiff_of_subset heU,hU,e6]
  have om : Z = U \ (D ∪ E) := by ext x; simp [Z,P,Q]; tauto
  have dlo : 6 < (D ∪ E).card := by
    by_contra! h
    have dq : D = D ∪ E := eq_of_subset_of_card_le subset_union_left (by omega)
    have eq : E = D ∪ E := eq_of_subset_of_card_le subset_union_right (by omega)
    exact diff (dq.trans eq.symm)
  have dUF := hu _ hD _ hE
  have dU := union_subset hdU heU
  have n7 := noSeven _ dUF
  have dc : (D ∪ E).card ≤ 9 := (card_le_card dU).trans_eq hU
  have zsize : Z.card = 9 - (D ∪ E).card := by rw [om,card_sdiff_of_subset dU,hU]
  have zle : Z.card ≤ 1 := by omega
  have za : Z ⊆ X := by
    intro x hx
    have zx : ({x} : Finset V) ⊆ Z := singleton_subset_iff.mpr hx
    have eq : {x} = Z := eq_of_subset_of_card_le zx (by rw [card_singleton]; exact zle)
    have e : U.erase x = U \ {x} := by ext y; simp [and_comm]
    refine mem_filter.mpr ⟨zU hx,?_⟩
    rw [e,eq,om,Finset.sdiff_sdiff_eq_self dU]
    exact dUF
  have marksBig : 2 ≤ X.card := (marked_octic_card F U hU hsub).symm ▸ hO
  have ac : A.card = 3-Z.card := by
    have eq : A = P \ Z := by ext x; simp [A,Z]
    rw [eq,card_sdiff_of_subset (inter_subset_left : Z ⊆ P),p3]
  have bc : B.card = 3-Z.card := by
    have eq : B = Q \ Z := by ext x; simp [B,Z]
    rw [eq,card_sdiff_of_subset (inter_subset_right : Z ⊆ Q),q3]
  have cc : C.card = 3+Z.card := by
    have p := card_union_add_card_inter P Q
    rw [p3,q3] at p
    change (P ∪ Q).card + Z.card = 6 at p
    rw [card_sdiff_of_subset (union_subset pU qU),hU]
    omega
  have counts : A.card = (pairLane t 0).2 ∧ B.card = (pairLane t 1).2 ∧ C.card = (pairLane t 2).2 ∧
      Z.card = (pairLane t 3).2 := by
    by_cases e : Z.card = 1
    · have h : t = true := decide_eq_true e
      rw [h]
      simp [pairLane,ac,bc,cc,e]
    · have h : t = false := decide_eq_false e
      have k : Z.card = 0 := by omega
      rw [h]
      simp [pairLane,ac,bc,cc,k]
  have dAB : Disjoint A B := Finset.disjoint_left.mpr (fun x ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)
  have dAC : Disjoint A C := Finset.disjoint_left.mpr
    (fun x ha hc => (mem_sdiff.mp hc).2 (mem_union_left _ (mem_sdiff.mp ha).1))
  have dAZ : Disjoint A Z := Finset.disjoint_left.mpr (fun x ha hz => (mem_sdiff.mp ha).2 (mem_inter.mp hz).2)
  have dBC : Disjoint B C := Finset.disjoint_left.mpr
    (fun x hb hc => (mem_sdiff.mp hc).2 (mem_union_right _ (mem_sdiff.mp hb).1))
  have dBZ : Disjoint B Z := Finset.disjoint_left.mpr (fun x hb hz => (mem_sdiff.mp hb).2 (mem_inter.mp hz).1)
  have dCZ : Disjoint C Z := Finset.disjoint_left.mpr
    (fun x hc hz => (mem_sdiff.mp hc).2 (mem_union_left _ (mem_inter.mp hz).1))
  have cover : A ∪ B ∪ C ∪ Z = U := by ext x; simp [A,B,C,Z,P,Q]; tauto
  obtain ⟨f,lim,rank,surj,join,inj,inter,fD,fE,fX⟩ := four_region_encodes_all U X A B C Z t
    hU xU aU bU cU zU dAB dAC dAZ dBC dBZ dCZ cover counts.1 counts.2.1 counts.2.2.1 counts.2.2.2 za
  have c1 : A ∪ Z = P := by ext x; simp [A,Z]; tauto
  have c2 : B ∪ Z = Q := by ext x; simp [B,Z]; tauto
  rw [c1,Finset.sdiff_sdiff_eq_self hdU] at fD
  rw [c2,Finset.sdiff_sdiff_eq_self heU] at fE
  let p := (A ∩ X).card
  let q := (B ∩ X).card
  let r := (C ∩ X).card
  have hValid : pairValid t p q r := by
    refine ⟨(card_le_card inter_subset_left).trans_eq counts.1,
      (card_le_card inter_subset_left).trans_eq counts.2.1,
      (card_le_card inter_subset_left).trans_eq counts.2.2.1,?_⟩
    rw [← fX,rank _ xU]
    exact marksBig
  refine ⟨t,p,q,r,f,lim,rank,surj,join,inj,fD,fE,hValid,?_⟩
  have lm := encode_octic_masks_arbitrary F U X f hU hsub xU (fun _ => mem_filter)
    lim rank surj join inj inter
  rw [fX] at lm
  exact lm

#print axioms encode_nine_two_sextics_with_exact_octics
end UnionClosedBoundary
