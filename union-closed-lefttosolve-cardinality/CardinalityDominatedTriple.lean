import CardinalitySmall

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- In a triple belonging to a union-closed family, if the third point
never occurs without either of the other two, those two points have
nonnegative combined cardinality-weighted score. -/
theorem score_pair_of_dominated_triple
    (F : Finset (Finset V)) (x y z : V) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (top : ({x,y,z}:Finset V)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (guard : ∀ B∈F, z∈B → x∈B ∨ y∈B) :
    0≤score F x+score F y := by
  classical
  let K : Finset V := {x,y,z}
  let out (A : Finset V) := A\K
  let W (A : Finset V) := contribution x A + contribution y A
  have fx : x∈K := by simp [K]
  have fy : y∈K := by simp [K]
  have fz : z∈K := by simp [K]
  have r3 : K.card=3 := by simp [K,xy,xz,yz]
  have split_out (A : Finset V) (v : V) : v∈A ↔ v∈out A ∨ (v∈K ∧ v∈A) := by
    simp only [out,mem_sdiff]
    tauto
  have slice (R : Finset V) (rIm : R∈F.image out) :
      0≤∑ A∈F.filter (fun A => out A=R),W A := by
    let G := F.filter (fun A => out A=R)
    let T := insert R G
    let B := R∪K
    obtain ⟨Q,qF,rfl⟩ := mem_image.mp rIm
    have nox : x∉out Q := fun m => (mem_sdiff.mp m).2 fx
    have noy : y∉out Q := fun m => (mem_sdiff.mp m).2 fy
    have nB : B≠out Q := fun e => nox (e ▸ (mem_union_right _ fx : x∈B))
    have bEq : B=Q∪K := by
      ext w
      simp only [B,mem_union,out,mem_sdiff]
      tauto
    have bf : B∈G := by
      refine mem_filter.mpr ⟨bEq ▸ hu Q qF K top,?_⟩
      ext w
      simp only [out,B,mem_sdiff,mem_union]
      tauto
    have bT : B∈T := mem_insert_of_mem bf
    have rRemove : out Q∈T.erase B := mem_erase.mpr ⟨nB.symm,mem_insert_self ..⟩
    have both_disj : Disjoint (out Q) K :=
      Finset.disjoint_left.mpr (fun _ w h => (mem_sdiff.mp w).2 h)
    have bcard : B.card=(out Q).card+3 := by rw [show B=out Q∪K from rfl,card_union_of_disjoint both_disj,r3]
    have topW : W B=2*((out Q).card:ℤ)+6 := by
      simp [W,contribution,bcard,show x∈B from mem_union_right _ fx,show y∈B from mem_union_right _ fy]
      omega
    have noneW : W (out Q)= -2*((out Q).card:ℤ)-2 := by
      simp [W,contribution,nox,noy]
      omega
    let P := (T.erase B).erase (out Q)
    let M := P.filter (fun A => (x∈A ∧ y∉A) ∨ (y∈A ∧ x∉A))
    let L : Finset (Finset V) := {out Q∪{x},out Q∪{y},out Q∪{x,z},out Q∪{y,z}}
    have facts (A : Finset V) (aP : A∈P) : A∈F ∧ out A=out Q ∧ A≠out Q := by
      obtain ⟨ne,m⟩ := mem_erase.mp aP
      have aT : A∈T := (mem_erase.mp m).2
      have aG : A∈G := (mem_insert.mp aT).resolve_left ne
      exact ⟨(mem_filter.mp aG).1,(mem_filter.mp aG).2,ne⟩
    have both_or (A : Finset V) (aP : A∈P) : x∈A ∨ y∈A := by
      by_contra! h
      obtain ⟨aF,e,ne⟩ := facts A aP
      have zA : z∉A := fun zz => (guard A aF zz).elim h.1 h.2
      apply ne
      ext v
      rw [←e]
      simp only [out,mem_sdiff]
      exact ⟨fun av => ⟨av,fun vK => by
        simp only [K,mem_insert,mem_singleton] at vK
        rcases vK with rfl|rfl|rfl
        · exact h.1 av
        · exact h.2 av
        · exact zA av⟩, And.left⟩
    have msub : M⊆L := by
      intro A am
      obtain ⟨aP,o⟩ := mem_filter.mp am
      have eqOut := (facts A aP).2.1
      have eq (S : Finset V) (q : ∀ v, (v∈K∧v∈A) ↔ v∈S) :
          A=out Q∪S := by
        ext v
        rw [split_out A v,eqOut,mem_union,q v]
      have partition (v : V) : v∈K ↔ v=x ∨ v=y ∨ v=z := by simp [K]
      rcases o with ⟨ai,bi⟩|⟨ai,bi⟩
      · by_cases zz : z∈A
        · have h := eq {x,z} (fun v => by
            rw [partition,mem_insert,mem_singleton]
            constructor
            · rintro ⟨(rfl|rfl|rfl),m⟩
              · exact Or.inl rfl
              · exact (bi m).elim
              · exact Or.inr rfl
            · rintro (rfl|rfl)
              · exact ⟨Or.inl rfl,ai⟩
              · exact ⟨Or.inr (Or.inr rfl),zz⟩)
          simp [L,h]
        · have h := eq {x} (fun v => by
            rw [partition,mem_singleton]
            constructor
            · rintro ⟨(rfl|rfl|rfl),m⟩
              · rfl
              · exact (bi m).elim
              · exact (zz m).elim
            · rintro rfl
              exact ⟨Or.inl rfl,ai⟩)
          simp [L,h]
      · by_cases zz : z∈A
        · have h := eq {y,z} (fun v => by
            rw [partition,mem_insert,mem_singleton]
            constructor
            · rintro ⟨(rfl|rfl|rfl),m⟩
              · exact (bi m).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl|rfl)
              · exact ⟨Or.inr (Or.inl rfl),ai⟩
              · exact ⟨Or.inr (Or.inr rfl),zz⟩)
          simp [L,h]
        · have h := eq {y} (fun v => by
            rw [partition,mem_singleton]
            constructor
            · rintro ⟨(rfl|rfl|rfl),m⟩
              · exact (bi m).elim
              · rfl
              · exact (zz m).elim
            · rintro rfl
              exact ⟨Or.inr (Or.inl rfl),ai⟩)
          simp [L,h]
    have m4 : M.card≤4 := by
      apply (card_le_card msub).trans
      change (insert _ (insert _ (insert _ {_} : Finset (Finset V)))).card≤4
      grw [card_insert_le,card_insert_le,card_insert_le]
      simp
    have sumRest : -4≤∑ A∈P,W A := by
      have lower : (∑ A∈P,if ((x∈A ∧ y∉A) ∨ (y∈A ∧ x∉A)) then (-1:ℤ) else 0)≤
          ∑ A∈P,W A := by
        apply sum_le_sum
        intro A aP
        rcases both_or A aP with xx|yy
        · by_cases yy : y∈A
          · simp [W,contribution,xx,yy]
          · simp [W,contribution,xx,yy]; omega
        · by_cases xx : x∈A
          · simp [W,contribution,xx,yy]
          · simp [W,contribution,xx,yy]; omega
      rw [←sum_filter] at lower
      have const : (∑ _∈M,(-1:ℤ))=-(M.card:ℤ) := by simp
      change (∑ _∈M,(-1:ℤ))≤_ at lower
      rw [const] at lower
      exact (show (-4:ℤ)≤-(M.card:ℤ) by omega).trans lower
    have nT : 0≤∑ A∈T,W A := by
      rw [←sum_erase_add _ _ bT,←sum_erase_add _ _ rRemove,topW,noneW]
      change 0≤((∑ A∈P,W A)+_)+_
      omega
    change 0≤∑ A∈G,W A
    by_cases hh : out Q∈G
    · rwa [show T=G from insert_eq_of_mem hh] at nT
    · rw [show T=insert (out Q) G from rfl,sum_insert hh,noneW] at nT
      omega
  unfold score
  rw [←sum_add_distrib]
  change 0≤∑ A∈F,W A
  rw [←sum_fiberwise_of_maps_to (t:=F.image out) (fun A aF => mem_image_of_mem _ aF) W]
  exact sum_nonneg slice

/-- The two other points of a dominated triple contain a witness. -/
theorem cardinalityWeighted_dominated_triple
    (F : Finset (Finset V)) (x y z : V) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (top : ({x,y,z}:Finset V)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (guard : ∀ B∈F, z∈B → x∈B ∨ y∈B) :
    ∃ w∈({x,y}:Finset V), (∑ A∈F.filter (fun A => w∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => w∈A), A.card := by
  have h := score_pair_of_dominated_triple F x y z xy xz yz top hu guard
  by_cases a : 0≤score F x
  · exact ⟨x,by simp,(score_nonneg_iff F x).mp a⟩
  · exact ⟨y,by simp,(score_nonneg_iff F y).mp (by omega)⟩

/-- A quantitative version: the full deficit of the two designated points
is paid for by members that contain the third point but neither of them. -/
theorem score_pair_escape_credit
    (F : Finset (Finset V)) (x y z : V) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (top : ({x,y,z}:Finset V)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F) :
    0≤score F x+score F y+
      ∑ A∈F.filter (fun A => z∈A ∧ x∉A ∧ y∉A), 2*((A.card:ℤ)+1) := by
  classical
  let E := F.filter (fun A => z∈A ∧ x∉A ∧ y∉A)
  let G := F.filter (fun A => z∈A → x∈A ∨ y∈A)
  have topG : ({x,y,z}:Finset V)∈G := mem_filter.mpr ⟨top,by simp⟩
  have huG : ∀ A∈G,∀ B∈G,A∪B∈G := by
    intro A aG B bG
    obtain ⟨aF,a⟩ := mem_filter.mp aG
    obtain ⟨bF,b⟩ := mem_filter.mp bG
    refine mem_filter.mpr ⟨hu _ aF _ bF,?_⟩
    simp only [mem_union]
    rintro (za|zb)
    · exact (a za).elim (fun xa => Or.inl (Or.inl xa)) (fun ya => Or.inr (Or.inl ya))
    · exact (b zb).elim (fun xb => Or.inl (Or.inr xb)) (fun yb => Or.inr (Or.inr yb))
  have good := score_pair_of_dominated_triple G x y z xy xz yz topG huG
    (fun B bG => (mem_filter.mp bG).2)
  have disj : Disjoint G E := Finset.disjoint_left.mpr (by
    intro A a b
    obtain ⟨_,zA,nx,ny⟩ := mem_filter.mp b
    exact ((mem_filter.mp a).2 zA).elim nx ny)
  have union : G∪E=F := by
    ext A
    simp only [G,E,mem_union,mem_filter]
    tauto
  have penalty : score E x + score E y = -∑ A∈E, 2*((A.card:ℤ)+1) := by
    unfold score
    rw [←sum_add_distrib,←sum_neg_distrib]
    apply sum_congr rfl
    intro A aE
    obtain ⟨_,_,nx,ny⟩ := mem_filter.mp aE
    simp [contribution,nx,ny]
    omega
  have decomp (v : V) : score F v = score G v + score E v := by
    rw [←union]
    exact sum_union disj
  rw [decomp x,decomp y]
  change 0≤score G x+score E x+(score G y+score E y)+∑ A∈E, 2*((A.card:ℤ)+1)
  omega

#print axioms score_pair_escape_credit
#print axioms score_pair_of_dominated_triple
#print axioms cardinalityWeighted_dominated_triple
end UnionClosedBoundary
