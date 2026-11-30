import CardinalityPointTraceDecomposition
import CardinalityUntiedFramedJoin

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem exterior_disjoint (A T : Finset V) : Disjoint (A\T) T := by
  exact disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)

private theorem exterior_union_sdiff (A B T : Finset V) :
    (A∪B)\T=(A\T)∪(B\T) := by
  ext x
  simp only [mem_union,mem_sdiff]
  tauto

private theorem trace_promoted_member
    (F : Finset (Finset V)) (T R P : Finset V)
    (h : P∈pointTraceFamily F T R) : R∪P∈F := by
  obtain ⟨A,a,eq⟩ := mem_image.mp h
  obtain ⟨aF,ext⟩ := mem_filter.mp a
  rw [←ext,←eq,sdiff_union_inter]
  exact aF

/-- An injective promotion of occupied exteriors that preserves all
traces lifts to a monotone completion of original family members.
There is no restriction on the number or patterns of the gates. -/
theorem score_nonnegative_of_exterior_promotion
    (F : Finset (Finset V)) (T : Finset V) (y : V) (_yT : y∉T)
    (promote : Finset V→Finset V)
    (fits : ∀ R∈F.image (fun A => A\T),y∉R →
      R⊆promote R ∧ y∈promote R ∧ Disjoint (promote R) T ∧
        pointTraceFamily F T R⊆pointTraceFamily F T (promote R))
    (inject : ∀ R∈F.image (fun A => A\T),∀ S∈F.image (fun A => A\T),
      y∉R → y∉S → promote R=promote S → R=S) :
    0≤score F y := by
  classical
  let f (A : Finset V) := promote (A\T)∪(A∩T)
  have no (A : Finset V) (h : y∉A) : y∉A\T := fun a => h (mem_sdiff.mp a).1
  have trace (A : Finset V) (a : A∈F) :
      A∩T∈pointTraceFamily F T (A\T) :=
    mem_image.mpr ⟨A,mem_filter.mpr ⟨a,rfl⟩,rfl⟩
  have shape (A : Finset V) (a : A∈F) (hy : y∉A) :
      (f A)\T=promote (A\T) ∧ (f A)∩T=A∩T := by
    obtain ⟨_,_,sep,_⟩ := fits (A\T) (mem_image_of_mem _ a) (no A hy)
    constructor
    · ext x
      simp only [f,mem_sdiff,mem_union,mem_inter]
      have h : x∈promote (A\T) → x∉T := fun hp => disjoint_left.mp sep hp
      tauto
    · ext x
      simp only [f,mem_union,mem_inter]
      have h : x∈promote (A\T) → x∉T := fun hp => disjoint_left.mp sep hp
      tauto
  apply score_nonnegative_of_monotone_completion F y f
  · intro A a h
    obtain ⟨_,present,_,nest⟩ := fits (A\T) (mem_image_of_mem _ a) (no A h)
    exact ⟨trace_promoted_member F T _ _ (nest (trace A a)),mem_union_left _ present⟩
  · intro A a h
    obtain ⟨grow,_,_,_⟩ := fits (A\T) (mem_image_of_mem _ a) (no A h)
    intro x xA
    by_cases xt : x∈T
    · exact mem_union_right _ (mem_inter.mpr ⟨xA,xt⟩)
    · exact mem_union_left _ (grow (mem_sdiff.mpr ⟨xA,xt⟩))
  · intro A a B b ax bx eq
    obtain ⟨ae,atc⟩ := shape A a ax
    obtain ⟨be,btc⟩ := shape B b bx
    have r : promote (A\T)=promote (B\T) := ae.symm.trans (eq ▸ be)
    have out := inject (A\T) (mem_image_of_mem _ a) (B\T) (mem_image_of_mem _ b)
      (no A ax) (no B bx) r
    have inn : A∩T=B∩T := atc.symm.trans (eq ▸ btc)
    calc
      A = (A\T)∪(A∩T) := (sdiff_union_inter A T).symm
      _ = (B\T)∪(B∩T) := by rw [out,inn]
      _ = B := sdiff_union_inter B T

/-- Pure exterior members promote all traces simultaneously. They
suffice if the exterior union operation is injective on the missing
part of the projected exterior family. -/
theorem score_nonnegative_of_pure_exterior_promotion
    (F : Finset (Finset V)) (T B : Finset V) (y : V) (yB : y∈B) (bF : B∈F)
    (dis : Disjoint B T) (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (inject : ∀ R∈F.image (fun A => A\T),∀ S∈F.image (fun A => A\T),
      y∉R → y∉S → R∪B=S∪B → R=S) :
    0≤score F y := by
  refine score_nonnegative_of_exterior_promotion F T y (disjoint_left.mp dis yB)
      (fun R => R∪B) ?_ inject
  intro R r _
  obtain ⟨D,_,e⟩ := mem_image.mp r
  have rd : Disjoint R T := e ▸ exterior_disjoint D T
  refine ⟨subset_union_left,mem_union_right _ yB,disjoint_sup_left.mpr ⟨rd,dis⟩,?_⟩
  intro P p
  obtain ⟨A,a,ae⟩ := mem_image.mp p
  obtain ⟨aF,ar⟩ := mem_filter.mp a
  have bOut : B\T=B := sdiff_eq_self_iff_disjoint.mpr dis
  refine mem_image.mpr ⟨A∪B,mem_filter.mpr ⟨cl A aF B bF,?_⟩,?_⟩
  · rw [exterior_union_sdiff,ar,bOut]
  · rw [←ae]
    ext x
    simp only [mem_inter,mem_union]
    have n : x∈B → x∉T := fun hp => disjoint_left.mp dis hp
    tauto

/-- Any occupied exterior can have arbitrary internal traces. If its
projection consists of the empty set, coatoms, and the full exterior,
then every point of a pure coatom is a weighted witness. -/
theorem score_nonnegative_on_pure_exterior_coatom
    (F : Finset (Finset V)) (T U : Finset V) (b : V) (bU : b∈U)
    (dis : Disjoint U T) (bf : U.erase b∈F)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (level : ∀ A∈F, A\T=∅ ∨ A\T=U ∨ ∃ z∈U,A\T=U.erase z) :
    ∀ y∈U.erase b,0≤score F y := by
  classical
  intro y yb
  apply score_nonnegative_of_pure_exterior_promotion F T (U.erase b) y yb bf
    (disjoint_of_subset_left (erase_subset _ _) dis) cl
  intro R Rmem S Smem yR yS eq
  have yu := (mem_erase.mp yb).2
  have form (Q : Finset V) (q : Q∈F.image (fun A => A\T)) (hy : y∉Q) :
      Q=∅ ∨ Q=U.erase y := by
    obtain ⟨A,aF,ae⟩ := mem_image.mp q
    rcases ae ▸ level A aF with empty|full|⟨z,_,cut⟩
    · exact Or.inl empty
    · exact False.elim (hy (full.symm ▸ yu))
    · have e : y=z := by
        by_contra h
        exact hy (cut.symm ▸ mem_erase.mpr ⟨h,yu⟩)
      exact Or.inr (e.symm ▸ cut)
  have unionFull : U.erase y ∪ U.erase b=U := by
    apply Subset.antisymm (union_subset (erase_subset _ _) (erase_subset _ _))
    intro x xu
    by_cases h : x=y
    · exact mem_union_right _ (h.symm ▸ yb)
    · exact mem_union_left _ (mem_erase.mpr ⟨h,xu⟩)
  have proper : U.erase b≠U := by
    intro h
    exact notMem_erase b U (h.symm ▸ bU)
  rcases form R Rmem yR with he|he <;> rcases form S Smem yS with hf|hf
  · exact he.trans hf.symm
  · rw [he,hf,empty_union,unionFull] at eq
    exact False.elim (proper eq)
  · rw [he,hf,empty_union,unionFull] at eq
    exact False.elim (proper eq.symm)
  · exact he.trans hf.symm

/-- Insert the witness into all nonempty missing exteriors. If the
empty exterior has a pure target no larger than any source exterior,
it also fits without colliding with those ordinary insertions. -/
theorem score_nonnegative_of_exterior_insertion_with_empty
    (F : Finset (Finset V)) (T B : Finset V) (y : V)
    (yB : y∈B) (bF : B∈F) (sep : Disjoint B T)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (ready : ∀ R∈F.image (fun A => A\T), R.Nonempty → y∉R →
      insert y R∈F ∧ B.card≤R.card) :
    0≤score F y := by
  classical
  let f (R : Finset V) := if R=∅ then B else insert y R
  have yT : y∉T := disjoint_left.mp sep yB
  have nest (R S : Finset V) (rs : R⊆S) (sf : S∈F) (sd : Disjoint S T) :
      pointTraceFamily F T R⊆pointTraceFamily F T S := by
    intro P p
    obtain ⟨A,a,eq⟩ := mem_image.mp p
    obtain ⟨aF,ext⟩ := mem_filter.mp a
    refine mem_image.mpr ⟨A∪S,mem_filter.mpr ⟨cl A aF S sf,?_⟩,?_⟩
    · rw [exterior_union_sdiff,ext,Finset.sdiff_eq_self_iff_disjoint.mpr sd,union_eq_right.mpr rs]
    · rw [←eq]
      ext x
      simp only [mem_inter,mem_union]
      have no : x∈S → x∉T := fun h => disjoint_left.mp sd h
      tauto
  apply score_nonnegative_of_exterior_promotion F T y yT f
  · intro R r yr
    by_cases e : R=∅
    · subst R
      simpa [f] using ⟨yB,sep,nest ∅ B (empty_subset _) bF sep⟩
    · have rd : Disjoint R T := by
        obtain ⟨A,_,eq⟩ := mem_image.mp r
        exact eq ▸ exterior_disjoint A T
      have ins : Disjoint (insert y R) T := by
        apply disjoint_left.mpr
        intro x xP xT
        rcases mem_insert.mp xP with rfl|hx
        · exact yT xT
        · exact disjoint_left.mp rd hx xT
      obtain ⟨mem,_⟩ := ready R r (nonempty_iff_ne_empty.mpr e) yr
      simpa only [f,if_neg e] using
        ⟨subset_insert y R,mem_insert_self y R,ins,nest R (insert y R) (subset_insert y R) mem ins⟩
  · intro R r S s yr ys eq
    by_cases er : R=∅ <;> by_cases es : S=∅
    · exact er.trans es.symm
    · simp only [f,if_pos er,if_neg es] at eq
      have c := (ready S s (nonempty_iff_ne_empty.mpr es) ys).2
      have z := congrArg card eq
      rw [card_insert_of_notMem ys] at z
      omega
    · simp only [f,if_neg er,if_pos es] at eq
      have c := (ready R r (nonempty_iff_ne_empty.mpr er) yr).2
      have z := congrArg card eq
      rw [card_insert_of_notMem yr] at z
      omega
    · simp only [f,if_neg er,if_neg es] at eq
      have e := congrArg (fun X : Finset V => X.erase y) eq
      simpa [yr,ys] using e

#print axioms score_nonnegative_of_exterior_promotion
#print axioms score_nonnegative_of_pure_exterior_promotion
#print axioms score_nonnegative_on_pure_exterior_coatom
#print axioms score_nonnegative_of_exterior_insertion_with_empty
end UnionClosedBoundary
