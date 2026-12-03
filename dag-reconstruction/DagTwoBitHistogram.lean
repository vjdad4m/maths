import DagLeafTails

open Finset
open DagDegreeSignatures

namespace DagTwoBitHistogram
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def bit (x : Bool) : ℕ := if x then 1 else 0

private theorem partition_right {V : Type} [Fintype V] [DecidableEq V]
    (P : V → Prop) [DecidablePred P] (a b : V → Bool) :
    (univ.filter (fun v=>P v ∧ a v=true)).card =
      (univ.filter (fun v=>P v ∧ a v=true ∧ b v=true)).card +
      (univ.filter (fun v=>P v ∧ a v=true ∧ b v=false)).card := by
  let l := univ.filter (fun v=>P v ∧ a v=true ∧ b v=true)
  let r := univ.filter (fun v=>P v ∧ a v=true ∧ b v=false)
  have e : univ.filter (fun v=>P v ∧ a v=true)=l∪r := by
    ext v
    cases h : b v <;> simp [l,r,h]
  have d : Disjoint l r := by
    apply disjoint_left.mpr
    intro v hv hw
    simp only [l,r,mem_filter,mem_univ,true_and] at hv hw
    cases b v <;> simp_all
  rw [e,card_union_of_disjoint d]

private theorem partition_mixed {V : Type} [Fintype V] [DecidableEq V]
    (P : V → Prop) [DecidablePred P] (a b : V → Bool) :
    (univ.filter (fun v=>P v ∧ bit (a v)+bit (b v)=1)).card =
      (univ.filter (fun v=>P v ∧ a v=true ∧ b v=false)).card +
      (univ.filter (fun v=>P v ∧ a v=false ∧ b v=true)).card := by
  let l := univ.filter (fun v=>P v ∧ a v=true ∧ b v=false)
  let r := univ.filter (fun v=>P v ∧ a v=false ∧ b v=true)
  have e : univ.filter (fun v=>P v ∧ bit (a v)+bit (b v)=1)=l∪r := by
    ext v
    simp only [l,r,mem_union,mem_filter,mem_univ,true_and]
    cases x : a v <;> cases y : b v <;> simp [bit,x,y]
  have d : Disjoint l r := by
    apply disjoint_left.mpr
    intro v hv hw
    simp only [l,r,mem_filter,mem_univ,true_and] at hv hw
    cases a v <;> simp_all
  rw [e,card_union_of_disjoint d]

private theorem extreme {V : Type} [Fintype V]
    (P : V → Prop) [DecidablePred P] (a b : V → Bool) (x : Bool) :
    univ.filter (fun v=>P v ∧ bit (a v)+bit (b v)=bit x+bit x) =
      univ.filter (fun v=>P v ∧ a v=x ∧ b v=x) := by
  ext v
  cases c : a v <;> cases d : b v <;> cases x <;> simp [bit,c,d]

/-- The histogram of two labeled bits is determined by the histogram of their
sum and that of the first bit, within each class of a retained label. -/
theorem refine_counts {V W κ : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableEq κ]
    (g : V→κ) (h : W→κ) (a b : V→Bool) (c d : W→Bool)
    (sums : ∀ k r,(univ.filter fun v=>g v=k ∧ bit (a v)+bit (b v)=r).card =
      (univ.filter fun v=>h v=k ∧ bit (c v)+bit (d v)=r).card)
    (first : ∀ k,(univ.filter fun v=>g v=k ∧ a v=true).card =
      (univ.filter fun v=>h v=k ∧ c v=true).card) :
    ∀ k x y,(univ.filter fun v=>g v=k ∧ a v=x ∧ b v=y).card =
      (univ.filter fun v=>h v=k ∧ c v=x ∧ d v=y).card := by
  intro k x y
  have lo := sums k (bit false+bit false)
  have hi := sums k (bit true+bit true)
  rw [extreme,extreme] at lo hi
  have one := sums k 1
  rw [partition_mixed,partition_mixed] at one
  have ff := first k
  have left := partition_right (fun v=>g v=k) a b
  have right := partition_right (fun v=>h v=k) c d
  rw [left,right,hi] at ff
  cases x <;> cases y
  · exact lo
  · omega
  · omega
  · exact hi

theorem refine_equiv {V W κ : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableEq κ]
    (g : V→κ) (h : W→κ) (a b : V→Bool) (c d : W→Bool)
    (sums : ∀ k r,(univ.filter fun v=>g v=k ∧ bit (a v)+bit (b v)=r).card =
      (univ.filter fun v=>h v=k ∧ bit (c v)+bit (d v)=r).card)
    (first : ∀ k,(univ.filter fun v=>g v=k ∧ a v=true).card =
      (univ.filter fun v=>h v=k ∧ c v=true).card) :
    ∃ e : V≃W,∀ v,h (e v)=g v ∧ c (e v)=a v ∧ d (e v)=b v := by
  obtain ⟨e,he⟩ := colorEquiv (fun v=>(g v,a v,b v)) (fun w=>(h w,c w,d w)) (by
    rintro ⟨k,x,y⟩
    have z := refine_counts g h a b c d sums first k x y
    simpa only [Prod.mk.injEq] using z)
  exact ⟨e,fun v=>by simpa only [Prod.mk.injEq] using he v⟩

#print axioms refine_equiv
end DagTwoBitHistogram
