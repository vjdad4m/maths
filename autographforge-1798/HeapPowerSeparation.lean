import HeapPowerNumber
import Mathlib.Tactic.Linarith

namespace HeapPower
open Finset SimpleGraph
open scoped Sym2
set_option linter.style.haveILetI false

private def parent {m : ℕ} (hm : 0<m) (v : V m) : V m :=
  if p : 1<label v then atLabel (label v/2) (by omega) (by
    have h := label_cap v
    omega) else root m hm

private theorem not_root_iff {m : ℕ} (hm : 0<m) (v : V m) :
    v≠root m hm ↔ 1<label v := by
  have r : label (root m hm)=1 := label_atLabel
  have pos := label_pos v
  refine ⟨fun ne=>by
    by_contra! h
    exact ne (label_inj (by omega)),fun h e=>by rw [e,r] at h; omega⟩

private theorem parent_label {m : ℕ} (hm : 0<m) (v : V m) (ne : v≠root m hm) :
    label (parent hm v)=label v/2 := by
  rw [parent,dif_pos ((not_root_iff hm v).mp ne),label_atLabel]

private theorem heap_edge_card {m : ℕ} (hm : 0<m) :
    (heap m).edgeFinset.card+1=Fintype.card (V m) := by
  let S := (univ : Finset (V m)).erase (root m hm)
  let edge (x : V m) : Sym2 (V m) := s(x,parent hm x)
  have all : (heap m).edgeFinset=S.image edge := by
    ext z
    induction z using Sym2.inductionOn with
    | _ a b =>
      constructor
      · intro hz
        have adj := (heap m).mem_edgeFinset.mp hz
        have cases' : label a/2=label b ∨ label b/2=label a := adj
        rcases cases' with lo|lo
        · have pos := label_pos b
          have na : a≠root m hm := (not_root_iff hm a).mpr (by omega)
          have pb : parent hm a=b := label_inj ((parent_label hm a na).trans lo)
          exact mem_image.mpr ⟨a,mem_erase.mpr ⟨na,mem_univ _⟩,by dsimp [edge]; rw [pb]⟩
        · have pos := label_pos a
          have nb : b≠root m hm := (not_root_iff hm b).mpr (by omega)
          have pa : parent hm b=a := label_inj ((parent_label hm b nb).trans lo)
          exact mem_image.mpr ⟨b,mem_erase.mpr ⟨nb,mem_univ _⟩,by dsimp [edge]; rw [pa,Sym2.eq_swap]⟩
      · intro hz
        obtain ⟨v,vs,ev⟩ := mem_image.mp hz
        rw [←ev]
        exact (heap m).mem_edgeFinset.mpr (show (heap m).Adj v (parent hm v) from
          Or.inl (parent_label hm v (mem_erase.mp vs).1).symm)
  have inj : Set.InjOn edge (S : Set (V m)) := by
    intro a ha b hb eq
    have h := (Sym2.mk_eq_mk_iff (p:=(a,parent hm a)) (q:=(b,parent hm b))).mp eq
    rcases h with direct|swap
    · exact congrArg Prod.fst direct
    · have u : a=parent hm b := congrArg Prod.fst swap
      have v : parent hm a=b := congrArg Prod.snd swap
      have qa := parent_label hm a (mem_erase.mp ha).1
      have qb := parent_label hm b (mem_erase.mp hb).1
      rw [v] at qa
      rw [←u] at qb
      have pos := label_pos a
      omega
  rw [all,card_image_of_injOn inj]
  exact card_erase_add_one (mem_univ _)

theorem heap_is_tree {m : ℕ} (hm : 0<m) : (heap m).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨heap_connected hm,?_⟩
  rw [Nat.card_eq_fintype_card,←edgeFinset_card,Nat.card_eq_fintype_card]
  exact heap_edge_card hm

theorem normalized1798_counterexample :
    (heap 32).Connected ∧ (heap 32).IsTree ∧ (∀ v,(heap 32).degree v≤3) ∧
      ¬2*powerNumber 32-2≤TriangleFreeTriameter.triameter (heap 32) := by
  refine ⟨heap_connected (by decide),heap_is_tree (by decide),subcubic 32,?_⟩
  have cap := triameter_bound 5
  change TriangleFreeTriameter.triameter (heap 32)≤36 at cap
  rw [power_exact]
  omega

private theorem square_le_power (h : ℕ) (lower : 4≤h) : h*h≤2^h := by
  induction h,lower using Nat.le_induction with
  | base => decide
  | succ h lower ih =>
    rw [pow_succ]
    have p := Nat.mul_le_mul_left h (show 3≤h by omega)
    have h' : (h+1)*(h+1)≤h*h*2 := by nlinarith
    exact h'.trans (Nat.mul_le_mul_right 2 ih)

theorem power_not_affine_in_triameter (A K : ℕ) :
    ∃ h, A*TriangleFreeTriameter.triameter (heap (2^h))+K < powerNumber (2^h) := by
  let h := 6*A+K+5
  refine ⟨h,?_⟩
  have lo : 4≤h := by dsimp [h]; omega
  have hm : 6*A≤h-2 := by dsimp [h]; omega
  have hk : K<h := by dsimp [h]; omega
  have inc := Nat.mul_le_mul_right (h+1) hm
  have eq : h-2+2=h := by omega
  have times := congrArg (fun n : ℕ=>n*(h+1)) eq
  have s := square_le_power h lo
  have p := Nat.mul_le_mul_left A (triameter_bound h)
  rw [power_exact]
  nlinarith

#print axioms heap_is_tree
#print axioms normalized1798_counterexample
#print axioms power_not_affine_in_triameter
end HeapPower
