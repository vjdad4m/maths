import Kneser231319Shapes
import Mathlib.Logic.Equiv.Basic

namespace OMA.S_mo_231319

private def perms : List (Equiv.Perm (Fin 8)) :=
  [Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 0 2),
    (Equiv.swap 0 2).trans (Equiv.swap 0 1)]

def centerCases : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]

private def lift3 (a : Fin 3) : Fin 8 := ⟨a.val,by omega⟩

private theorem finite_cases : ∀ a b c : Fin 3,
    perms.any (fun e => centerCases.contains (e (lift3 a),e (lift3 b),e (lift3 c))) = true := by
  decide +kernel

private theorem fixes_outside (e : Equiv.Perm (Fin 8)) (he : e ∈ perms)
    (x : Fin 8) (hx : 3 ≤ x.val) : e x = x := by
  have h0 : x ≠ 0 := fun h => by subst x; exact (by decide : ¬ 3 ≤ (0 : Fin 8).val) hx
  have h1 : x ≠ 1 := fun h => by subst x; exact (by decide : ¬ 3 ≤ (1 : Fin 8).val) hx
  have h2 : x ≠ 2 := fun h => by subst x; exact (by decide : ¬ 3 ≤ (2 : Fin 8).val) hx
  simp only [perms,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h | h | h | h | h | h <;>
    simp [h,Equiv.swap_apply_def,h0,h1,h2]

/-- Up to a permutation supported on the exceptional triple, the centers
on the three complementary full triples have only five equality patterns. -/
theorem normalize_center_choices (a b c : Fin 8)
    (ha : a.val < 3) (hb : b.val < 3) (hc : c.val < 3) :
    ∃ e : Equiv.Perm (Fin 8),
      (∀ x : Fin 8, 3 ≤ x.val → e x = x) ∧ (e a,e b,e c) ∈ centerCases := by
  obtain ⟨e,he,hcases⟩ := List.any_eq_true.mp (finite_cases ⟨a.val,ha⟩ ⟨b.val,hb⟩ ⟨c.val,hc⟩)
  exact ⟨e,fixes_outside e he,List.contains_iff_mem.mp hcases⟩

#print axioms normalize_center_choices
end OMA.S_mo_231319
