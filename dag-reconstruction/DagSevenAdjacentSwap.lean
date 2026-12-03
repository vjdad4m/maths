import DagSevenBase

open DagPathSquare
namespace DagSeven
set_option linter.unusedSimpArgs false

theorem adjacent_swap_reversal {n : ℕ} {a b u v : Fin n} (ab : a.val+1=b.val)
    (lt : u<v) (reverse : Equiv.swap a b v < Equiv.swap a b u) :
    u=a ∧ v=b := by
  have raw : u.val<v.val := lt
  have ne : a≠b := by intro h; rw [h] at ab; omega
  by_cases ua : u=a <;> by_cases ub : u=b <;> by_cases va : v=a <;> by_cases vb : v=b
  all_goals
    change (Equiv.swap a b v).val < (Equiv.swap a b u).val at reverse
    simp only [Equiv.swap_apply_def,ua,ub,va,vb,ne,Ne.symm ne,if_true,if_false] at reverse
    simp only [Fin.ext_iff] at ua ub va vb ⊢
    omega

theorem adjacent_swap_preserves_forward {n : ℕ} {G : Graph n} (fw : Forward G)
    {a b : Fin n} (ab : a.val+1=b.val) (missing : G a b=false) :
    Forward (rename G (Equiv.swap a b)) := by
  intro u v ed
  have h : Equiv.swap a b u<Equiv.swap a b v := fw _ _ ed
  by_contra neg
  have unequal : u≠v := fun q=>h.ne (congrArg (Equiv.swap a b) q)
  have rev : v<u := lt_of_le_of_ne (le_of_not_gt neg) unequal.symm
  obtain ⟨rfl,rfl⟩ := adjacent_swap_reversal ab rev h
  simp [rename,missing,unequal,Ne.symm unequal] at ed

#print axioms adjacent_swap_preserves_forward
end DagSeven
