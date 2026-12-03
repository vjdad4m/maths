import QuarticRows41
namespace Quartic41

def idx (k : Fin 9) (j : Fin 5) : V := (5*k.val+j.val:ℕ)

theorem allBlocks (P : V→Prop) (h : ∀ k j,P (idx k j)) (v : V) : P v := by
  let k : Fin 9 := ⟨v.val/5,by have := ZMod.val_lt v; omega⟩
  let j : Fin 5 := ⟨v.val%5,Nat.mod_lt _ (by decide)⟩
  have E : idx k j=v := by
    change ((5*(v.val/5)+v.val%5 : ℕ):V)=v
    rw [show 5*(v.val/5)+v.val%5=v.val by omega,ZMod.natCast_zmod_val]
  rw [←E]
  exact h k j

end Quartic41
