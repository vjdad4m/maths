import QuarticSupport41
open Finset
namespace Quartic41
set_option linter.unusedSimpArgs false
theorem sum_free_25 (b : V) (hb : b∈S) : ((25:V)+b)∉S := by
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide +kernel

end Quartic41
