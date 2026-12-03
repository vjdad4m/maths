import DagSixScoreCheck0
import DagSixScoreCheck1
import DagSixScoreCheck2
import DagSixScoreCheck3

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem score_chunks (b : Fin 32) : ∀ i : Fin 32,cachedScore (chunkFive b i)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive b i))) := by
  fin_cases b <;> first | exact score00 | exact score01 | exact score02 | exact score03 | exact score04 | exact score05 | exact score06 | exact score07 | exact score08 | exact score09 | exact score10 | exact score11 | exact score12 | exact score13 | exact score14 | exact score15 | exact score16 | exact score17 | exact score18 | exact score19 | exact score20 | exact score21 | exact score22 | exact score23 | exact score24 | exact score25 | exact score26 | exact score27 | exact score28 | exact score29 | exact score30 | exact score31

theorem sound_scores (m : Fin (2^10)) : cachedScore m=score (DagFiveMemo.key (DagFive.graph m)) := by
  let b : Fin 32 := ⟨m.val/32, by have := m.isLt; norm_num at this; omega⟩
  let i : Fin 32 := ⟨m.val%32,Nat.mod_lt _ (by decide)⟩
  have e : chunkFive b i=m := by
    apply Fin.ext
    change 32*(m.val/32)+m.val%32=m.val
    omega
  rw [←e]
  exact score_chunks b i

end DagSix
