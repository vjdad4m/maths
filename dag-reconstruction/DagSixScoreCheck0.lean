import DagSixScores

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem score00 : ∀ j : Fin 32,cachedScore (chunkFive 0 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 0 j))) := by decide

theorem score01 : ∀ j : Fin 32,cachedScore (chunkFive 1 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 1 j))) := by decide

theorem score02 : ∀ j : Fin 32,cachedScore (chunkFive 2 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 2 j))) := by decide

theorem score03 : ∀ j : Fin 32,cachedScore (chunkFive 3 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 3 j))) := by decide

theorem score04 : ∀ j : Fin 32,cachedScore (chunkFive 4 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 4 j))) := by decide

theorem score05 : ∀ j : Fin 32,cachedScore (chunkFive 5 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 5 j))) := by decide

theorem score06 : ∀ j : Fin 32,cachedScore (chunkFive 6 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 6 j))) := by decide

theorem score07 : ∀ j : Fin 32,cachedScore (chunkFive 7 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 7 j))) := by decide


end DagSix
