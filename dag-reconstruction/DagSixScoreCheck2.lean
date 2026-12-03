import DagSixScores

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem score16 : ∀ j : Fin 32,cachedScore (chunkFive 16 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 16 j))) := by decide

theorem score17 : ∀ j : Fin 32,cachedScore (chunkFive 17 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 17 j))) := by decide

theorem score18 : ∀ j : Fin 32,cachedScore (chunkFive 18 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 18 j))) := by decide

theorem score19 : ∀ j : Fin 32,cachedScore (chunkFive 19 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 19 j))) := by decide

theorem score20 : ∀ j : Fin 32,cachedScore (chunkFive 20 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 20 j))) := by decide

theorem score21 : ∀ j : Fin 32,cachedScore (chunkFive 21 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 21 j))) := by decide

theorem score22 : ∀ j : Fin 32,cachedScore (chunkFive 22 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 22 j))) := by decide

theorem score23 : ∀ j : Fin 32,cachedScore (chunkFive 23 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 23 j))) := by decide


end DagSix
