import DagSixScores

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem score08 : ∀ j : Fin 32,cachedScore (chunkFive 8 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 8 j))) := by decide

theorem score09 : ∀ j : Fin 32,cachedScore (chunkFive 9 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 9 j))) := by decide

theorem score10 : ∀ j : Fin 32,cachedScore (chunkFive 10 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 10 j))) := by decide

theorem score11 : ∀ j : Fin 32,cachedScore (chunkFive 11 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 11 j))) := by decide

theorem score12 : ∀ j : Fin 32,cachedScore (chunkFive 12 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 12 j))) := by decide

theorem score13 : ∀ j : Fin 32,cachedScore (chunkFive 13 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 13 j))) := by decide

theorem score14 : ∀ j : Fin 32,cachedScore (chunkFive 14 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 14 j))) := by decide

theorem score15 : ∀ j : Fin 32,cachedScore (chunkFive 15 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 15 j))) := by decide


end DagSix
