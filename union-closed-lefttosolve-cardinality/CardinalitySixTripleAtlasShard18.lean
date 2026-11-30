import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard72Trace : SixTripleTrace :=
  .forceUnion 1 2 (.forceUnion 1 4 (.forceUnion 1 16 (.forceUnion 2 4 (.forceUnion 1 6 (.forceUnion 2 16
  (.forceUnion 1 18 (.forceUnion 4 16 (.forceUnion 1 20 (.forceUnion 2 20 (.split 9 (.split 10 (.forceScore 0 11
  (.forbidScore 0 12 (.badScore 2))) (.forceUnion 1 10 (.forceUnion 4 10 (.forceUnion 10 16 (.forbidScore 0 12
  (.badScore 2)))))) (.forceUnion 2 9 (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forbidScore 0 12 (.badScore
  2)) (.forceUnion 4 10 (.forceUnion 10 16 (.forbidScore 0 12 (.badScore 2))))))))))))))))))

theorem sixTripleShard72 : UpperAtlasSound sixTripleRawAtlas 3900801046 257 :=
  upperAtlas_from_check _ _ _ sixTripleShard72Trace (by decide +kernel)

def sixTripleShard73Trace : SixTripleTrace :=
  .forceUnion 1 2 (.forceUnion 1 4 (.forceUnion 1 8 (.forceUnion 2 4 (.forceUnion 1 6 (.forceUnion 2 8 (.forceUnion
  1 10 (.forceUnion 4 8 (.forceUnion 1 12 (.forceUnion 2 12 (.split 16 (.split 17 (.split 18 (.forceScore 0 19
  (.forbidScore 0 20 (.badScore 1))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 20
  (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 8 17 (.split 18 (.forbidScore 0 20 (.badScore
  1)) (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 20 (.badScore 1))))))))) (.forceUnion 1 16 (.forceUnion 2
  16 (.forceUnion 1 18 (.forceUnion 4 16 (.forceUnion 1 20 (.forceUnion 2 20 (.forceUnion 8 16 (.forceUnion 1 24
  (.forceUnion 2 24 (.forceUnion 4 24 (.badScore 0)))))))))))))))))))))

theorem sixTripleShard73 : UpperAtlasSound sixTripleRawAtlas 3900735766 1 :=
  upperAtlas_from_check _ _ _ sixTripleShard73Trace (by decide +kernel)

def sixTripleShard74Trace : SixTripleTrace :=
  .split 9 (.split 10 (.split 12 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14 (.forceScore
  0 17 (.badScore 2)))))) (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceScore 2 7 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2))))) (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forbidScore 0 14
  (.badScore 2))))))) (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0 13
  (.badScore 2)))) (.forceUnion 10 18 (.badScore 2))) (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13
  (.forbidScore 1 14 (.badScore 2)))))) (.forceUnion 10 12 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0 13
  (.forceScore 0 17 (.badScore 2)))))))) (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore
  1 11 (.forbidScore 0 13 (.badScore 2)))) (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1 13 (.badScore 2)))))
  (.forceUnion 9 17 (.badScore 2))) (.forceUnion 9 12 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0 14
  (.forceScore 0 17 (.badScore 2))))))) (.forceUnion 9 10 (.forceScore 1 7 (.forbidScore 1 13 (.forbidUnion 9 12
  (.forbidScore 1 14 (.forceScore 1 17 (.badScore 2))))))))

theorem sixTripleShard74 : UpperAtlasSound sixTripleRawAtlas 3900735489 65918 :=
  upperAtlas_from_check _ _ _ sixTripleShard74Trace (by decide +kernel)

def sixTripleShard75Trace : SixTripleTrace :=
  .split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0 13
  (.badScore 2)))) (.forceUnion 6 18 (.badScore 2))) (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2)))))) (.forceUnion 6 12 (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0 13
  (.forceScore 0 17 (.badScore 2))))))) (.forceUnion 6 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7
  (.badScore 1)) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore 2)))) (.split 18 (.split 20 (.forceScore 1 7
  (.forceScore 0 11 (.badScore 1))) (.forceUnion 6 20 (.badScore 0))) (.forceUnion 6 18 (.badScore 2)))) (.split 17
  (.forbidScore 0 7 (.badScore 1)) (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 6 18 (.forceUnion 10 18
  (.badScore 2)))))))) (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forceScore 0 11
  (.badScore 1))) (.forceUnion 6 20 (.badScore 0))) (.forceUnion 6 18 (.forceScore 2 7 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 9 17 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13
  (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 6 12 (.forceUnion 9 12 (.forbidScore 0 7 (.badScore 1)))))
  (.forceUnion 6 10 (.forceUnion 9 10 (.forceScore 1 7 (.forbidScore 1 13 (.forbidUnion 9 12 (.forceScore 1 17
  (.forceUnion 9 17 (.badScore 1)))))))))

theorem sixTripleShard75 : UpperAtlasSound sixTripleRawAtlas 3900735553 65854 :=
  upperAtlas_from_check _ _ _ sixTripleShard75Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
