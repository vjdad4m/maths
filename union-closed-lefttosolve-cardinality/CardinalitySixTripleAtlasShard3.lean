import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard12Trace : SixTripleTrace :=
  .forceUnion 3 4 (.split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0
  13 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 3 18 (.badScore 2))) (.forceUnion 3 17 (.badScore 2))) (.split
  17 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 18 (.badScore 2))))) (.forceUnion 3 17
  (.forceUnion 4 17 (.badScore 2))))) (.forceUnion 3 10 (.forceUnion 4 10 (.split 12 (.split 17 (.forbidScore 1 13
  (.forceScore 1 18 (.forceUnion 3 18 (.badScore 2)))) (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 2))))
  (.forceScore 1 19 (.forceScore 1 21 (.forbidScore 0 13 (.forceScore 0 17 (.badScore 2))))))))) (.forceUnion 3 9
  (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 3 18
  (.badScore 2)))) (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 2)))) (.forceScore 1 19 (.forceScore 1 21
  (.forbidScore 0 14 (.forceScore 0 17 (.badScore 2)))))) (.forceUnion 4 10 (.forbidScore 1 12 (.forceScore 1 17
  (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.badScore 1))))))))))) (.split 9 (.split 10 (.split 12
  (.split 17 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 18 (.badScore 2)))))
  (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 2)))) (.forceUnion 6 12 (.badScore 0))) (.forceUnion 3 10
  (.forceUnion 4 10 (.split 12 (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18
  (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forbidScore 0 13 (.badScore 2))))) (.forbidScore 0 13
  (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0))))))))) (.forceUnion 3 9 (.forceUnion 4 9
  (.split 10 (.split 12 (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18
  (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.badScore 2))))) (.forceUnion 6 12
  (.badScore 0))) (.forceUnion 4 10 (.forceScore 1 19 (.forceScore 1 21 (.forbidScore 0 12 (.forceScore 0 17
  (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))))))))))))))

theorem sixTripleShard12 : UpperAtlasSound sixTripleRawAtlas 3900735512 65831 :=
  upperAtlas_from_check _ _ _ sixTripleShard12Trace (by decide +kernel)

def sixTripleShard13Trace : SixTripleTrace :=
  .forceUnion 3 4 (.split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 18 (.badScore 2))))) (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 2))))
  (.forceUnion 5 12 (.badScore 0))) (.forceUnion 3 10 (.forceUnion 4 10 (.split 12 (.split 17 (.forbidScore 0 13
  (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.forbidScore 0 13 (.badScore 2))))) (.forceUnion 5 12 (.badScore 0)))))) (.forceUnion 3 9 (.forceUnion 4 9
  (.split 10 (.split 12 (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18
  (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.badScore 2))))) (.forbidScore 0 14
  (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0)))))) (.forceUnion 4 10 (.forceScore 1 19
  (.forceScore 1 21 (.forbidScore 0 12 (.forceScore 0 17 (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 4 18
  (.badScore 0))))))))))))) (.split 9 (.split 10 (.forceScore 0 11 (.forbidScore 0 12 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion 3 17 (.badScore 2))))))) (.forceUnion 3 10 (.forceUnion 4 10
  (.forbidScore 0 12 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0)))))))))
  (.forceUnion 3 9 (.forceUnion 4 9 (.split 10 (.forbidScore 0 12 (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion
  3 17 (.forceUnion 4 17 (.badScore 0)))))) (.forceUnion 4 10 (.forbidScore 0 12 (.forceScore 0 17 (.forceUnion 3 17
  (.forceUnion 4 17 (.badScore 0)))))))))))

theorem sixTripleShard13 : UpperAtlasSound sixTripleRawAtlas 3900735544 65799 :=
  upperAtlas_from_check _ _ _ sixTripleShard13Trace (by decide +kernel)

def sixTripleShard14Trace : SixTripleTrace :=
  .forceUnion 4 16 (.split 3 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 12 16 (.badScore 0))))) (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 2 7
  (.forceScore 2 11 (.forbidScore 1 12 (.badScore 2))))))) (.forceUnion 4 9 (.forceUnion 9 16 (.split 10
  (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1 12 (.badScore 2)))) (.forceUnion 4 10 (.badScore 1))))))
  (.forceUnion 6 16 (.split 9 (.split 10 (.forbidScore 0 7 (.badScore 2)) (.forceUnion 4 10 (.forceUnion 10 16
  (.forbidScore 0 7 (.badScore 2))))) (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forbidScore 0 7 (.badScore 2))
  (.forceUnion 4 10 (.forceUnion 9 10 (.badScore 1))))))))) (.forceUnion 5 16 (.split 6 (.split 9 (.split 10
  (.forbidScore 0 7 (.badScore 2)) (.forceUnion 4 10 (.forceUnion 10 16 (.forbidScore 0 7 (.badScore 2)))))
  (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forbidScore 0 7 (.badScore 2)) (.forceUnion 4 10 (.forceUnion 9 10
  (.badScore 1))))))) (.forceUnion 5 6 (.forceUnion 6 16 (.badScore 0)))))) (.forceUnion 3 4 (.forceUnion 3 16
  (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))))
  (.forceUnion 3 10 (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 1)))))))
  (.forceUnion 3 9 (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 12 (.forceUnion 12 16 (.badScore
  1))) (.forceUnion 4 10 (.badScore 1))))))) (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 0 11 (.forbidScore
  0 12 (.badScore 2))) (.forceUnion 3 10 (.forceUnion 4 10 (.forceUnion 10 16 (.forbidScore 0 12 (.badScore 2))))))
  (.forceUnion 3 9 (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forbidScore 0 12 (.badScore 2)) (.forceUnion 4 10
  (.forceUnion 10 16 (.badScore 1)))))))))) (.forceUnion 5 16 (.split 6 (.split 9 (.split 10 (.forceScore 0 11
  (.forbidScore 0 12 (.badScore 2))) (.forceUnion 3 10 (.forceUnion 4 10 (.forceUnion 10 16 (.forbidScore 0 12
  (.badScore 2)))))) (.forceUnion 3 9 (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forbidScore 0 12 (.badScore
  2)) (.forceUnion 4 10 (.forceUnion 10 16 (.badScore 1)))))))) (.forceUnion 6 16 (.forceScore 0 9 (.forceUnion 3 9
  (.forceUnion 4 9 (.badScore 0)))))))))))

theorem sixTripleShard14 : UpperAtlasSound sixTripleRawAtlas 3900801040 263 :=
  upperAtlas_from_check _ _ _ sixTripleShard14Trace (by decide +kernel)

def sixTripleShard15Trace : SixTripleTrace :=
  .forceUnion 4 8 (.split 5 (.split 6 (.split 9 (.split 10 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1))
  (.forceUnion 4 18 (.forceUnion 8 18 (.badScore 2)))) (.forceUnion 4 17 (.forceUnion 8 17 (.badScore 2))))
  (.forceUnion 4 10 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 4 17
  (.badScore 0)))))))) (.forceUnion 4 9 (.forceScore 1 7 (.forbidScore 1 10 (.forbidScore 1 11 (.forbidScore 0 14
  (.forceScore 0 17 (.forceUnion 4 17 (.badScore 0))))))))) (.forceUnion 6 8 (.split 9 (.split 10 (.forbidScore 0 7
  (.forceScore 0 11 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 4 17 (.badScore 0)))))) (.split 17
  (.forbidScore 0 7 (.badScore 1)) (.forceUnion 4 17 (.forceUnion 8 17 (.forbidScore 0 7 (.badScore 1))))))
  (.forceUnion 4 9 (.forceScore 1 7 (.forceScore 0 10 (.badScore 1))))))) (.forceUnion 5 8 (.split 6 (.split 9
  (.split 10 (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion 4 17 (.badScore
  0)))))) (.forceUnion 4 10 (.forbidScore 0 7 (.badScore 1)))) (.split 10 (.split 17 (.forbidScore 0 7 (.badScore
  1)) (.forceUnion 4 17 (.forceUnion 8 17 (.forbidScore 0 7 (.badScore 1))))) (.forceUnion 4 10 (.badScore 1))))
  (.forceUnion 5 6 (.forceUnion 6 8 (.badScore 0))))))

theorem sixTripleShard15 : UpperAtlasSound sixTripleRawAtlas 3900735760 65551 :=
  upperAtlas_from_check _ _ _ sixTripleShard15Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
