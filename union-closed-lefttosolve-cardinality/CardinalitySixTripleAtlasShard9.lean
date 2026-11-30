import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard36Trace : SixTripleTrace :=
  .split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0
  13 (.badScore 2)))) (.forceUnion 1 18 (.badScore 2))) (.forceUnion 5 17 (.badScore 2))) (.forceUnion 1 12
  (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))))) (.forceUnion 1 10
  (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 19
  (.badScore 2))))) (.forceUnion 1 18 (.forceUnion 10 18 (.badScore 2)))) (.forceUnion 5 17 (.forceScore 2 7
  (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2)))))) (.forceUnion 1 12 (.forceUnion 10 12 (.forceScore 0 19
  (.forceScore 0 25 (.badScore 1)))))))) (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore
  0 7 (.badScore 1)) (.forceUnion 1 18 (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 14 (.badScore 2))))))
  (.forceUnion 5 17 (.forceUnion 9 17 (.badScore 2)))) (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0
  25 (.badScore 1)))) (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 0 11 (.forceScore 0 19 (.badScore 2)))))))
  (.forceUnion 1 10 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 14
  (.forbidUnion 10 12 (.badScore 2))))))))))) (.forceUnion 1 6 (.split 9 (.split 10 (.forceScore 0 11 (.forceScore 0
  19 (.forceScore 0 25 (.forceScore 0 26 (.forceScore 2 12 (.forceUnion 1 12 (.badScore 0))))))) (.forceUnion 1 10
  (.forceUnion 6 10 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1 13 (.forbidUnion 1 12
  (.badScore 2))))))))) (.forceUnion 5 9 (.split 10 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.forbidScore 1 14 (.forbidUnion 6 12 (.badScore 2))))))) (.forceUnion 1 10 (.forceUnion 6 10
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))))))))

theorem sixTripleShard36 : UpperAtlasSound sixTripleRawAtlas 3900735522 65821 :=
  upperAtlas_from_check _ _ _ sixTripleShard36Trace (by decide +kernel)

def sixTripleShard37Trace : SixTripleTrace :=
  .split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 11 (.badScore
  2)) (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 1 24 (.badScore 1)))
  (.forceUnion 1 20 (.badScore 2))) (.forceUnion 1 18 (.badScore 2))) (.forceUnion 3 17 (.badScore 2))) (.forceUnion
  1 12 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 1 18 (.forceScore 2 7 (.forceScore 0 11
  (.forbidScore 0 14 (.badScore 2)))))) (.forceUnion 3 17 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 14
  (.forceScore 0 18 (.forbidScore 0 21 (.badScore 1)))))))))) (.forceUnion 1 10 (.split 12 (.split 17 (.split 18
  (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.badScore 2))))) (.forceUnion 1 18
  (.forceUnion 10 18 (.badScore 2)))) (.forceUnion 3 17 (.forceScore 2 7 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 1 18 (.forceUnion 10 18 (.badScore 1)))))))) (.forceUnion 1 12 (.forceUnion 10 12 (.forceScore 1 7
  (.forceScore 1 17 (.forceUnion 3 17 (.forceScore 1 18 (.forceUnion 10 18 (.badScore 1))))))))))) (.forceUnion 3 9
  (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1
  19 (.badScore 2))))) (.forceUnion 1 18 (.forceScore 2 7 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))
  (.forceUnion 3 17 (.forceUnion 9 17 (.badScore 2)))) (.forceUnion 1 12 (.forceScore 1 7 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 14 (.badScore 2)))))))) (.split 12 (.split 17 (.forceScore 1 7
  (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2)))))))
  (.forceUnion 3 17 (.forceUnion 9 17 (.forceScore 1 7 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 1 12
  (.forceUnion 10 12 (.badScore 1))))))

theorem sixTripleShard37 : UpperAtlasSound sixTripleRawAtlas 3900735498 65909 :=
  upperAtlas_from_check _ _ _ sixTripleShard37Trace (by decide +kernel)

def sixTripleShard38Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2))))) (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 2))))
  (.forceUnion 3 17 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14 (.forceScore 0 18 (.forceUnion 6 18
  (.badScore 0)))))))) (.forceUnion 1 12 (.forceUnion 6 12 (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 3 17
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0))))))))) (.forceUnion 1 10 (.forceUnion 6 10 (.split 12 (.split
  17 (.split 18 (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 1 18
  (.forceUnion 6 18 (.forceUnion 10 18 (.badScore 2))))) (.forceUnion 3 17 (.split 18 (.split 20 (.forbidScore 1 13
  (.forceScore 1 21 (.badScore 2))) (.forceUnion 1 20 (.forceUnion 6 20 (.badScore 0)))) (.forceUnion 6 18
  (.forceUnion 10 18 (.badScore 2)))))) (.forceUnion 1 12 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.badScore 1))))))))) (.forceUnion 3 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2))))) (.forceUnion 1 20 (.forceUnion 6 20
  (.badScore 0)))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))))
  (.forceUnion 3 17 (.forceUnion 9 17 (.forceScore 2 13 (.forceScore 2 14 (.forceScore 1 18 (.forceUnion 6 18
  (.badScore 2)))))))) (.forceUnion 1 12 (.forceUnion 6 12 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.badScore 1))))))) (.forceUnion 6 10 (.split 12 (.split 17 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22
  (.forbidScore 0 13 (.forceScore 0 18 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 9 17 (.forceScore 1 21
  (.forceScore 1 22 (.badScore 2)))))) (.forceUnion 1 12 (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 9 17
  (.badScore 1))))))))))

theorem sixTripleShard38 : UpperAtlasSound sixTripleRawAtlas 3900735562 65845 :=
  upperAtlas_from_check _ _ _ sixTripleShard38Trace (by decide +kernel)

def sixTripleShard39Trace : SixTripleTrace :=
  .forceUnion 3 5 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2))))) (.forceUnion 1 18 (.forceScore 2 11 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 5 17 (.badScore 2)))) (.forceUnion 1 12
  (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1 14 (.badScore 2))))))))
  (.forceUnion 1 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1
  19 (.forceScore 1 21 (.badScore 2))))) (.forceUnion 1 20 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))))
  (.forceUnion 1 18 (.forceUnion 10 18 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2)))))) (.forceUnion 3 17
  (.forceUnion 5 17 (.forceScore 2 13 (.forceScore 2 14 (.forceScore 0 18 (.forceUnion 10 18 (.badScore 2))))))))
  (.forceUnion 1 12 (.forceUnion 10 12 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))))))))
  (.forceUnion 3 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 14 (.forceScore 0 19
  (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 1 18 (.split 20 (.forbidScore 1 14 (.forceScore 1 21 (.badScore
  2))) (.forceUnion 1 20 (.forceUnion 18 20 (.badScore 0)))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 9 17
  (.badScore 2))))) (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))) (.forceUnion 3
  17 (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 0 26 (.badScore 2))))))) (.split 12 (.split 17 (.forceScore 1
  19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 14 (.forceScore 0 18 (.badScore 2)))))) (.forceUnion 3 17
  (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 1 22 (.badScore 2)))))) (.forceUnion 10 12 (.forceScore 1 17
  (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 9 17 (.badScore 1)))))))))))

theorem sixTripleShard39 : UpperAtlasSound sixTripleRawAtlas 3900735530 65877 :=
  upperAtlas_from_check _ _ _ sixTripleShard39Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
