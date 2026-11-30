import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard32Trace : SixTripleTrace :=
  .forceUnion 2 4 (.forceUnion 2 5 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 0))))))) (.forceUnion 2 17
  (.forceUnion 4 17 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 2 12
  (.badScore 0))) (.forceUnion 3 10 (.forceUnion 4 10 (.split 12 (.split 17 (.forbidScore 0 13 (.forceScore 0 18
  (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 0))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forbidScore 0 13
  (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))))))) (.forceUnion 5 12 (.badScore 0)))))) (.forceUnion 2 9
  (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 3 18
  (.forceUnion 4 18 (.badScore 0))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forbidScore 0 14
  (.forceScore 0 18 (.badScore 2))))))) (.forceUnion 2 12 (.badScore 0))) (.forceUnion 4 10 (.split 12 (.split 17
  (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 4 17
  (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))))))) (.forceScore 0 17 (.forceUnion 2 17
  (.forceUnion 4 17 (.badScore 0)))))))))))

theorem sixTripleShard32 : UpperAtlasSound sixTripleRawAtlas 3900735548 65795 :=
  upperAtlas_from_check _ _ _ sixTripleShard32Trace (by decide +kernel)

def sixTripleShard33Trace : SixTripleTrace :=
  .forceUnion 2 4 (.forceUnion 2 16 (.forceUnion 4 16 (.forceUnion 2 20 (.split 3 (.split 5 (.split 9 (.split 10
  (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 12 (.badScore 2)))) (.forceUnion 4 10 (.forceUnion 10 16
  (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 12 (.badScore 2))))))) (.forceUnion 2 9 (.forceUnion 4 9
  (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forbidScore 0 12 (.badScore 2))) (.forceUnion 4 10 (.forceUnion 10
  16 (.badScore 1)))))))) (.forceUnion 2 5 (.forceUnion 5 16 (.forceScore 0 9 (.forceUnion 2 9 (.forceUnion 4 9
  (.badScore 0))))))) (.forceUnion 3 4 (.forceUnion 3 16 (.split 5 (.split 9 (.split 10 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 2 12 (.badScore 0)))) (.forceUnion 3 10 (.forceUnion 4 10 (.forceUnion 10 16
  (.forceScore 2 12 (.forceUnion 12 16 (.badScore 0))))))) (.forceUnion 2 9 (.forceUnion 4 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 12 (.forceUnion 2 12 (.badScore 0))) (.forceUnion 4 10 (.forceUnion 10 16 (.forbidScore
  1 12 (.badScore 2))))))))) (.forceUnion 5 16 (.split 9 (.forceScore 0 10 (.forceUnion 3 10 (.forceUnion 4 10
  (.badScore 0)))) (.forceUnion 2 9 (.forceUnion 4 9 (.forceUnion 9 16 (.forceScore 0 10 (.forceUnion 4 10
  (.badScore 0)))))))))))))))

theorem sixTripleShard33 : UpperAtlasSound sixTripleRawAtlas 3900801044 259 :=
  upperAtlas_from_check _ _ _ sixTripleShard33Trace (by decide +kernel)

def sixTripleShard34Trace : SixTripleTrace :=
  .forceUnion 2 4 (.forceUnion 2 8 (.forceUnion 4 8 (.forceUnion 2 12 (.split 16 (.split 3 (.split 5 (.split 9
  (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 7
  (.badScore 1))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 8 17 (.split 18 (.forbidScore 0 7 (.badScore
  1)) (.forceUnion 4 18 (.badScore 2))))))) (.forceUnion 2 9 (.forceUnion 4 9 (.badScore 1)))) (.forceUnion 2 5
  (.forceUnion 5 8 (.forceScore 0 9 (.forceUnion 2 9 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 4 17
  (.badScore 0))))))))) (.forceUnion 3 4 (.forceUnion 3 8 (.split 5 (.split 9 (.split 17 (.split 18 (.forbidScore 0
  13 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1)))) (.forceUnion 3 18 (.forceUnion 4 18 (.forceUnion 8 18
  (.forbidScore 0 13 (.forbidScore 0 20 (.badScore 1))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 8 17
  (.split 18 (.forbidScore 0 13 (.forbidScore 0 20 (.badScore 1))) (.forceUnion 4 18 (.forceUnion 8 18 (.badScore
  2)))))))) (.forceUnion 4 9 (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 8 17 (.badScore
  1))))))) (.forceUnion 5 8 (.split 9 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 4 17 (.badScore 0)))) (.split
  17 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 4 17
  (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))))))))))))) (.forceUnion 2 16 (.forceUnion 4
  16 (.forceUnion 2 20 (.forceUnion 8 16 (.forceUnion 2 24 (.forceUnion 4 24 (.split 3 (.split 5 (.forceScore 1 7
  (.forceScore 0 9 (.badScore 1))) (.forceUnion 2 5 (.badScore 0))) (.forceUnion 3 4 (.forceUnion 3 8 (.forceUnion 3
  16 (.split 5 (.forbidScore 1 9 (.badScore 2)) (.forceUnion 5 8 (.badScore 0)))))))))))))))))

theorem sixTripleShard34 : UpperAtlasSound sixTripleRawAtlas 3900735764 3 :=
  upperAtlas_from_check _ _ _ sixTripleShard34Trace (by decide +kernel)

def sixTripleShard35Trace : SixTripleTrace :=
  .split 6 (.split 9 (.split 10 (.split 12 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 0 17 (.badScore 2)))))) (.forceUnion 1 12 (.split 17 (.forbidScore 0 7 (.badScore 1)) (.forceScore 2
  7 (.forceScore 0 11 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 1 10 (.split 12 (.split 17 (.forceScore 1
  7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))) (.forceScore 2 7 (.forceScore 2 13 (.forbidScore 1 14
  (.badScore 2))))) (.forceUnion 1 12 (.forceUnion 10 12 (.badScore 1)))))) (.split 10 (.split 12 (.split 17 (.split
  18 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0 13 (.badScore 2)))) (.forceUnion 1 18 (.badScore 2)))
  (.forceUnion 9 17 (.badScore 2))) (.forceUnion 1 12 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21
  (.forceScore 0 11 (.forbidScore 0 14 (.badScore 2)))))))) (.forceUnion 1 10 (.forceScore 1 7 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.forceScore 2 12 (.forceUnion 1 12 (.badScore 1)))))))))) (.forceUnion 1 6
  (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore
  2)))) (.forceScore 2 11 (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 1 12 (.forceUnion 6 12
  (.badScore 0)))) (.forceUnion 1 10 (.forceUnion 6 10 (.split 12 (.split 17 (.forbidScore 0 13 (.forceScore 0 18
  (.forceUnion 1 18 (.badScore 2)))) (.split 18 (.forbidScore 0 13 (.forceScore 0 19 (.badScore 2))) (.forceUnion 1
  18 (.forceUnion 6 18 (.badScore 2))))) (.forceUnion 1 12 (.forceScore 0 17 (.forceScore 0 18 (.forceUnion 1 18
  (.forceUnion 6 18 (.badScore 0)))))))))) (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11
  (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2))))) (.forceUnion 1 18 (.forceUnion 6 18
  (.badScore 2)))) (.forceUnion 9 17 (.forceScore 2 11 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))
  (.forceUnion 1 12 (.forceUnion 6 12 (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 9 17 (.badScore 1)))))))
  (.forceUnion 1 10 (.forceUnion 6 10 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 13
  (.forbidUnion 1 12 (.badScore 2)))))))))))

theorem sixTripleShard35 : UpperAtlasSound sixTripleRawAtlas 3900735490 65853 :=
  upperAtlas_from_check _ _ _ sixTripleShard35Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
